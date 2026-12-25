module

public import SparseDet.GapBlocks
public import SparseDet.GapArithmetic
public import SparseDet.Maximum

/-! Passing the integer gap through a single cofactor or a forced pair. -/

@[expose] public section
open Finset Matrix SparseComponent SparseComponent.TotalOnes
namespace SparseDet

/-- The loss relative to the envelope, quantified for a fixed order. -/
def GapAt (n : ℕ) : Prop :=
  ∀ (A : Matrix (Fin n) (Fin n) ℤ), Binary A →
    ∀ k : ℕ, edgeCount A ≤ (n:ℤ)+k → |A.det| < best k → 192*|A.det| ≤ 191*best k

/-- At these budgets an extremal minor has a block decomposition, so its
inverse has denominator dividing 6. A nonextremal one has the inductive gap. -/
private theorem clear_or_gap {n s : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (hb : Binary B)
    (ih : GapAt n) (hs : 8 ≤ s) (he : edgeCount B ≤ (n:ℤ)+s) :
    (|B.det| = best s ∧ Clears B) ∨ 192*|B.det| ≤ 191*best s := by
  rcases (upper n B hb s he).lt_or_eq with hlt|heq
  · exact Or.inr (ih B hb s he hlt)
  have eff : Efficient s := Or.inr (Or.inr (Or.inr hs))
  have t : Tight B s := ⟨hb, efficient_cost hb eff he heq, heq, eff⟩
  obtain ⟨a,b,f,hblk,_⟩ := tight_partition t
  exact Or.inl ⟨heq, hblk.clears⟩

/-- An extremal cofactor makes the original determinant lie on a lattice. -/
private theorem gap_of_clear {n k t : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (i j : Fin (n+1)) (hk : 24 ≤ k) (ht : t=2 ∨ t=3 ∨ t=5) (hlt : |A.det| < best k)
    (heq : |(laplaceMinor A i j).det| = best (k-t)) (hcl : Clears (laplaceMinor A i j)) :
    192*|A.det| ≤ 191*best k := by
  apply gap_quantum hk ht hlt
  have h := (abs_dvd_abs _ _).mpr (clear_border A i j hcl)
  rw [heq, abs_mul, abs_of_nonneg (by decide : (0:ℤ) ≤ 6)] at h
  exact h

theorem gap_branch {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (hA : Binary A)
    (ih : ∀ m < n+1, GapAt m) (i j : Fin (n+1)) (k t : ℕ) (hk : 24 ≤ k)
    (ht : t=2 ∨ t=3 ∨ t=5) (hlt : |A.det| < best k)
    (he : edgeCount (laplaceMinor A i j) ≤ (n:ℤ)+↑(k-t)) :
    192*|A.det| ≤ 191*best k ∨ 192*|(laplaceMinor A i j).det| ≤ 191*best (k-t) := by
  rcases clear_or_gap _ (laplaceMinor_binary A hA i j) (ih n (by omega)) (by omega) he with
    ⟨heq,hcl⟩|hg
  · exact Or.inl (gap_of_clear A i j hk ht hlt heq hcl)
  · exact Or.inr hg

/-- Expanding along a unit row preserves both the absolute determinant and
the denominator certificate in the direction needed for the first cofactor. -/
private theorem gap_unit {n s : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (hb : Binary B)
    (ih : ∀ m < n, GapAt m) (x y : Fin n) (hxy : B x y = 1)
    (hr : rowDegree B x = 1) (hs : 8 ≤ s)
    (he : edgeCount B - columnDegree B y ≤ (n:ℤ) - 1 + s) :
    (|B.det| = best s ∧ Clears B) ∨ 192*|B.det| ≤ 191*best s := by
  cases n with
  | zero => exact Fin.elim0 x
  | succ m =>
    obtain ⟨z, _, hz⟩ := rowDegree_one_support B hb x hr
    have hy : y = z := by
      by_contra h
      have := hz y h
      omega
    subst z
    have he' : edgeCount (laplaceMinor B x y) ≤ (m:ℤ) + s := by
      rw [edgeCount_laplaceMinor B x y hz]
      omega
    have hc := clear_or_gap _ (laplaceMinor_binary B hb x y) (ih m (by omega)) hs he'
    rw [abs_det_laplaceMinor B x y hxy hz] at hc
    exact hc.imp_left fun ⟨hd,hcl⟩ => ⟨hd, clear_unit B x y hxy hz hcl⟩

/-- After matching row i to column v, column j can only use row u. -/
theorem gap_forced {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (hA : Binary A) (ih : ∀ m < n+1, GapAt m)
    (i j u v : Fin (n+1)) (hui : u ≠ i) (hvj : v ≠ j)
    (hi : rowDegree A i = 2) (hj : columnDegree A j = 2)
    (hij : A i j = 1) (hiv : A i v = 1) (huj : A u j = 1)
    (k t : ℕ) (he : edgeCount A ≤ ((n+1 : ℕ) : ℤ) + k)
    (ht : (t : ℤ) ≤ columnDegree A v + rowDegree A u - 1 - A u v)
    (hk : 24 ≤ k) (ht' : t=2 ∨ t=3 ∨ t=5) (hlt : |A.det| < best k) :
    192*|A.det| ≤ 191*best k ∨ 192*|(laplaceMinor A i v).det| ≤ 191*best (k-t) := by
  obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hui
  obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hvj.symm
  let B := laplaceMinor A i v
  have hba : B.transpose b a = 1 := by
    simpa only [B, laplaceMinor, transpose_apply, submatrix_apply, ha, hb]
  have hbj : rowDegree B.transpose b = 1 := by
    have h : columnDegree A j = A i j + rowDegree B.transpose b := by
      simpa only [columnDegree, rowDegree, B, laplaceMinor, transpose_apply, submatrix_apply, hb]
        using Fin.sum_univ_succAbove (fun r => A r j) i
    omega
  have hau : rowDegree A u = A u v + columnDegree B.transpose a := by
    simpa only [rowDegree, columnDegree, B, laplaceMinor, transpose_apply, submatrix_apply, ha]
      using Fin.sum_univ_succAbove (fun c => A u c) v
  have he' : edgeCount B.transpose - columnDegree B.transpose a ≤ (n:ℤ) - 1 + ↑(k-t) := by
    rw [edgeCount_transpose, show edgeCount B = _ from general_edgeCount_minor A i v]
    omega
  have hx := gap_unit B.transpose (binary_transpose B (laplaceMinor_binary A hA i v))
    (fun m hm => ih m (by omega)) b a hba hbj (by omega) he'
  rw [det_transpose] at hx
  exact hx.imp_left fun ⟨hd,hcl⟩ => gap_of_clear A i v hk ht' hlt hd (clear_transpose hcl)

end SparseDet
