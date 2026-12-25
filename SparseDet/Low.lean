module

public import SparseDet.Arithmetic
public import SparseDet.LowMinors

/-! Cofactor induction at a line of degree two. -/

@[expose] public section
open Finset Matrix SparseComponent SparseComponent.TotalOnes

namespace SparseDet
variable {n : ℕ}

/-- A minor whose cost exceeds the whole budget must be singular. -/
def remainderBound (k t : ℕ) : ℤ := if t ≤ k then best (k-t) else 0

theorem remainder_three (k : ℕ) :
    remainderBound k 3 + remainderBound k 3 ≤ best k := by
  by_cases hk : 3 ≤ k
  · simpa only [remainderBound, ite_eq_left hk] using best_three k hk
  · simpa [remainderBound, hk] using (best_pos k).le

theorem remainder_pair (k : ℕ) :
    remainderBound k 2 + remainderBound k 5 ≤ best k := by
  by_cases hk : 5 ≤ k
  · simpa only [remainderBound, ite_eq_left hk, ite_eq_left (show 2 ≤ k by omega)] using best_pair k hk
  by_cases hl : 2 ≤ k
  · simpa [remainderBound, hk, hl] using best_mono (Nat.sub_le k 2)
  · simpa [remainderBound, hk, hl] using (best_pos k).le

theorem remaining_budget (B : Matrix (Fin n) (Fin n) ℤ) (hb : Binary B)
    (ih : BoundAt n) (k t : ℕ) (he : edgeCount B ≤ (n : ℤ) + k - t) :
    |B.det| ≤ remainderBound k t := by
  unfold remainderBound
  split
  · apply ih B hb
    omega
  · have hd : B.det = 0 := by
      by_contra h
      have := edge_ge_of_det B hb h
      omega
    simp [hd]

theorem second_neighbor (A : Matrix (Fin n) (Fin n) ℤ) (hA : Binary A)
    (i j : Fin n) (hd : rowDegree A i = 2) (hij : A i j = 1) :
    ∃ v, v ≠ j ∧ A i v = 1 := by
  by_contra h
  have hz (v : Fin n) (_ : v ∈ (univ : Finset (Fin n))) (hv : v ≠ j) : A i v = 0 :=
    (hA i v).resolve_right (fun h1 => h ⟨v,hv,h1⟩)
  unfold rowDegree at hd
  rw [sum_eq_single j hz (by simp)] at hd
  omega

theorem two_neighbors_only (A : Matrix (Fin n) (Fin n) ℤ) (hA : Binary A)
    (i j v : Fin n) (hd : rowDegree A i = 2) (hvj : v ≠ j)
    (hij : A i j = 1) (hiv : A i v = 1) (w : Fin n) (hwj : w ≠ j) (hwv : w ≠ v) :
    A i w = 0 := by
  have hs := sum_erase_add univ (fun z => A i z) (mem_univ j)
  have ht := sum_erase_add (univ.erase j) (fun z => A i z)
    (mem_erase.mpr ⟨hvj, mem_univ v⟩)
  have hzero : ∑ z ∈ (univ.erase j).erase v, A i z = 0 := by
    unfold rowDegree at hd
    omega
  exact (sum_eq_zero_iff_of_nonneg (fun z _ => binary_nonneg A hA i z)).mp hzero
    w (mem_erase.mpr ⟨hwv, mem_erase.mpr ⟨hwj, mem_univ w⟩⟩)

theorem pair_expansion (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (hA : Binary A)
    (i j v : Fin (n+1)) (hd : rowDegree A i = 2) (hvj : v ≠ j)
    (hij : A i j = 1) (hiv : A i v = 1) :
    |A.det| ≤ |(laplaceMinor A i j).det| + |(laplaceMinor A i v).det| := by
  rw [Matrix.det_succ_row A i, ← sum_subset (subset_univ ({j,v} : Finset _)) ?_,
    sum_pair hvj.symm]
  · apply (abs_add_le _ _).trans
    simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, hij, hiv, laplaceMinor]
    exact le_rfl
  · intro w _ hw
    simp only [mem_insert, mem_singleton, not_or] at hw
    rw [two_neighbors_only A hA i j v hd hvj hij hiv w hw.1 hw.2, mul_zero, zero_mul]

/-- A degree-one line in a first minor forces the next deletion. -/
theorem unit_step (B : Matrix (Fin n) (Fin n) ℤ) (hb : Binary B)
    (ih : ∀ m < n, BoundAt m) (x y : Fin n) (hxy : B x y = 1)
    (hr : rowDegree B x = 1) (k t : ℕ)
    (he : edgeCount B - columnDegree B y ≤ (n : ℤ) - 1 + k - t) :
    |B.det| ≤ remainderBound k t := by
  cases n with
  | zero => exact Fin.elim0 x
  | succ m =>
    obtain ⟨z, _, hz⟩ := rowDegree_one_support B hb x hr
    have hy : y = z := by
      by_contra h
      have := hz y h
      omega
    subst z
    rw [← abs_det_laplaceMinor B x y hxy hz]
    apply remaining_budget _ (laplaceMinor_binary B hb x y) (ih m (by omega))
    rw [edgeCount_laplaceMinor B x y hz]
    omega

/-- In the branch matching i to v, column j has only u left. -/
theorem forced_branch (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (hA : Binary A) (ih : ∀ m < n+1, BoundAt m)
    (i j u v : Fin (n+1)) (hui : u ≠ i) (hvj : v ≠ j)
    (hi : rowDegree A i = 2) (hj : columnDegree A j = 2)
    (hij : A i j = 1) (hiv : A i v = 1) (huj : A u j = 1)
    (k t : ℕ) (he : edgeCount A ≤ ((n+1 : ℕ) : ℤ) + k)
    (ht : (t : ℤ) ≤ columnDegree A v + rowDegree A u - 1 - A u v) :
    |(laplaceMinor A i v).det| ≤ remainderBound k t := by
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
  rw [← Matrix.det_transpose]
  apply unit_step B.transpose (binary_transpose B (laplaceMinor_binary A hA i v))
    (fun m hm => ih m (by omega)) b a hba hbj
  rw [edgeCount_transpose, show edgeCount B = _ from general_edgeCount_minor A i v]
  omega

/-- When the two degree-two lines lie on a square, subtracting row i
from row u cancels both shared entries.  The resulting column j is forced. -/
theorem square_branch (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (hA : Binary A) (ih : ∀ m < n+1, BoundAt m)
    (i j u v : Fin (n+1)) (hui : u ≠ i) (hvj : v ≠ j)
    (hi : rowDegree A i = 2) (hj : columnDegree A j = 2)
    (hij : A i j = 1) (hiv : A i v = 1) (huj : A u j = 1) (huv : A u v = 1)
    (k : ℕ) (he : edgeCount A ≤ ((n+1 : ℕ) : ℤ) + k) :
    |A.det| ≤ best k := by
  let B := A.updateRow u (A u + (-1 : ℤ) • A i)
  have hdet : B.det = A.det := A.det_updateRow_add_smul_self hui (-1)
  have hb : Binary B := by
    intro x y
    by_cases hx : x = u
    · subst x
      simp only [B, updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hy : y = j
      · left; simp [hy, huj, hij]
      by_cases hz : y = v
      · left; simp [hz, huv, hiv]
      simpa [two_neighbors_only A hA i j v hi hvj hij hiv y hy hz] using hA u y
    · simpa only [B, updateRow_ne hx] using hA x y
  have hs : edgeCount B ≤ edgeCount A := by
    apply sum_le_sum
    intro x _
    apply sum_le_sum
    intro y _
    by_cases hx : x = u
    · subst x
      simp only [B, updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have := binary_nonneg A hA i y
      omega
    · exact le_of_eq (by simp only [B, updateRow_ne hx])
  have hbji : B.transpose j i = 1 := by
    simpa only [B, transpose_apply, updateRow_ne hui.symm] using hij
  have hbj : rowDegree B.transpose j = 1 := by
    unfold rowDegree
    rw [sum_eq_single i, hbji]
    · intro x _ hx
      by_cases h : x = u
      · simp [h, B, huj, hij]
      · simpa only [B, transpose_apply, updateRow_ne h] using
          two_neighbors_only A.transpose (binary_transpose A hA) j i u hj hui hij huj x hx h
    · simp
  have hbi : columnDegree B.transpose i = 2 := by
    change rowDegree B i = 2
    simpa only [B, rowDegree, updateRow_ne hui.symm] using hi
  have h := unit_step B.transpose (binary_transpose B hb) ih j i hbji hbj k 0
    (by rw [edgeCount_transpose]; omega)
  simpa [hdet, remainderBound] using h

/-- A row of degree two between two columns of degree two permits a
forced deletion on both branches unless a square first cancels. -/
theorem middle_line (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (hA : Binary A) (ih : ∀ m < n+1, BoundAt m)
    (hd : ∀ i, 2 ≤ rowDegree A i)
    (i j v : Fin (n+1)) (hvj : v ≠ j)
    (hi : rowDegree A i = 2) (hj : columnDegree A j = 2) (hv : columnDegree A v = 2)
    (hij : A i j = 1) (hiv : A i v = 1)
    (k : ℕ) (he : edgeCount A ≤ ((n+1 : ℕ) : ℤ) + k) :
    |A.det| ≤ best k := by
  obtain ⟨u, hui, huj⟩ := second_neighbor A.transpose (binary_transpose A hA) j i hj hij
  obtain ⟨w, hwi, hwv⟩ := second_neighbor A.transpose (binary_transpose A hA) v i hv hiv
  by_cases huv : A u v = 1
  · exact square_branch A hA ih i j u v hui hvj hi hj hij hiv huj huv k he
  by_cases hwj : A w j = 1
  · exact square_branch A hA ih i v w j hwi hvj.symm hi hv hiv hij hwv hwj k he
  apply (pair_expansion A hA i j v hi hvj hij hiv).trans
  apply le_trans _ (remainder_three k)
  exact add_le_add
    (forced_branch A hA ih i v w j hwi hvj.symm hi hv hiv hij hwv k 3 he
      (by have := hd w; have := (hA w j).resolve_right hwj; omega))
    (forced_branch A hA ih i j u v hui hvj hi hj hij hiv huj k 3 he
      (by have := hd u; have := (hA u v).resolve_right huv; omega))

/-- With at least one neighbor of degree two, either three consecutive
lines of degree two occur, or the costs of the branches are at least 2 and 5. -/
theorem adjacent_lines (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (hA : Binary A) (ih : ∀ m < n+1, BoundAt m)
    (hd : ∀ i, 2 ≤ rowDegree A i) (hc : ∀ j, 2 ≤ columnDegree A j)
    (i j v : Fin (n+1)) (hvj : v ≠ j)
    (hi : rowDegree A i = 2) (hj : columnDegree A j = 2)
    (hij : A i j = 1) (hiv : A i v = 1)
    (k : ℕ) (he : edgeCount A ≤ ((n+1 : ℕ) : ℤ) + k) :
    |A.det| ≤ best k := by
  by_cases hv : columnDegree A v = 2
  · exact middle_line A hA ih hd i j v hvj hi hj hv hij hiv k he
  obtain ⟨u, hui, huj⟩ := second_neighbor A.transpose (binary_transpose A hA) j i hj hij
  by_cases hu : rowDegree A u = 2
  · simpa only [det_transpose] using
      middle_line A.transpose (binary_transpose A hA) ih hc j i u hui hj hi hu hij huj k
        (by simpa only [edgeCount_transpose] using he)
  by_cases huv : A u v = 1
  · exact square_branch A hA ih i j u v hui hvj hi hj hij hiv huj huv k he
  apply (pair_expansion A hA i j v hi hvj hij hiv).trans
  apply le_trans _ (remainder_pair k)
  apply add_le_add
  · apply remaining_budget _ (laplaceMinor_binary A hA i j) (ih n (by omega))
    rw [general_edgeCount_minor]
    omega
  · apply forced_branch A hA ih i j u v hui hvj hi hj hij hiv huj k 5 he
    have hu' := hd u
    have hv' := hc v
    have hzero := (hA u v).resolve_right huv
    omega

/-- The absolute determinant bound in the degree-two row case.
The smaller orders enter only through the literal matrix bound. -/
theorem low_bound (ih : ∀ m < n, BoundAt m) (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : Binary A) (hdet : A.det ≠ 0)
    (hd : ∀ i, 2 ≤ rowDegree A i) (hc : ∀ j, 2 ≤ columnDegree A j)
    (h : ∃ i, rowDegree A i = 2) (k : ℕ) (he : edgeCount A ≤ (n:ℤ) + k) :
    |A.det| ≤ best k := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hij⟩ : ∃ j, A i j = 1 := by
    by_contra h
    exact hdet (Matrix.det_eq_zero_of_row_eq_zero i
      (fun j => (hA i j).resolve_right (fun hij => h ⟨j,hij⟩)))
  obtain ⟨v, hvj, hiv⟩ := second_neighbor A hA i j hi hij
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    by_cases hj : columnDegree A j = 2
    · exact adjacent_lines A hA ih hd hc i j v hvj hi hj hij hiv k he
    by_cases hv : columnDegree A v = 2
    · exact adjacent_lines A hA ih hd hc i v j hvj.symm hi hv hiv hij k he
    apply (pair_expansion A hA i j v hi hvj hij hiv).trans
    apply le_trans _ (remainder_three k)
    apply add_le_add
    · apply remaining_budget _ (laplaceMinor_binary A hA i j) (ih m (by omega))
      rw [general_edgeCount_minor]
      have := hc j
      omega
    · apply remaining_budget _ (laplaceMinor_binary A hA i v) (ih m (by omega))
      rw [general_edgeCount_minor]
      have := hc v
      omega

end SparseDet
