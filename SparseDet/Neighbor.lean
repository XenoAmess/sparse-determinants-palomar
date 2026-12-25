module

public import SparseDet.RigidBase
public import SparseDet.Strict

/-! Local restrictions on a degree-two line of a tight matrix. -/

@[expose] public section
open Finset Matrix SparseComponent SparseComponent.TotalOnes

namespace SparseDet
variable {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}

/-- The edge budget of a maximizer at a strict increase cannot be slack. -/
theorem efficient_cost (hA : Binary A) (hk : Efficient k)
    (he : edgeCount A ≤ (n : ℤ) + k) (heq : |A.det| = best k) :
    edgeCount A = (n : ℤ) + k := by
  by_contra h
  have hs := upper n A hA (k-1) (by omega)
  rw [heq] at hs
  exact (best_strict hk).not_ge hs

/-- A square containing a degree-two row would allow cancellation while
preserving the binary entries and the determinant. -/
theorem no_square_two (t : Tight A k) (i u j v : Fin n)
    (hui : u ≠ i) (hvj : v ≠ j) (hi : rowDegree A i = 2)
    (hij : A i j = 1) (hiv : A i v = 1) (huj : A u j = 1) (huv : A u v = 1) :
    False := by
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
      simpa [two_neighbors_only A t.bin i j v hi hvj hij hiv y hy hz] using t.bin u y
    · simpa only [B, updateRow_ne hx] using t.bin x y
  have hle (x y : Fin n) : B x y ≤ A x y := by
    by_cases hx : x = u
    · subst x
      simp only [B, updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have := binary_nonneg A t.bin i y
      omega
    · exact le_of_eq (by simp only [B, updateRow_ne hx])
  have hlt : edgeCount B < edgeCount A := by
    apply sum_lt_sum (fun x _ => sum_le_sum (fun y _ => hle x y))
    refine ⟨u, mem_univ u, sum_lt_sum (fun y _ => hle u y) ?_⟩
    exact ⟨j, mem_univ j, by simp [B, huj, hij]⟩
  rw [t.cost] at hlt
  exact hlt.ne (efficient_cost hb t.eff hlt.le (by rw [hdet, t.eq]))

/-- Two columns of degree at least three already cost four excess edges. -/
private theorem two_large_cost (t : Tight A k) (j v : Fin n)
    (hvj : v ≠ j) (hj : 3 ≤ columnDegree A j) (hv : 3 ≤ columnDegree A v) :
    4 ≤ k := by
  have hs := sum_le_sum_of_subset_of_nonneg (f := fun c => columnDegree A c - 1)
    (subset_univ ({j,v} : Finset _)) (fun c _ _ => by
      have := columnDegree_pos_of_det_ne_zero A t.bin t.ne c
      omega)
  have hsum : ∑ c, columnDegree A c = (n : ℤ) + k := t.tr.cost
  rw [sum_pair hvj.symm, sum_sub_distrib, hsum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hs
  omega

/-- The two exceptional strict jumps in the doubled three-step bound
are incompatible with equality. -/
private theorem efficient_after_three (hk : Efficient k) (h4 : 4 ≤ k)
    (he : best k ≤ best (k-3) + best (k-3)) : Efficient (k-3) := by
  have h5 : k ≠ 5 := by rintro rfl; revert he; decide
  have h10 : k ≠ 10 := by rintro rfl; revert he; decide
  unfold Efficient at *
  omega

/-- Both cofactor branches would themselves have to be tight. -/
private theorem high_deletion {B : Matrix (Fin (n+1)) (Fin (n+1)) ℤ}
    (t : Tight B k) (i j v : Fin (n+1))
    (hvj : v ≠ j) (hi : rowDegree B i = 2) (hij : B i j = 1) (hiv : B i v = 1)
    (hj : 3 ≤ columnDegree B j) (hv : 3 ≤ columnDegree B v) :
    Tight (laplaceMinor B i j) (k-3) ∧ columnDegree B j = 3 := by
  have h4 := two_large_cost t j v hvj hj hv
  have hcost := t.cost
  have hsmall (w : Fin (n+1)) (hw : 3 ≤ columnDegree B w) (hiw : B i w = 1) :
      edgeCount (laplaceMinor B i w) ≤ (n : ℤ) + ↑(k-3) := by
    rw [general_edgeCount_minor]
    omega
  have hbj := laplaceMinor_binary B t.bin i j
  have hbv := laplaceMinor_binary B t.bin i v
  have hj' := upper n _ hbj (k-3) (hsmall j hj hij)
  have hv' := upper n _ hbv (k-3) (hsmall v hv hiv)
  have h := pair_expansion B t.bin i j v hi hvj hij hiv
  rw [t.eq] at h
  have heff := efficient_after_three t.eff h4 (by omega)
  have hb := best_three k (by omega)
  have heq : |(laplaceMinor B i j).det| = best (k-3) := by omega
  have hc := efficient_cost hbj heff (hsmall j hj hij) heq
  refine ⟨⟨hbj, hc, heq, heff⟩, ?_⟩
  rw [general_edgeCount_minor] at hc
  omega

/-- Row and column counts after one deletion, with literal surviving indices. -/
theorem rowDegree_minor {B : Matrix (Fin (n+1)) (Fin (n+1)) ℤ}
    (i j : Fin (n+1)) (a : Fin n) :
    rowDegree B (i.succAbove a) =
      B (i.succAbove a) j + rowDegree (laplaceMinor B i j) a :=
  Fin.sum_univ_succAbove (fun c => B (i.succAbove a) c) j

theorem columnDegree_minor {B : Matrix (Fin (n+1)) (Fin (n+1)) ℤ}
    (i j : Fin (n+1)) (b : Fin n) :
    columnDegree B (j.succAbove b) =
      B i (j.succAbove b) + columnDegree (laplaceMinor B i j) b :=
  Fin.sum_univ_succAbove (fun r => B r (j.succAbove b)) i

/-- In the other branch a surviving degree-two row incident with v
would become a unit row. Its forced column cannot have lost an edge. -/
private theorem forbids_two {B : Matrix (Fin (n+1)) (Fin (n+1)) ℤ}
    (t : Tight B k) (i j v : Fin (n+1))
    (hvj : v ≠ j) (hi : rowDegree B i = 2) (hij : B i j = 1) (hiv : B i v = 1)
    (tv : Tight (laplaceMinor B i v) (k-3)) (a : Fin n)
    (hav : B (i.succAbove a) v = 1) (ha : rowDegree B (i.succAbove a) = 2) :
    False := by
  have hui := Fin.succAbove_ne i a
  have huj : B (i.succAbove a) j = 0 :=
    (t.bin _ j).resolve_right (fun h => no_square_two t i _ j v hui hvj hi hij hiv h hav)
  have hru : rowDegree (laplaceMinor B i v) a = 1 := by
    have := rowDegree_minor (B := B) i v a
    omega
  obtain ⟨c, hac, _⟩ := rowDegree_one_support _ tv.bin a hru
  have hcc := tv.unit a c hru hac
  change B (i.succAbove a) (v.succAbove c) = 1 at hac
  have hcj : v.succAbove c ≠ j := fun h => by rw [h] at hac; omega
  have hic := two_neighbors_only B t.bin i j v hi hvj hij hiv _ hcj (Fin.succAbove_ne v c)
  have hc : columnDegree B (v.succAbove c) = 1 := by
    rw [columnDegree_minor i v c, hic, hcc, zero_add]
  have hr : rowDegree B (i.succAbove a) = 1 := t.tr.unit _ _ hc hac
  omega

/-- Every degree-two row of a tight matrix meets a degree-two column. -/
theorem two_neighbor (t : Tight A k) (i : Fin n) (hi : rowDegree A i = 2) :
    HasTwo A i := by
  induction n generalizing k with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    by_contra hno
    have hc (w : Fin (m+1)) (hw : A i w = 1) : 3 ≤ columnDegree A w := by
      have hp := columnDegree_pos_of_det_ne_zero A t.bin t.ne w
      have h1 : columnDegree A w ≠ 1 := fun h => by
        have hu : rowDegree A i = 1 := t.tr.unit w i h hw
        omega
      have h2 : columnDegree A w ≠ 2 := fun h => hno ⟨w,hw,h⟩
      omega
    obtain ⟨j, hij⟩ : ∃ j, A i j = 1 := by
      by_contra h
      exact t.ne (Matrix.det_eq_zero_of_row_eq_zero i
        (fun j => (t.bin i j).resolve_right (fun hij => h ⟨j,hij⟩)))
    obtain ⟨v, hvj, hiv⟩ := second_neighbor A t.bin i j hi hij
    have ⟨tj, _⟩ := high_deletion t i j v hvj hi hij hiv (hc j hij) (hc v hiv)
    have ⟨tv, hv⟩ := high_deletion t i v j hvj.symm hi hiv hij (hc v hiv) (hc j hij)
    obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hvj
    have hcb : columnDegree (laplaceMinor A i j) b = 2 := by
      have h := columnDegree_minor (B := A) i j b
      rw [hb, hv, hiv] at h
      omega
    obtain ⟨a, hav, ha⟩ := ih tj.tr b hcb
    change A (i.succAbove a) (j.succAbove b) = 1 at hav
    rw [hb] at hav
    have hui := Fin.succAbove_ne i a
    have huj : A (i.succAbove a) j = 0 :=
      (t.bin _ j).resolve_right (fun h => no_square_two t i _ j v hui hvj hi hij hiv h hav)
    change rowDegree (laplaceMinor A i j) a = 2 at ha
    apply forbids_two t i j v hvj hi hij hiv tv a hav
    rw [rowDegree_minor i j a, huj, ha, zero_add]

end SparseDet
