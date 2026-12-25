module

public import SparseDet.Rigidity

/-! The two connected equality cases of small order. -/

@[expose] public section
open Finset Matrix SparseComponent SparseComponent.TotalOnes

namespace SparseDet

private theorem triangle_rows {A : Matrix (Fin 3) (Fin 3) ℤ}
    (t : Tight A 3) (h : Joined A) : ∀ i, rowDegree A i = 2 := by
  have e : ∑ _i : Fin 3, (2 : ℤ) = ∑ i, rowDegree A i := by
    change _ = edgeCount A
    rw [t.cost]
    norm_num
  exact fun i => ((sum_eq_sum_iff_of_le (fun u _ => joined_min t h u)).mp e i (mem_univ i)).symm

/-- All rows and columns of the order-three connected extremizer have degree two. -/
theorem triangle_shape {A : Matrix (Fin 3) (Fin 3) ℤ} (t : Tight A 3) (h : Joined A) :
    (∀ i, rowDegree A i = 2) ∧ (∀ j, columnDegree A j = 2) :=
  ⟨triangle_rows t h, triangle_rows t.tr h.tr⟩

private theorem theta_rows {A : Matrix (Fin 4) (Fin 4) ℤ}
    (t : Tight A 5) (h : Joined A) :
    ∃ i, rowDegree A i = 3 ∧ ∀ u, u ≠ i → rowDegree A u = 2 := by
  have he : ∑ i, rowDegree A i = 9 := by
    change edgeCount A = 9
    rw [t.cost]
    norm_num
  obtain ⟨i, hi⟩ : ∃ i, rowDegree A i ≠ 2 := by
    by_contra! htwo
    norm_num [htwo] at he
  have hd := joined_min t h i
  have hs := sum_erase_add univ (rowDegree A) (mem_univ i)
  have hm : (∑ _u ∈ univ.erase i, (2 : ℤ)) = 6 := by
    rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    norm_num
  have hle := sum_le_sum (s := univ.erase i) (fun u _ => joined_min t h u)
  refine ⟨i, by omega, ?_⟩
  have heq : (∑ _u ∈ univ.erase i, (2 : ℤ)) = ∑ u ∈ univ.erase i, rowDegree A u := by omega
  exact fun u hu => ((sum_eq_sum_iff_of_le (fun x _ => joined_min t h x)).mp heq u
    (mem_erase.mpr ⟨hu, mem_univ u⟩)).symm

/-- A low row avoiding the unique high column would have two low
neighbours and hence force the order-three case. -/
private theorem theta_incidence {A : Matrix (Fin 4) (Fin 4) ℤ}
    (t : Tight A 5) (h : Joined A) (i j : Fin 4)
    (hi : rowDegree A i = 2) (hc : ∀ v, v ≠ j → columnDegree A v = 2) : A i j = 1 := by
  by_contra hn
  have hcenter : Center A i :=
    ⟨hi, fun v hv => hc v (fun e => hn (e ▸ hv))⟩
  have := center_eq t h (joined_min t h) (joined_min t.tr h.tr) i hcenter
  omega

/-- The high lines miss one another, and every other line meets
the opposite high line. The residual three-by-three support is a matching. -/
theorem theta_shape {A : Matrix (Fin 4) (Fin 4) ℤ} (t : Tight A 5) (h : Joined A) :
    ∃ i j, rowDegree A i = 3 ∧ columnDegree A j = 3 ∧ A i j = 0 ∧
      (∀ u, u ≠ i → rowDegree A u = 2 ∧ A u j = 1) ∧
      (∀ v, v ≠ j → columnDegree A v = 2 ∧ A i v = 1) := by
  obtain ⟨i, hi, hr⟩ := theta_rows t h
  obtain ⟨j, hj, hc⟩ := theta_rows t.tr h.tr
  have hrj (u) (hu : u ≠ i) := theta_incidence t h u j (hr u hu) hc
  have hic (v) (hv : v ≠ j) := theta_incidence t.tr h.tr v i (hc v hv) hr
  refine ⟨i, j, hi, hj, ?_, fun u hu => ⟨hr u hu, hrj u hu⟩,
    fun v hv => ⟨hc v hv, hic v hv⟩⟩
  have hs : (∑ u ∈ univ.erase i, A u j) + A i j = 3 :=
    (sum_erase_add univ (fun u => A u j) (mem_univ i)).trans hj
  have he : (∑ u ∈ univ.erase i, A u j) = ∑ _u ∈ univ.erase i, (1 : ℤ) :=
    sum_congr rfl (fun u hu => hrj u (mem_erase.mp hu).1)
  rw [he, sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at hs
  norm_num at hs
  omega

end SparseDet
