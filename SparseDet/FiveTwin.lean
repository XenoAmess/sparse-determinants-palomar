module

public import SparseDet.FiveForms
import Mathlib.Tactic.FinCases

/-! The two heavy rows have two common columns. In each heavy triple
the three remaining rows must each use exactly one of the columns. -/

@[expose] public section
open Finset Matrix SparseComponent SparseComponent.TotalOnes
namespace SparseDet

private theorem twin_capacity (A : Matrix (Fin 5) (Fin 5) ℤ) (hb : Binary A)
    (hs : SquareFreeAtTwo A) (u v : Fin 5) (hv0 : v ≠ 0) (hv1 : v ≠ 1)
    (hu0 : A u 0 = 1) (hu1 : A u 1 = 1) (huv : A u v = 1)
    (i : Fin 5) (hui : u ≠ i) (hi : rowDegree A i = 2) :
    A i 0 + A i 1 + A i v ≤ 1 := by
  have h01 (x : A i 0 = 1) (y : A i 1 = 1) :=
    hs i u 0 1 hui (by decide) hi x y hu0 hu1
  have h0v (x : A i 0 = 1) (z : A i v = 1) :=
    hs i u 0 v hui hv0 hi x z hu0 huv
  have h1v (y : A i 1 = 1) (z : A i v = 1) :=
    hs i u 1 v hui hv1 hi y z hu1 huv
  rcases hb i 0 with x | x <;> rcases hb i 1 with y | y <;> rcases hb i v with z | z <;>
    first | exact (h01 x y).elim | exact (h0v x z).elim | exact (h1v y z).elim | omega

private theorem twin_saturate (A : Matrix (Fin 5) (Fin 5) ℤ)
    (c0 : 1 ≤ A 2 0 + A 3 0 + A 4 0) (c1 : 1 ≤ A 2 1 + A 3 1 + A 4 1)
    (v : Fin 5) (cv : 1 ≤ A 2 v + A 3 v + A 4 v)
    (cap : ∀ i, i ≠ 0 → i ≠ 1 → A i 0 + A i 1 + A i v ≤ 1) :
    ∀ i, i ≠ 0 → i ≠ 1 → A i 0 + A i 1 + A i v = 1 := by
  have a := cap 2 (by decide) (by decide)
  have b := cap 3 (by decide) (by decide)
  have c := cap 4 (by decide) (by decide)
  intro i
  fin_cases i <;> simp <;> omega

private theorem twin_row (A : Matrix (Fin 5) (Fin 5) ℤ) (hb : Binary A)
    (i : Fin 5) (hi : rowDegree A i = 2)
    (h2 : A i 0 + A i 1 + A i 2 = 1) (h3 : A i 0 + A i 1 + A i 3 = 1) :
    ∃ u, A i = twinFive u := by
  unfold rowDegree at hi
  rw [Fin.sum_univ_five] at hi
  have h := binary_nonneg A hb i 2
  rcases hb i 0 with x | x <;> rcases hb i 1 with y | y
  · refine ⟨4, ?_⟩
    funext j
    fin_cases j <;> simp [twinFive] <;> omega
  · refine ⟨3, ?_⟩
    funext j
    fin_cases j <;> simp [twinFive] <;> omega
  · refine ⟨2, ?_⟩
    funext j
    fin_cases j <;> simp [twinFive] <;> omega
  · omega

/-- If the two triples have two common columns, every low row is supported
on one of the pairs 04, 14 or 23. Nonsingularity forces all three. -/
theorem five_twin (A : Matrix (Fin 5) (Fin 5) ℤ) (hb : Binary A) (hne : A.det ≠ 0)
    (hs : SquareFreeAtTwo A) (ht : SquareFreeAtTwo A.transpose)
    (hc : ∀ j, 2 ≤ columnDegree A j)
    (h0 : A 0 = ![1,1,1,0,0]) (h1 : A 1 = ![1,1,0,1,0])
    (hd : ∀ i, i ≠ 0 → i ≠ 1 → rowDegree A i = 2) :
    ∃ e f : Equiv.Perm (Fin 5), A.submatrix e f = twinFive := by
  have c0 : 3 ≤ columnDegree A 0 := by
    by_contra! h
    have hd0 : rowDegree A.transpose 0 = 2 := by
      rw [rowDegree_transpose]
      have := hc 0
      omega
    apply ht 0 1 0 1 (by decide) (by decide) hd0 <;> simp [h0, h1]
  have c1 : 3 ≤ columnDegree A 1 := by
    by_contra! h
    have hd1 : rowDegree A.transpose 1 = 2 := by
      rw [rowDegree_transpose]
      have := hc 1
      omega
    apply ht 1 0 0 1 (by decide) (by decide) hd1 <;> simp [h0, h1]
  have c2 := hc 2
  have c3 := hc 3
  simp [columnDegree, Fin.sum_univ_five, h0, h1] at c0 c1 c2 c3
  have d0 : 1 ≤ A 2 0 + A 3 0 + A 4 0 := by omega
  have d1 : 1 ≤ A 2 1 + A 3 1 + A 4 1 := by omega
  have f2 := twin_saturate A d0 d1 2 (by omega) fun i hi0 hi1 =>
    twin_capacity A hb hs 0 2 (by decide) (by decide) (by simp [h0]) (by simp [h0])
      (by simp [h0]) i (Ne.symm hi0) (hd i hi0 hi1)
  have f3 := twin_saturate A d0 d1 3 (by omega) fun i hi0 hi1 =>
    twin_capacity A hb hs 1 3 (by decide) (by decide) (by simp [h1]) (by simp [h1])
      (by simp [h1]) i (Ne.symm hi1) (hd i hi0 hi1)
  apply five_rows A twinFive hne (Equiv.refl _)
  intro i
  change ∃ u, A i = twinFive u
  by_cases hi0 : i = 0
  · subst i
    exact ⟨0, h0⟩
  by_cases hi1 : i = 1
  · subst i
    exact ⟨1, h1⟩
  exact twin_row A hb i (hd i hi0 hi1) (f2 i hi0 hi1) (f3 i hi0 hi1)

end SparseDet
