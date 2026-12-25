module

public import SparseDet.FiveForms
import Mathlib.Tactic.FinCases

/-! A row of size four forces the four remaining pairs. -/
@[expose] public section
open Finset Matrix SparseComponent SparseComponent.TotalOnes
namespace SparseDet

theorem five_star (A : Matrix (Fin 5) (Fin 5) ℤ) (hb : Binary A)
    (hne : A.det ≠ 0) (hs : SquareFreeAtTwo A)
    (h0 : A 0 = ![1,1,1,1,0]) (hd : ∀ i, i ≠ 0 → rowDegree A i = 2) :
    ∃ e f : Equiv.Perm (Fin 5), A.submatrix e f = starFive := by
  apply five_rows A starFive hne (Equiv.refl _)
  intro i
  by_cases hi : i = 0
  · subst i
    exact ⟨0, h0⟩
  have hr := hd i hi
  have hu (x : Fin 5) (hx : x ≠ 4) : A 0 x = 1 := by
    rw [h0]
    fin_cases x <;> first | rfl | contradiction
  have he : A i 4 = 1 := by
    by_contra h4
    obtain ⟨j, _, hj⟩ := exists_ne_zero_of_sum_ne_zero
      (show ∑ j, A i j ≠ 0 from hr.trans_ne (by decide))
    have hj' := (hb i j).resolve_left hj
    obtain ⟨v, hv, hv'⟩ := second_neighbor _ hb i j hr hj'
    exact hs i 0 j v (Ne.symm hi) hv hr hj' hv' (hu j (by rintro rfl; contradiction))
      (hu v (by rintro rfl; contradiction))
  obtain ⟨v, hv, hv'⟩ := second_neighbor _ hb i 4 hr he
  have hw (j : Fin 5) : A i j = if j = 4 ∨ j = v then 1 else 0 := by
    split
    · rename_i h
      rcases h with rfl|rfl <;> assumption
    · rename_i h
      exact two_neighbors_only _ hb i 4 v hr hv he hv' j (not_or.mp h).1 (not_or.mp h).2
  refine ⟨v+1, ?_⟩
  funext j
  change A i j = _
  rw [hw]
  fin_cases v <;> first | contradiction | fin_cases j <;> decide

theorem five_values :
    |starFive.det| = 4 ∧ |crossFive.det| = 4 ∧ |twinFive.det| = 4 := by
  refine ⟨?_,?_,?_⟩ <;> rw [det_succ_row _ 0] <;>
    simp only [Fin.sum_univ_succ, univ_eq_empty, sum_empty] <;>
    simp only [det_succ_row (n := 3) _ 0, det_fin_three, Fin.sum_univ_succ,
      univ_eq_empty, sum_empty] <;> decide

end SparseDet
