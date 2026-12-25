module

public import SparseDet.FiveForms
import Mathlib.Tactic.FinCases

/-! The three order-five representatives satisfy the line and edge conditions.
Row degree separates the first from the other two. The sizes of pairwise
row intersections distinguish the remaining pair. -/

@[expose] public section
open Matrix SparseComponent SparseComponent.TotalOnes

namespace SparseDet

theorem starFive_data :
    Binary starFive ∧ edgeCount starFive = 12 ∧ (∀ i, 2 ≤ rowDegree starFive i) ∧
      (∀ j, 2 ≤ columnDegree starFive j) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> decide
  · simp [edgeCount, rowDegree, Fin.sum_univ_five, starFive]
  · intro i; fin_cases i <;> simp [rowDegree, Fin.sum_univ_five, starFive]
  · intro j; fin_cases j <;> simp [columnDegree, Fin.sum_univ_five, starFive]

theorem crossFive_data :
    Binary crossFive ∧ edgeCount crossFive = 12 ∧ (∀ i, 2 ≤ rowDegree crossFive i) ∧
      (∀ j, 2 ≤ columnDegree crossFive j) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> decide
  · simp [edgeCount, rowDegree, Fin.sum_univ_five, crossFive]
  · intro i; fin_cases i <;> simp [rowDegree, Fin.sum_univ_five, crossFive]
  · intro j; fin_cases j <;> simp [columnDegree, Fin.sum_univ_five, crossFive]

theorem twinFive_data :
    Binary twinFive ∧ edgeCount twinFive = 12 ∧ (∀ i, 2 ≤ rowDegree twinFive i) ∧
      (∀ j, 2 ≤ columnDegree twinFive j) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> decide
  · simp [edgeCount, rowDegree, Fin.sum_univ_five, twinFive]
  · intro i; fin_cases i <;> simp [rowDegree, Fin.sum_univ_five, twinFive]
  · intro j; fin_cases j <;> simp [columnDegree, Fin.sum_univ_five, twinFive]

private theorem not_star (A : Matrix (Fin 5) (Fin 5) ℤ) (hr : ∀ i, rowDegree A i ≤ 3)
    (e f : Equiv.Perm (Fin 5)) : A.submatrix e f ≠ starFive := by
  intro he
  have hd : rowDegree (A.submatrix e f) 0 = rowDegree A (e 0) :=
    Equiv.sum_comp f (A (e 0))
  rw [he, show rowDegree starFive 0 = 4 by simp [rowDegree, Fin.sum_univ_five, starFive]] at hd
  have := hr (e 0)
  omega

private theorem cross_not_twin (e f : Equiv.Perm (Fin 5)) :
    crossFive.submatrix e f ≠ twinFive := by
  have hl (i j : Fin 5) (h : i ≠ j) : gram crossFive i j ≤ 1 := by
    fin_cases i <;> fin_cases j <;> first | contradiction | simp [gram, Fin.sum_univ_five, crossFive]
  intro he
  have hg : gram (crossFive.submatrix e f) 0 1 = gram crossFive (e 0) (e 1) :=
    Equiv.sum_comp f (fun j => crossFive (e 0) j * crossFive (e 1) j)
  rw [he, show gram twinFive 0 1 = 2 by simp [gram, Fin.sum_univ_five, twinFive]] at hg
  have := hl (e 0) (e 1) (e.injective.ne (by decide))
  omega

private theorem reverse_ne {A B : Matrix (Fin 5) (Fin 5) ℤ}
    (h : ∀ e f : Equiv.Perm (Fin 5), A.submatrix e f ≠ B)
    (e f : Equiv.Perm (Fin 5)) : B.submatrix e f ≠ A := by
  intro he
  apply h e.symm f.symm
  rw [← he]
  ext i j
  simp only [submatrix_apply, Equiv.apply_symm_apply]

/-- No independent row and column permutations take any of the three
representatives to either of the others. -/
theorem five_distinct (e f : Equiv.Perm (Fin 5)) :
    starFive.submatrix e f ≠ crossFive ∧ starFive.submatrix e f ≠ twinFive ∧
    crossFive.submatrix e f ≠ starFive ∧ crossFive.submatrix e f ≠ twinFive ∧
    twinFive.submatrix e f ≠ starFive ∧ twinFive.submatrix e f ≠ crossFive := by
  have hc := not_star crossFive (by
    intro i; fin_cases i <;> simp [rowDegree, Fin.sum_univ_five, crossFive])
  have ht := not_star twinFive (by
    intro i; fin_cases i <;> simp [rowDegree, Fin.sum_univ_five, twinFive])
  exact ⟨reverse_ne hc e f, reverse_ne ht e f, hc e f, cross_not_twin e f, ht e f,
    reverse_ne cross_not_twin e f⟩

end SparseDet
