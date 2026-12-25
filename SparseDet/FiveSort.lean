module

public import SparseDet.Base
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases

/-! A finite normal form for nonsingular matrices of order five and excess seven. -/

@[expose] public section
open Finset Matrix SparseComponent SparseComponent.TotalOnes

namespace SparseDet

/-- The one or two rows with degree above two, placed first and normalized. -/
def FiveHead (B : Matrix (Fin 5) (Fin 5) ℤ) : Prop :=
  (B 0 = ![1,1,1,1,0] ∧ ∀ i, i ≠ 0 → rowDegree B i = 2) ∨
  (B 0 = ![1,1,1,0,0] ∧ B 1 = ![1,0,0,1,1] ∧
    ∀ i, i ≠ 0 → i ≠ 1 → rowDegree B i = 2) ∨
  (B 0 = ![1,1,1,0,0] ∧ B 1 = ![1,1,0,1,0] ∧
    ∀ i, i ≠ 0 → i ≠ 1 → rowDegree B i = 2)

private theorem five_degrees (d : Fin 5 → ℤ) (h : Antitone d)
    (hs : ∑ i, d i = 12) (hm : ∀ i, 2 ≤ d i) :
    (d 0 = 4 ∧ ∀ i, i ≠ 0 → d i = 2) ∨
      (d 0 = 3 ∧ d 1 = 3 ∧ ∀ i, i ≠ 0 → i ≠ 1 → d i = 2) := by
  rw [Fin.sum_univ_five] at hs
  have h1 := h (show (0 : Fin 5) ≤ 1 by decide)
  have h2 := h (show (1 : Fin 5) ≤ 2 by decide)
  have h3 := h (show (2 : Fin 5) ≤ 3 by decide)
  have h4 := h (show (3 : Fin 5) ≤ 4 by decide)
  have h5 := hm 4
  by_cases h0 : d 0 = 4
  · left
    refine ⟨h0, ?_⟩
    intro i
    fin_cases i <;> simp <;> omega
  · right
    refine ⟨by omega, by omega, ?_⟩
    intro i
    fin_cases i <;> simp <;> omega

private theorem five_first (x : Fin 5 → ℤ) (hd : Antitone x) (hb : ∀ j, x j = 0 ∨ x j = 1) :
    ((∑ j, x j) = 4 → x = ![1,1,1,1,0]) ∧ ((∑ j, x j) = 3 → x = ![1,1,1,0,0]) := by
  rw [Fin.sum_univ_five]
  have h1 := hd (show (0 : Fin 5) ≤ 1 by decide)
  have h2 := hd (show (1 : Fin 5) ≤ 2 by decide)
  have h3 := hd (show (2 : Fin 5) ≤ 3 by decide)
  have h4 := hd (show (3 : Fin 5) ≤ 4 by decide)
  have h0 := hb 0
  have h5 := hb 4
  have hx := hb 2
  have hy := hb 3
  constructor <;> intro hs <;> funext i <;> fin_cases i <;> simp <;> omega

private theorem five_second (x y : Fin 5 → ℤ) (hx : x = ![1,1,1,0,0])
    (hy : ∑ j, y j = 3) (hb : ∀ j, y j = 0 ∨ y j = 1)
    (h : Antitone (fun j => 2*x j + y j)) (hne : x ≠ y) :
    y = ![1,0,0,1,1] ∨ y = ![1,1,0,1,0] := by
  subst x
  rw [Fin.sum_univ_five] at hy
  have h1 := h (show (0 : Fin 5) ≤ 1 by decide)
  have h2 := h (show (1 : Fin 5) ≤ 2 by decide)
  have h4 := h (show (3 : Fin 5) ≤ 4 by decide)
  simp at h1 h2 h4
  have hb0 := hb 0
  have hb1 := hb 1
  have hb2 := hb 2
  have hb3 := hb 3
  have hb4 := hb 4
  have ht : y 2 ≠ 1 := by
    intro hbad
    apply hne
    funext i
    fin_cases i <;> simp <;> omega
  rcases hb1 with ha | ha
  · left
    funext i
    fin_cases i <;> simp <;> omega
  · right
    funext i
    fin_cases i <;> simp <;> omega

/-- Sort the row degrees, then sort the columns lexicographically by their
first two entries. Equal first and second rows are excluded by nonsingularity. -/
theorem five_sort (A : Matrix (Fin 5) (Fin 5) ℤ) (hA : Binary A)
    (he : edgeCount A = 12) (hd : ∀ i, 2 ≤ rowDegree A i) (hdet : A.det ≠ 0) :
    ∃ e f : Equiv.Perm (Fin 5), FiveHead (A.submatrix e f) := by
  let e := Tuple.sortDesc (rowDegree A)
  let key (j : Fin 5) := 2 * A (e 0) j + A (e 1) j
  let f := Tuple.sortDesc key
  let B := A.submatrix e f
  have hb : Binary B := fun i j => hA (e i) (f j)
  have hr : rowDegree B = rowDegree A ∘ e := by
    funext i
    exact Equiv.sum_comp f (A (e i))
  have hmono : Antitone (rowDegree B) := by
    rw [hr]
    exact Tuple.antitone_sortDesc _
  have hsum : ∑ i, rowDegree B i = 12 := by
    rw [hr]
    exact (Equiv.sum_comp e (rowDegree A)).trans he
  have hmin (i) : 2 ≤ rowDegree B i := by
    rw [hr]
    exact hd (e i)
  have hs : Antitone (fun j => 2 * B 0 j + B 1 j) := Tuple.antitone_sortDesc key
  have hfirst : Antitone (B 0) := by
    intro i j hij
    have h := hs hij
    change 2 * B 0 j + B 1 j ≤ 2 * B 0 i + B 1 i at h
    have := binary_le_one B hb 1 i
    have := binary_nonneg B hb 1 j
    omega
  have hn : B 0 ≠ B 1 := by
    intro h
    apply hdet
    apply Matrix.det_zero_of_row_eq (e.injective.ne (by decide : (0 : Fin 5) ≠ 1))
    funext v
    obtain ⟨u, rfl⟩ := f.surjective v
    exact congrFun h u
  refine ⟨e, f, ?_⟩
  obtain ⟨h4, h3⟩ := five_first _ hfirst (hb 0)
  rcases five_degrees _ hmono hsum hmin with ⟨d0, ht⟩ | ⟨d0, d1, ht⟩
  · exact Or.inl ⟨h4 d0, ht⟩
  · right
    have hx := h3 d0
    exact (five_second _ _ hx d1 (hb 1) hs hn).imp (fun hy => ⟨hx, hy, ht⟩)
      (fun hy => ⟨hx, hy, ht⟩)

end SparseDet
