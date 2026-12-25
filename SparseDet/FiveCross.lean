module

public import SparseDet.FiveForms
import Mathlib.Tactic.FinCases

/-! Five rows with two degree-three rows sharing exactly one column. -/
@[expose] public section
open Finset Matrix SparseComponent SparseComponent.TotalOnes
namespace SparseDet

/-- Supports 13, 14, 23 and 24 in zero-based numbering. -/
private def crossRows : Fin 4 → Fin 5 → ℤ :=
  ![![0,1,0,1,0], ![0,1,0,0,1], ![0,0,1,1,0], ![0,0,1,0,1]]

private theorem cross_low (A : Matrix (Fin 5) (Fin 5) ℤ) (hb : Binary A)
    (hs : SquareFreeAtTwo A) (h0 : A 0 = ![1,1,1,0,0]) (h1 : A 1 = ![1,0,0,1,1])
    (i : Fin 5) (hi0 : i ≠ 0) (hi1 : i ≠ 1) (hd : rowDegree A i = 2) :
    ∃ a : Fin 4, A i = crossRows a := by
  have left (j v : Fin 5) (hv : v ≠ j) (hj0 : A 0 j = 1) (hv0 : A 0 v = 1)
      (hj : A i j = 1) (hv' : A i v = 1) := hs i 0 j v hi0.symm hv hd hj hv' hj0 hv0
  have right (j v : Fin 5) (hv : v ≠ j) (hj1 : A 1 j = 1) (hv1 : A 1 v = 1)
      (hj : A i j = 1) (hv' : A i v = 1) := hs i 1 j v hi1.symm hv hd hj hv' hj1 hv1
  have h01 := left 0 1 (by decide) (by rw [h0]; rfl) (by rw [h0]; rfl)
  have h02 := left 0 2 (by decide) (by rw [h0]; rfl) (by rw [h0]; rfl)
  have h12 := left 1 2 (by decide) (by rw [h0]; rfl) (by rw [h0]; rfl)
  have h03 := right 0 3 (by decide) (by rw [h1]; rfl) (by rw [h1]; rfl)
  have h04 := right 0 4 (by decide) (by rw [h1]; rfl) (by rw [h1]; rfl)
  have h34 := right 3 4 (by decide) (by rw [h1]; rfl) (by rw [h1]; rfl)
  change ∑ j, A i j = 2 at hd
  rw [Fin.sum_univ_five] at hd
  have b0 := hb i 0
  have b1 := hb i 1
  have b2 := hb i 2
  have b3 := hb i 3
  have b4 := hb i 4
  have hz : A i 0 = 0 := by
    apply b0.resolve_right
    intro he
    have z1 := b1.resolve_right (h01 he)
    have z2 := b2.resolve_right (h02 he)
    have z3 := b3.resolve_right (h03 he)
    have z4 := b4.resolve_right (h04 he)
    omega
  have zl : A i 1 ≠ 1 ∨ A i 2 ≠ 1 := by
    by_cases he : A i 1 = 1
    · exact Or.inr (h12 he)
    · exact Or.inl he
  have zr : A i 3 ≠ 1 ∨ A i 4 ≠ 1 := by
    by_cases he : A i 3 = 1
    · exact Or.inr (h34 he)
    · exact Or.inl he
  have hl : A i 1 + A i 2 = 1 := by omega
  have hr : A i 3 + A i 4 = 1 := by omega
  rcases b1 with h | h <;> rcases b3 with g | g
  · refine ⟨3, ?_⟩
    funext j
    fin_cases j <;> simp [crossRows] <;> omega
  · refine ⟨2, ?_⟩
    funext j
    fin_cases j <;> simp [crossRows] <;> omega
  · refine ⟨1, ?_⟩
    funext j
    fin_cases j <;> simp [crossRows] <;> omega
  · refine ⟨0, ?_⟩
    funext j
    fin_cases j <;> simp [crossRows] <;> omega

/-- Send the omitted support to 24 by swapping columns inside each pair. -/
private def crossPerm : Fin 4 → Equiv.Perm (Fin 5) :=
  ![(Equiv.swap 1 2).trans (Equiv.swap 3 4), Equiv.swap 1 2, Equiv.swap 3 4, Equiv.refl _]

private def crossTarget (i j : Fin 5) : ℤ := crossFive i j

private theorem cross_permutations :
    ∀ a, (∀ j, (![1,1,1,0,0] : Fin 5 → ℤ) (crossPerm a j) = crossTarget 0 j) ∧
      (∀ j, (![1,0,0,1,1] : Fin 5 → ℤ) (crossPerm a j) = crossTarget 1 j) ∧
      ∀ b, b ≠ a → ∃ u, ∀ j, crossRows b (crossPerm a j) = crossTarget u j := by
  decide

theorem five_cross (A : Matrix (Fin 5) (Fin 5) ℤ) (hb : Binary A)
    (hne : A.det ≠ 0) (hs : SquareFreeAtTwo A)
    (h0 : A 0 = ![1,1,1,0,0]) (h1 : A 1 = ![1,0,0,1,1])
    (hd : ∀ i, i ≠ 0 → i ≠ 1 → rowDegree A i = 2) :
    ∃ e f : Equiv.Perm (Fin 5), A.submatrix e f = crossFive := by
  have rows (i : Fin 5) : ∃ b, i ≠ 0 → i ≠ 1 → A i = crossRows b := by
    by_cases hi0 : i = 0
    · exact ⟨0, fun hi => False.elim (hi hi0)⟩
    by_cases hi1 : i = 1
    · exact ⟨0, fun _ hi => False.elim (hi hi1)⟩
    obtain ⟨b, h⟩ := cross_low A hb hs h0 h1 i hi0 hi1 (hd i hi0 hi1)
    exact ⟨b, fun _ _ => h⟩
  choose p hp using rows
  let lows := (univ.erase (0 : Fin 5)).erase 1
  have hc : (lows.image p).card < (univ : Finset (Fin 4)).card :=
    lt_of_le_of_lt card_image_le (by decide)
  obtain ⟨a, _, ha⟩ := exists_mem_notMem_of_card_lt_card hc
  obtain ⟨h₀, h₁, h₂⟩ := cross_permutations a
  apply five_rows A crossFive hne (crossPerm a)
  intro i
  by_cases hi0 : i = 0
  · subst i
    rw [h0]
    exact ⟨0, funext h₀⟩
  by_cases hi1 : i = 1
  · subst i
    rw [h1]
    exact ⟨1, funext h₁⟩
  have hi : i ∈ lows := mem_erase.mpr ⟨hi1, mem_erase.mpr ⟨hi0, mem_univ _⟩⟩
  have hn : p i ≠ a := fun h => ha (mem_image.mpr ⟨i, hi, h⟩)
  obtain ⟨u, hu⟩ := h₂ (p i) hn
  rw [hp i hi0 hi1]
  exact ⟨u, funext hu⟩

end SparseDet
