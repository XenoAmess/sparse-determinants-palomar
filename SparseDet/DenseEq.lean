module

public import SparseDet.RigidBase
public import SparseDet.DenseSpecial
public import SparseComponent.TotalOnes.TotalOnes

/-!
At an optimum, every nonexceptional dense matrix must be an equality
case of the all-count estimate. Decreasing the loss by one unit then
rules out all orders other than seven and fourteen.
-/

@[expose] public section

open Finset Matrix Real SparseComponent SparseComponent.TotalOnes

namespace SparseDet

/-- The loss meets the target without rounding, outside the six small cases. -/
theorem dense_required_loss {n k s : ℕ} (hn : 3 ≤ n) (hk : k = 2*n+s)
    (tiny : ¬ ((n = 3 ∧ k = 7) ∨ (n = 4 ∧ k = 8) ∨ (n = 5 ∧ k = 10) ∨ (n = 6 ∧ k = 13)))
    (cubic : ¬ ((n = 8 ∨ n = 11) ∧ k = 2*n)) :
    k % 3 = 0 ∨ (k % 3 = 2 ∧ 5 ≤ k ∧ 7 ≤ n+5*s) ∨
                 (k % 3 = 1 ∧ 10 ≤ k ∧ 14 ≤ n+5*s) := by
  by_cases h : 14 ≤ n+5*s
  · have hk' : 8 ≤ k := by omega
    omega
  have hs : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  rcases hs with rfl | rfl | rfl <;> by_cases hn3 : n = 3 <;> omega

/-- If a positive integer loss meets the target exactly, that loss is
one of the two positive thresholds in the residue formula. -/
theorem dense_loss_exact {k l : ℕ} (hp : 0 < l)
    (h : k % 3 = 0 ∨ (k % 3 = 2 ∧ 5 ≤ k ∧ 7 ≤ l) ∨
                      (k % 3 = 1 ∧ 10 ≤ k ∧ 14 ≤ l))
    (he : log (best k : ℝ) ≤ (k : ℝ) * log 2 / 3 - (l : ℝ) * deficit) :
    l = 7 ∨ l = 14 := by
  by_contra hne
  have hlt : ((l-1 : ℕ) : ℝ) < (l : ℝ) := by
    exact_mod_cast (show l-1 < l by omega)
  have hmul := mul_lt_mul_of_pos_right hlt deficit_pos
  have hle := dense_regular_round k (l-1) (by omega)
  linarith only [hle, he, hmul]

/-- At exact budget the matrix has positive order, and its excess is
twice its order plus the number of ones beyond three per row. -/
theorem tight_dense_cost {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (t : Tight A k) (hd : ∀ i, 3 ≤ rowDegree A i) : 3 ≤ n ∧ 2*n ≤ k := by
  have hc := t.cost
  have hn : n ≠ 0 := by
    intro hz
    subst n
    have he := t.eff
    unfold Efficient at he
    simp [edgeCount] at hc
    omega
  let i : Fin n := ⟨0, by omega⟩
  have hle : rowDegree A i ≤ n := by
    have h := sum_le_sum (s := (univ : Finset (Fin n))) (fun j _ => binary_le_one A t.bin i j)
    simpa [rowDegree] using h
  have hge : 3 * (n : ℤ) ≤ edgeCount A := by
    have h := sum_le_sum (s := (univ : Finset (Fin n))) (fun j _ => hd j)
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm, edgeCount] using h
  have hi := hd i
  omega

/-- Outside the six special cases a tight matrix is also tight for the
all-count bound. In particular its row degrees are exactly three. -/
theorem dense_eq_main {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (t : Tight A k) (hd : ∀ i, 3 ≤ rowDegree A i)
    (tiny : ¬ ((n = 3 ∧ k = 7) ∨ (n = 4 ∧ k = 8) ∨ (n = 5 ∧ k = 10) ∨ (n = 6 ∧ k = 13)))
    (cubic : ¬ ((n = 8 ∨ n = 11) ∧ k = 2*n)) :
    (n = 7 ∨ n = 14) ∧ FanoBlockDecomposition A := by
  obtain ⟨hn, hk⟩ := tight_dense_cost t hd
  let s := k - 2*n
  have hs : k = 2*n+s := by unfold s; omega
  have hloss := dense_required_loss hn hs tiny cubic
  have ht := dense_log n s
  rw [← hs] at ht
  have he : (edgeCount A : ℝ) - 3*n = s := by
    have hc := t.cost
    exact_mod_cast (show edgeCount A - 3 * (n : ℤ) = s by omega)
  have hdet : |(A.det : ℝ)| = (best k : ℝ) := by exact_mod_cast t.eq
  have hp : (0 : ℝ) < best k := by exact_mod_cast best_pos k
  have hl := determinant_total_ones n A t.bin
  rw [he, hdet, ← log_le_iff_le_exp hp] at hl
  have heq : |(A.det : ℝ)| = exp ((n : ℝ)*fanoRate + edgeSlope*((edgeCount A : ℝ)-3*n)) := by
    have hlog := le_antisymm hl (ht.trans (dense_regular_round _ _ hloss))
    rw [he, hdet, ← hlog, exp_log hp]
  have hf := (determinant_total_ones_equality_iff n A t.bin).mp heq
  have hcount := fanoBlockDecomposition_edgeCount A t.bin hf
  rw [Fintype.card_fin] at hcount
  have hcritical := dense_loss_exact (by omega) hloss (hl.trans ht)
  have hc := t.cost
  exact ⟨by omega, hf⟩

/-- All dense optimizers are made up of one or two Fano blocks. -/
theorem dense_eq {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (t : Tight A k) (hd : ∀ i, 3 ≤ rowDegree A i) (hc : ∀ j, 3 ≤ columnDegree A j) :
    (n = 7 ∨ n = 14) ∧ FanoBlockDecomposition A :=
  dense_eq_main t hd (no_tiny_eq t hd hc) (no_cubic_eq t hd hc)

/-- In a connected support, the row and column sets of any one of
the isolated Fano blocks exhaust their respective sides. -/
theorem dense_joined {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (t : Tight A k) (h : Joined A) (hd : ∀ i, 3 ≤ rowDegree A i)
    (hc : ∀ j, 3 ≤ columnDegree A j) : n = 7 ∧ k = 14 ∧ PlaneRows A 3 univ := by
  obtain ⟨hn, hf⟩ := dense_eq t hd hc
  let a : Fin n := ⟨0, by omega⟩
  let C := component A a
  obtain ⟨hcard, _, _, hrc, hcr⟩ := hf.blocks C ((mem_components A C).mpr ⟨a, rfl⟩)
  have hcolor : ∀ i j, i ∈ C ↔ j ∈ supportColumns A C := by
    apply h (fun i => i ∈ C) (fun j => j ∈ supportColumns A C)
    intro i j hij
    constructor
    · intro hi
      by_contra hj
      exact one_ne_zero (hij.symm.trans (hrc i hi j hj))
    · intro hj
      by_contra hi
      exact one_ne_zero (hij.symm.trans (hcr i hi j hj))
  have hfull : C = univ :=
    eq_univ_of_forall fun i => (hcolor i a).mpr ((hcolor a a).mp (self_mem_component A a))
  rw [hfull, card_univ, Fintype.card_fin] at hcard
  have hcount := fanoBlockDecomposition_edgeCount A t.bin hf
  rw [t.cost, Fintype.card_fin] at hcount
  refine ⟨hcard, by omega, ?_⟩
  rw [← hfull]
  exact (fanoBlockDecomposition_iff_all_plane A t.bin).mp hf a

end SparseDet
