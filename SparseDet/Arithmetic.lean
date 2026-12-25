module

public import SparseDet.Base
import Mathlib.Tactic.IntervalCases

@[expose] public section

open Finset Matrix SparseComponent SparseComponent.TotalOnes
namespace SparseDet

theorem edge_ge_of_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : Binary A)
    (hdet : A.det ≠ 0) : (n : ℤ) ≤ edgeCount A := by
  have h : ∀ i, (1 : ℤ) ≤ rowDegree A i := fun i =>
    rowDegree_pos_of_det_ne_zero A hA hdet i
  simpa [edgeCount] using sum_le_sum (s := univ) (fun i _ => h i)

theorem best_pos (k : ℕ) : 0 < best k := by
  unfold best
  split_ifs <;> positivity

/-- Starting at excess eight, adding three doubles the envelope in every class. -/
theorem best_period (k : ℕ) (hk : 8 ≤ k) : best (k+3) = 2 * best k := by
  unfold best
  simp only [show ((k + 3) % 3 = 2 ∧ 5 ≤ k + 3) = (k % 3 = 2 ∧ 5 ≤ k) by
    apply propext; omega]
  simp only [show ((k + 3) % 3 = 1 ∧ 10 ≤ k + 3) = (k % 3 = 1 ∧ 10 ≤ k) by
    apply propext; omega]
  split_ifs with h₁ h₂
  · rw [show (k+3-5)/3 = (k-5)/3 + 1 by omega, pow_succ]
    ring
  · rw [show (k+3-10)/3 = (k-10)/3 + 1 by omega, pow_succ]
    ring
  · rw [show (k+3)/3 = k/3+1 by omega, pow_succ]
    ring

theorem best_mono : Monotone best := by
  apply monotone_nat_of_le_succ
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases h : k ≤ 10
    · interval_cases k <;> decide
    have h' := ih (k-3) (by omega)
    rw [show k = k-3+3 by omega, show k-3+3+1 = k-3+1+3 by omega,
      best_period _ (by omega), best_period _ (by omega)]
    omega

theorem best_three (k : ℕ) (hk : 3 ≤ k) :
    best (k-3) + best (k-3) ≤ best k := by
  by_cases h : k ≤ 10
  · interval_cases k <;> decide
  have hp := best_period (k-3) (by omega)
  rw [show k-3+3 = k by omega] at hp
  omega

theorem best_pair (k : ℕ) (hk : 5 ≤ k) :
    best (k-2) + best (k-5) ≤ best k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases h : k ≤ 15
    · interval_cases k <;> decide
    have h' := ih (k-3) (by omega) (by omega)
    have double (t : ℕ) (ht : 11 ≤ t) : best t = 2 * best (t-3) := by
      simpa only [Nat.sub_add_cancel (show 3 ≤ t by omega)] using
        best_period (t-3) (by omega)
    rw [double (k-2) (by omega), double (k-5) (by omega), double k (by omega),
      show k-2-3 = k-3-2 by omega, show k-5-3 = k-3-5 by omega]
    omega

end SparseDet
