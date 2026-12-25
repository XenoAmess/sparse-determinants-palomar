module

public import SparseDet.Low
import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace SparseDet

/-- The triples of envelope values at offsets zero, one and t double
together. It therefore suffices to check three consecutive budgets. -/
private theorem gap_ratios {k t : ℕ} (hk : 15 ≤ k) (ht : t = 2 ∨ t = 3 ∨ t = 5) :
    192 * best (k-1) ≤ 191 * best k ∧
    best (k-t) ∣ 18 * best k ∧ best k ≤ 4 * best (k-t) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases h : k ≤ 17
    · rcases ht with rfl | rfl | rfl <;> interval_cases k <;> decide
    obtain ⟨h₁, h₂, h₃⟩ := ih (k-3) (by omega) (by omega)
    have dbl (a : ℕ) (ha : 11 ≤ a) : best a = 2 * best (a-3) := by
      simpa only [Nat.sub_add_cancel (show 3 ≤ a by omega)] using
        best_period (a-3) (by omega)
    rw [dbl k (by omega), dbl (k-1) (by omega), dbl (k-t) (by omega),
      show k-1-3 = k-3-1 by omega, show k-t-3 = k-3-t by omega]
    refine ⟨by omega, ?_, by omega⟩
    rw [mul_left_comm (18 : ℤ)]
    exact mul_dvd_mul_left 2 h₂

theorem gap_step (k : ℕ) (hk : 24 ≤ k) :
    192 * best (k-1) ≤ 191 * best k :=
  (gap_ratios (k := k) (t := 2) (by omega) (Or.inl rfl)).1

/-- A positive integral deficit divisible after scaling by 18 is at least
one scaled unit of the corresponding cofactor envelope. -/
theorem gap_quantum {k t : ℕ} {d : ℤ} (hk : 24 ≤ k) (ht : t=2 ∨ t=3 ∨ t=5)
    (hlt : d < best k) (hdiv : best (k-t) ∣ 6*d) : 192*d ≤ 191*best k := by
  obtain ⟨_, hb, hr⟩ := gap_ratios (k := k) (by omega) ht
  have hd : best (k-t) ∣ 18*d := by
    rw [show 18*d = 3*(6*d) by ring]
    exact dvd_mul_of_dvd_right hdiv 3
  have h := Int.le_of_dvd (by omega) (dvd_sub hb hd)
  omega

end SparseDet
