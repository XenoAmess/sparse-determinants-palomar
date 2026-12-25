module

public import SparseDet.RigidBase
import Mathlib.Tactic.IntervalCases

@[expose] public section
open Finset Matrix SparseComponent SparseComponent.TotalOnes
namespace SparseDet

/-- The three losses used to exclude inefficient local configurations.
All three gaps double once every remaining budget is at least eight. -/
private theorem strict_losses (k : ℕ) (hk : Efficient k) :
    best (k-1) < best k ∧
    remainderBound k 3 + remainderBound k 4 < best k ∧
    remainderBound k 2 + remainderBound k 6 < best k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases h : k ≤ 16
    · unfold Efficient at hk
      interval_cases k <;> first | decide | omega
    obtain ⟨h₁, h₂, h₃⟩ := ih (k-3) (by omega) (by unfold Efficient; omega)
    have dbl (t : ℕ) (ht : 11 ≤ t) : best t = 2 * best (t-3) := by
      simpa only [Nat.sub_add_cancel (show 3 ≤ t by omega)] using
        best_period (t-3) (by omega)
    have step (t : ℕ) (ht : t ≤ 6) :
        remainderBound k t = 2 * remainderBound (k-3) t := by
      rw [remainderBound, ite_eq_left (by omega), remainderBound, ite_eq_left (by omega),
        dbl (k-t) (by omega), show k-t-3 = k-3-t by omega]
    rw [dbl k (by omega), dbl (k-1) (by omega), show k-1-3 = k-3-1 by omega,
      step 3 (by decide), step 4 (by decide), step 2 (by decide), step 6 (by decide)]
    omega

theorem best_strict {k : ℕ} (hk : Efficient k) : best (k-1) < best k :=
  (strict_losses k hk).1

theorem best_strict_four {k : ℕ} (hk : Efficient k) :
    remainderBound k 3 + remainderBound k 4 < best k :=
  (strict_losses k hk).2.1

theorem best_strict_six {k : ℕ} (hk : Efficient k) :
    remainderBound k 2 + remainderBound k 6 < best k :=
  (strict_losses k hk).2.2

/-- At a strict increase of the envelope a unit row is an isolated edge. -/
theorem Tight.unit {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (t : Tight A k)
    (i j : Fin n) (hi : rowDegree A i = 1) (hij : A i j = 1) :
    columnDegree A j = 1 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have hc := incident_columnDegree_ge_one A t.bin i j hij
    by_contra h
    obtain ⟨u, _, hz⟩ := rowDegree_one_support A t.bin i hi
    have hu : j = u := by
      by_contra hju
      have := hz j hju
      omega
    subst u
    have hb := upper n _ (laplaceMinor_binary A t.bin i j) (k-1) (by
      rw [edgeCount_laplaceMinor A i j hz, t.cost]
      omega)
    rw [abs_det_laplaceMinor A i j hij hz, t.eq] at hb
    exact (best_strict t.eff).not_ge hb

end SparseDet
