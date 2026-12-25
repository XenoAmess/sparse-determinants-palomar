module
public import SparseDet.Threshold

/-! Machine checks for the two numeric tables and the order-five witness. -/

@[expose] public section
open Matrix SparseComponent SparseComponent.TotalOnes
namespace SparseDet

theorem rise_iff {k : ℕ} (hk : 0 < k) : best (k-1) < best k ↔ Efficient k := by
  refine ⟨fun h => ?_, best_strict⟩
  by_contra hn
  unfold Efficient at hn
  rcases (show k=1 ∨ k=2 ∨ k=4 ∨ k=7 by omega) with rfl|rfl|rfl|rfl <;>
    exact absurd h (by decide)

theorem seven_gate : (5 : ℕ)^3 ≤ 2^7 ∧ 2^7 < (6 : ℕ)^3 ∧ best 7 = 4 := by decide

theorem seven_signed : edgeCount starFive = 12 ∧ starFive.det = -4 := by
  constructor
  · exact starFive_data.2.1
  · rw [det_succ_row _ 0]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    simp only [det_succ_row (n := 3) _ 0, det_fin_three, Fin.sum_univ_succ,
      Finset.univ_eq_empty, Finset.sum_empty]
    decide

set_option maxHeartbeats 800000 in
theorem differences_table :
    let ks := List.range 17
    ks = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] ∧
    ks.map best = [1, 1, 1, 2, 2, 3, 4, 4, 6, 8, 9, 12, 16, 18, 24, 32, 36] ∧
    ks.map (fun k => best k - remainderBound k 3 - remainderBound k 3) =
      [1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] ∧
    ks.map (fun k => best k - remainderBound k 2 - remainderBound k 5) =
      [1, 1, 0, 1, 1, 0, 1, 0, 0, 2, 0, 0, 3, 0, 0, 5, 0] ∧
    ks.map (fun k => best k - remainderBound k 3 - remainderBound k 4) =
      [1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 2, 2, 1, 3, 4, 2] ∧
    ks.map (fun k => best k - remainderBound k 2 - remainderBound k 6) =
      [1, 1, 0, 1, 1, 1, 1, 0, 1, 2, 1, 1, 3, 2, 2, 6, 3] := by decide

theorem orders_table :
    let ks := (List.range 16).map (fun i => i+3)
    ks = [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] ∧
    ks.map best = [2, 2, 3, 4, 4, 6, 8, 9, 12, 16, 18, 24, 32, 36, 48, 64] ∧
    ks.map threshold = [3, 3, 4, 6, 5, 7, 9, 8, 10, 12, 11, 7, 15, 14, 10, 18] := by decide

end SparseDet
