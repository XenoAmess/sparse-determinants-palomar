module

public import SparseDet.Arithmetic
public import SparseComponent.TotalOnes.MinimumDegree

/-!
A loss of one unit for every row and five units for every one beyond
three per row suffices to convert the real estimate to the discrete bound.
Two exceptional cubic orders are left to the small-order argument.
-/

@[expose] public section

open Finset Matrix Real SparseComponent SparseComponent.TotalOnes

namespace SparseDet

noncomputable def deficit : ℝ := (5 * log 2 - 3 * log 3) / 21

theorem deficit_pos : 0 < deficit := by
  unfold deficit
  linarith only [log_two_bounds.1, log_three_bounds.2]

theorem dense_slope : edgeSlope ≤ log 2 / 3 - 5 * deficit := by
  unfold edgeSlope deficit
  linarith only [curvature_bounds.2, log_two_bounds.1, log_three_bounds.1, log_two_bounds.2]

theorem dense_log (n s : ℕ) :
    (n : ℝ) * fanoRate + edgeSlope * s ≤
      ((2*n + s : ℕ) : ℝ) * log 2 / 3 - ((n + 5*s : ℕ) : ℝ) * deficit := by
  have hr : fanoRate = 2 * log 2 / 3 - deficit := by
    rw [fanoRate, log_twentyfour, deficit]
    ring
  rw [hr]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right dense_slope (Nat.cast_nonneg (α := ℝ) s)]

theorem dense_regular_round (k t : ℕ)
    (h0 : k % 3 = 0 ∨ (k % 3 = 2 ∧ 5 ≤ k ∧ 7 ≤ t) ∨
                  (k % 3 = 1 ∧ 10 ≤ k ∧ 14 ≤ t)) :
    (k : ℝ) * log 2 / 3 - (t : ℝ) * deficit ≤ log (best k : ℝ) := by
  rcases h0 with h | ⟨h, hk, ht⟩ | ⟨h, hk, ht⟩
  · have hk : (k : ℝ) = 3 * ((k/3 : ℕ) : ℝ) := by exact_mod_cast (show k = 3 * (k/3) by omega)
    simp only [best, h, Nat.zero_ne_add_one, false_and, ite_false, Int.cast_pow, Int.cast_ofNat,
      log_pow]
    rw [hk]
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) t) deficit_pos.le]
  · have hk' : (k : ℝ) = 3 * (((k-5)/3 : ℕ) : ℝ) + 5 := by
      exact_mod_cast (show k = 3 * ((k-5)/3) + 5 by omega)
    rw [best, ite_eq_left ⟨h, hk⟩, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_ofNat,
      log_mul (by norm_num) (by positivity), log_pow, hk']
    have ht' : (7 : ℝ) ≤ t := by exact_mod_cast ht
    have ha := mul_le_mul_of_nonneg_right ht' deficit_pos.le
    unfold deficit at ha ⊢
    linarith only [ha]
  · have hk' : (k : ℝ) = 3 * (((k-10)/3 : ℕ) : ℝ) + 10 := by
      exact_mod_cast (show k = 3 * ((k-10)/3) + 10 by omega)
    rw [best, ite_eq_right (by omega), ite_eq_left ⟨h, hk⟩, Int.cast_mul, Int.cast_pow,
      Int.cast_ofNat, Int.cast_ofNat, log_mul (by norm_num) (by positivity), log_pow, hk']
    have ht' : (14 : ℝ) ≤ t := by exact_mod_cast ht
    have ha := mul_le_mul_of_nonneg_right ht' deficit_pos.le
    have h9 : log 9 = 2 * log 3 := by
      convert log_pow (3 : ℝ) 2 using 1; norm_num
    unfold deficit at ha ⊢
    linarith only [ha, h9]

/-- A one-unit interval, used only at the small budgets where taking
the logarithm of the integer target directly loses too much. -/
theorem log_successor_gap {x : ℝ} (hx : 0 < x) :
    log x + 1 / (x + 1) ≤ log (x + 1) := by
  have hp : 0 < x + 1 := by linarith
  have h := log_le_sub_one_of_pos (div_pos hx hp)
  rw [log_div hx.ne' hp.ne'] at h
  have he : x / (x + 1) + 1 / (x + 1) = 1 := by
    rw [← add_div, div_self hp.ne']
  linarith

theorem dense_exception_round (k t : ℕ)
    (h : (k = 7 ∧ t = 8) ∨ (k = 8 ∧ t = 4) ∨ (k = 10 ∧ t = 5) ∨ (k = 13 ∧ t = 11)) :
    (k : ℝ) * log 2 / 3 - (t : ℝ) * deficit < log ((best k : ℝ) + 1) := by
  have h4 : log 4 = 2 * log 2 := by
    convert log_pow (2 : ℝ) 2 using 1; norm_num
  have h6 : log 6 = log 2 + log 3 := by
    convert log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (3:ℝ) ≠ 0) using 1; norm_num
  have h9 : log 9 = 2 * log 3 := by
    convert log_pow (3 : ℝ) 2 using 1; norm_num
  have h18 : log 18 = log 2 + log 9 := by
    convert log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (9:ℝ) ≠ 0) using 1; norm_num
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    refine lt_of_lt_of_le ?_ (log_successor_gap (by norm_num [best])) <;>
    norm_num [best, deficit] <;>
    linarith only [h4, h6, h9, h18, log_two_bounds.1, log_two_bounds.2,
      log_three_bounds.1, log_three_bounds.2]

/-- Every nonexceptional bound is strict after raising the target by one. -/
theorem dense_log_round (n s : ℕ) (hn : (n = 0 ∧ s = 0) ∨ 3 ≤ n)
    (exc : (n = 8 ∨ n = 11) → s ≠ 0) :
    (n : ℝ) * fanoRate + edgeSlope * s < log ((best (2*n+s) : ℝ) + 1) := by
  apply lt_of_le_of_lt (dense_log n s)
  by_cases small : (2*n+s = 7 ∧ n+5*s = 8) ∨ (2*n+s = 8 ∧ n+5*s = 4) ∨
      (2*n+s = 10 ∧ n+5*s = 5) ∨ (2*n+s = 13 ∧ n+5*s = 11)
  · exact dense_exception_round _ _ small
  have hp : (0 : ℝ) < best (2*n+s) := by exact_mod_cast best_pos (2*n+s)
  apply lt_of_le_of_lt _ (log_lt_log hp (by linarith : (best (2*n+s) : ℝ) < best (2*n+s) + 1))
  apply dense_regular_round
  by_cases ht : 14 ≤ n+5*s
  · have hk : 8 ≤ 2*n+s := by omega
    omega
  have hs : s ≤ 2 := by omega
  rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl | rfl | rfl <;> omega

/-- The degree-three and higher case. The two exceptional orders are
excluded only for matrices with exactly three ones per line. -/
theorem dense_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : Binary A)
    (hdet : A.det ≠ 0) (hd : ∀ i, 3 ≤ rowDegree A i) (hc : ∀ j, 3 ≤ columnDegree A j)
    (exc : (n = 8 ∨ n = 11) → edgeCount A ≠ 3 * (n:ℤ))
    (k : ℕ) (he : edgeCount A ≤ (n:ℤ) + k) : |A.det| ≤ best k := by
  have hge : 3 * (n : ℤ) ≤ edgeCount A := by
    have h := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ => hd i)
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm, edgeCount] using h
  let s := (edgeCount A - 3 * (n : ℤ)).toNat
  have hs : edgeCount A = 3 * (n : ℤ) + s := by dsimp [s]; omega
  have hn : (n = 0 ∧ s = 0) ∨ 3 ≤ n := by
    by_cases hz : n = 0
    · have h0 : edgeCount A = 0 := by
        subst n
        simp [edgeCount]
      omega
    · let i : Fin n := ⟨0, by omega⟩
      have hle : rowDegree A i ≤ n := by
        have h := sum_le_sum (s := (univ : Finset (Fin n))) (fun j _ => binary_le_one A hA i j)
        simpa [rowDegree] using h
      have := hd i
      omega
  have h := minimum_degree_log_bound A hA hdet
    (fun i => le_trans (by norm_num) (hd i)) (fun j => le_trans (by norm_num) (hc j))
  have hreal : (edgeCount A : ℝ) - 3 * n = s := by
    exact_mod_cast (show edgeCount A - 3 * (n : ℤ) = s by omega)
  rw [Fintype.card_fin, hreal] at h
  have hl := lt_of_le_of_lt h (dense_log_round n s hn (by omega))
  have hp : (0 : ℝ) < best (2*n+s) := by exact_mod_cast best_pos (2*n+s)
  have hd' : (0 : ℝ) < |(A.det : ℝ)| := abs_pos.mpr (by exact_mod_cast hdet)
  have hh : |A.det| < best (2*n+s) + 1 := by
    exact_mod_cast (log_lt_log_iff hd' (by linarith)).mp hl
  exact le_trans (Int.le_of_lt_add_one hh) (best_mono (by omega))

end SparseDet
