module

public import SparseDet.Dense

/-! The all-count estimate has at least one spare unit of logarithmic
loss at excess at least 24, except for the cubic case of order 14. -/

@[expose] public section
open Finset Matrix Real SparseComponent SparseComponent.TotalOnes

namespace SparseDet

/-- Multiply the constant row-sum equation by the adjugate. -/
theorem cubic_divides {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hn : 0 < n) (hr : ∀ i, rowDegree A i = 3) : (3 : ℤ) ∣ |A.det| := by
  let u : Fin n → ℤ := fun _ => 1
  have he : A *ᵥ u = (3 : ℤ) • u := by
    funext i
    simpa [mulVec, dotProduct, u, rowDegree] using hr i
  have hh := congrArg (fun v => A.adjugate *ᵥ v) he
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_smul] at hh
  let i : Fin n := ⟨0, hn⟩
  rw [dvd_abs]
  refine ⟨(A.adjugate *ᵥ u) i, ?_⟩
  simpa [u] using congrFun hh i

theorem gap_dense {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hb : Binary A)
    (hne : A.det ≠ 0) (hr : ∀ i, 3 ≤ rowDegree A i) (hc : ∀ j, 3 ≤ columnDegree A j)
    (he : edgeCount A = (n : ℤ) + k) (hk : 24 ≤ k) (hlt : |A.det| < best k) :
    192 * |A.det| ≤ 191 * best k := by
  have hge : 3 * (n : ℤ) ≤ edgeCount A := by
    have h := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ => hr i)
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm, edgeCount] using h
  let s := k - 2*n
  have hs : 2*n + s = k := by unfold s; omega
  by_cases h14 : n = 14 ∧ s = 0
  · have h3 : ∑ _i : Fin n, (3:ℤ) = ∑ i, rowDegree A i := by
      change _ = edgeCount A
      rw [he]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      omega
    have hdiv := cubic_divides A (by omega) (fun i =>
      ((sum_eq_sum_iff_of_le (fun j _ => hr j)).mp h3 i (mem_univ i)).symm)
    rw [show k = 28 by omega] at hlt ⊢
    change |A.det| < 576 at hlt
    change 192 * |A.det| ≤ 191 * 576
    omega
  let t := n + 5*s - 1
  have ht : (t : ℝ) + 1 ≤ ((n + 5*s : ℕ) : ℝ) := by
    exact_mod_cast (show t + 1 ≤ n + 5*s by unfold t; omega)
  have hx : (edgeCount A : ℝ) - 3*n = s := by
    exact_mod_cast (show edgeCount A - 3 * (n : ℤ) = s by omega)
  have hl := minimum_degree_log_bound A hb hne
    (fun i => le_trans (by norm_num) (hr i)) (fun j => le_trans (by norm_num) (hc j))
  rw [Fintype.card_fin, hx] at hl
  have hd := dense_log n s
  rw [hs] at hd
  have hbnd := dense_regular_round k t (by
    unfold t
    by_cases h : 15 ≤ n+5*s
    · omega
    have hs0 : s = 0 := by omega
    rcases (show n = 12 ∨ n = 13 by omega) with h|h <;> omega)
  have hdif : log (192 : ℝ) - log 191 ≤ deficit := by
    have h := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 192 / 191)
    rw [log_div (by norm_num) (by norm_num)] at h
    unfold deficit
    linarith only [h, log_two_bounds.1, log_three_bounds.2]
  have hp : (0 : ℝ) < best k := by exact_mod_cast best_pos k
  have hdet : (0 : ℝ) < |(A.det : ℝ)| := abs_pos.mpr (by exact_mod_cast hne)
  have hw : 192 * |(A.det : ℝ)| ≤ 191 * (best k : ℝ) := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by norm_num) hdet.ne', log_mul (by norm_num) hp.ne']
    linarith only [hl, hd, hbnd, hdif, mul_le_mul_of_nonneg_right ht deficit_pos.le]
  exact_mod_cast hw

end SparseDet
