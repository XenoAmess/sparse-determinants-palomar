module

public import SparseDet.Base
public import SparseComponent.TotalOnes.MinimumDegree

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open Finset Matrix SparseComponent SparseComponent.TotalOnes Real
namespace SparseDet

variable {n : ℕ}

/-- For the Gram matrix of a linear cubic configuration, subtracting the
all-ones matrix and twice the identity gives a nonpositive matrix with
absolute row sums n−7. -/
theorem cubic_cap (A : Matrix (Fin n) (Fin n) ℤ) (hA : Binary A)
    (hd : ∀ i, rowDegree A i = 3) (hc : ∀ j, columnDegree A j = 3)
    (hn : n ≤ 11) (lin : ∀ i j, i ≠ j → gram A i j ≤ 1)
    (i : Fin n) (hi : eigenvalues A i ≠ 9) : eigenvalues A i ≤ 6 := by
  let G := realGram A
  let x := eigenvalues A i
  let hG := (realGram_posSemidef A).isHermitian
  let w := (hG.eigenvectorBasis i).ofLp
  have hw : w ≠ 0 := by
    intro he
    have hz : hG.eigenvectorBasis i = 0 := (WithLp.ofLp_eq_zero 2).mp he
    exact hG.eigenvectorBasis.orthonormal.linearIndependent.ne_zero i hz
  have he (k : Fin n) : ∑ j, G k j * w j = x * w k :=
    congrFun (hG.mulVec_eigenvectorBasis i) k
  have hrow (k : Fin n) : ∑ j, G k j = 9 := by
    change (∑ j, (gram A k j : ℝ)) = 9
    have hr : rowSum (gram A) k = 9 := by
      rw [gram_rowSum]
      simp_rw [hc, ← sum_mul]
      change rowDegree A k * 3 = 9
      rw [hd]
      norm_num
    unfold rowSum at hr
    exact_mod_cast hr
  have hcol (k : Fin n) : ∑ j, G j k = 9 := by
    have hs (j : Fin n) : G j k = G k j := by simp only [G, realGram, of_apply, gram_symm A j k]
    simpa only [hs] using (show ∑ j, G k j = 9 from hrow k)
  have hsum : ∑ j, w j = 0 := by
    have eq : x * (∑ j, w j) = 9 * (∑ j, w j) := by
      rw [mul_sum]
      simp_rw [← he]
      rw [sum_comm]
      simp_rw [← sum_mul, hcol, mul_sum]
    exact (mul_eq_zero.mp (show (x - 9) * (∑ j, w j) = 0 by rw [sub_mul, eq, sub_self])).resolve_left
      (sub_ne_zero.mpr hi)
  let H (k j : Fin n) : ℝ := (if k = j then 2 else 0) + 1 - G k j
  have hpos (k j : Fin n) : 0 ≤ H k j := by
    by_cases h : k = j
    · subst j
      norm_num [H, G, realGram, gram_diagonal A hA, hd]
    · have hg : G k j ≤ 1 := by
        change (gram A k j : ℝ) ≤ 1
        exact_mod_cast lin k j h
      simp only [H, ite_eq_right h, zero_add, sub_nonneg, hg]
  have hsize (k : Fin n) : ∑ j, H k j ≤ 4 := by
    simp only [H, sum_sub_distrib, sum_add_distrib, hrow, sum_ite_eq, mem_univ,
      ite_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    linarith [show (n : ℝ) ≤ 11 by exact_mod_cast hn]
  have hmul (k : Fin n) : ∑ j, H k j * w j = (2 - x) * w k := by
    simp only [H, sub_mul, add_mul, one_mul, ite_mul, zero_mul,
      sum_sub_distrib, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, he, hsum, add_zero]
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
  have hwj : w j ≠ 0 := hj
  obtain ⟨k, _, hm⟩ := univ.exists_max_image (fun k => |w k|) ⟨j, mem_univ j⟩
  have hkw : 0 < |w k| := (abs_pos.mpr hwj).trans_le (hm j (mem_univ j))
  have hb : |2 - x| * |w k| ≤ 4 * |w k| := by
    calc
      _ = |∑ j, H k j * w j| := by rw [hmul, abs_mul]
      _ ≤ ∑ j, |H k j * w j| := abs_sum_le_sum_abs _ _
      _ = ∑ j, H k j * |w j| := by simp_rw [abs_mul, abs_of_nonneg (hpos k _)]
      _ ≤ ∑ j, H k j * |w k| := sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hm j (mem_univ j)) (hpos k j)
      _ = (∑ j, H k j) * |w k| := (sum_mul ..).symm
      _ ≤ 4 * |w k| := mul_le_mul_of_nonneg_right (hsize k) hkw.le
  have : |2 - x| ≤ 4 := (mul_le_mul_iff_left₀ hkw).mp (by linarith)
  change x ≤ 6
  linarith [(abs_le.mp this).1]

/-- One exceptional eigenvalue at 9 costs exactly the discrepancy between
the logarithm and the quadratic majorant used for the remaining spectrum. -/
theorem small_log (x : ℝ) (hx : 0 < x) (h : x ≠ 9 → x ≤ 6) :
    log x ≤ log 2 + (x - 2) / 2 - 7 / 125 * (x - 2)^2 +
      (if x = 9 then 2 * log 3 - log 2 - 189 / 250 else 0) := by
  by_cases he : x = 9
  · subst x
    have h9 : log (9 : ℝ) = 2 * log 3 := by
      convert log_pow (3 : ℝ) 2 using 1
      norm_num
    simp only [h9, ite_true]
    linarith
  rw [ite_eq_right he, add_zero]
  have hc : (7 : ℝ) / 125 ≤ logGamma 2 6 := by
    have h6 : log (6 : ℝ) = log 3 + log 2 := by
      convert log_mul (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0) using 1
      norm_num
    unfold logGamma
    linarith [log_three_bounds.2]
  have hb := explicit_log_majorant 2 6 (by norm_num) (by norm_num) x hx (h he)
  unfold logA logB at hb
  have hp := mul_le_mul_of_nonneg_right hc (sq_nonneg (x - 2))
  have hn : 0 ≤ (x - 2)^2 * (6 - x) / (3 * 6^3) :=
    div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (h he))) (by norm_num)
  norm_num at hb
  linarith

theorem cubic_moments (A : Matrix (Fin n) (Fin n) ℤ) (hA : Binary A)
    (hd : ∀ i, rowDegree A i = 3) (hc : ∀ j, columnDegree A j = 3) :
    (∑ i, (eigenvalues A i - 2)) = n ∧
    (∑ i, (eigenvalues A i - 2)^2) = 7 * (n : ℝ) + 4 * (cycleCount A : ℝ) := by
  have hsum := eigenvalues_sum A hA
  have hsq := eigenvalues_square_sum A
  rw [trace_gram_square A hA] at hsq
  simp only [hd, hc, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum hsq
  push_cast at hsum hsq
  constructor
  · rw [sum_sub_distrib]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  · have expand (x : ℝ) : (x - 2)^2 = x^2 - 4*x + 4 := by ring
    simp only [expand, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith

theorem cubic_logs (A : Matrix (Fin n) (Fin n) ℤ) (hne : A.det ≠ 0) :
    ∑ i, log (eigenvalues A i) = 2 * log |(A.det : ℝ)| := by
  have hprod : (∏ i, eigenvalues A i) = (A.det : ℝ)^2 := by
    rw [← realGram_det]
    simpa only [eigenvalues, RCLike.ofReal_real_eq_id, id_eq] using
      (realGram_posSemidef A).isHermitian.det_eq_prod_eigenvalues.symm
  rw [← log_prod (fun i _ => (eigenvalues_positive A hne i).ne'), hprod, log_pow, log_abs]
  norm_num

theorem small_log_sum (x : Fin n → ℝ) (hn : n ≤ 11)
    (hx : ∀ i, 0 < x i) (h : ∀ i, x i ≠ 9 → x i ≤ 6)
    (hs : ∑ i, (x i - 2) = n)
    (hsq : ∑ i, (x i - 2)^2 = 7 * (n : ℝ)) :
    ∑ i, log (x i) ≤ ((n : ℝ) - 1) * log 2 + 2 * log 3 + 27 * ((n : ℝ) - 7) / 250 := by
  classical
  let E := univ.filter (fun i => x i = 9)
  have cardE : E.card ≤ 1 := by
    have hcount : (E.card : ℝ) * 49 ≤ 7 * (n : ℝ) := by
      calc
        _ = ∑ _i ∈ E, (49 : ℝ) := by simp
        _ = ∑ i ∈ E, (x i - 2)^2 := by
          apply sum_congr rfl
          intro i hi
          rw [(mem_filter.mp hi).2]
          norm_num
        _ ≤ ∑ i, (x i - 2)^2 := sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
        _ = _ := hsq
    have hcount' : E.card * 49 ≤ 7 * n := by exact_mod_cast hcount
    omega
  let d := 2 * log 3 - log 2 - 189 / 250
  have hd : 0 ≤ d := by
    unfold d
    linarith [log_three_bounds.1, log_two_bounds.2]
  have he : (∑ i, if x i = 9 then d else 0) ≤ d := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    change (E.card : ℝ) * d ≤ d
    exact mul_le_of_le_one_left hd (by exact_mod_cast cardE)
  have hb := sum_le_sum (s := (univ : Finset (Fin n))) fun i _ => small_log (x i) (hx i) (h i)
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_div,
    hsq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hb
  rw [sum_sub_distrib] at hs
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  unfold d at he
  linarith

/-- The two orders that remain after using the all-count estimate. -/
theorem cubic_small_strict {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : Binary A)
    (hd : ∀ i, rowDegree A i = 3) (hc : ∀ j, columnDegree A j = 3)
    (hn : n = 8 ∨ n = 11) (lin : ∀ i j, i ≠ j → gram A i j ≤ 1) :
    |A.det| < best (2*n) := by
  by_cases hne : A.det = 0
  · rw [hne, abs_zero]
    rcases hn with rfl | rfl <;> decide
  have hz : cycleCount A = 0 := by
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    unfold cycleWeight
    split_ifs with h
    · exact (chooseTwo_zero_iff _ (gram_nonneg A hA i j)).mpr (lin i j h.ne)
    · rfl
  obtain ⟨hs, hsq⟩ := cubic_moments A hA hd hc
  rw [hz, Int.cast_zero, mul_zero, add_zero] at hsq
  have hb := small_log_sum (eigenvalues A) (by omega) (eigenvalues_positive A hne)
    (cubic_cap A hA hd hc (by omega) lin) hs hsq
  rw [cubic_logs A hne] at hb
  have hp : 0 < |(A.det : ℝ)| := abs_pos.mpr (by exact_mod_cast hne)
  have ht : 0 < (best (2*n) : ℝ) := by
    exact_mod_cast (show 0 < best (2*n) by rcases hn with rfl | rfl <;> decide)
  suffices hf : |(A.det : ℝ)| < (best (2*n) : ℝ) by exact_mod_cast hf
  apply (log_lt_log_iff hp ht).mp
  rcases hn with rfl | rfl
  · have he : (best (2*8) : ℝ) = 2^2 * 3^2 := by norm_num [best]
    rw [he, log_mul (by norm_num) (by norm_num), log_pow, log_pow]
    norm_num at hb ⊢
    linarith [log_two_bounds.2, log_three_bounds.1]
  · have he : (best (2*11) : ℝ) = 2^4 * 3^2 := by norm_num [best]
    rw [he, log_mul (by norm_num) (by norm_num), log_pow, log_pow]
    norm_num at hb ⊢
    linarith [log_two_bounds.2, log_three_bounds.1]

theorem cubic_small {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : Binary A)
    (hd : ∀ i, rowDegree A i = 3) (hc : ∀ j, columnDegree A j = 3)
    (hn : n = 8 ∨ n = 11) (lin : ∀ i j, i ≠ j → gram A i j ≤ 1) :
    |A.det| ≤ best (2*n) := by
  exact (cubic_small_strict A hA hd hc hn lin).le

end SparseDet
