module

public import SparseDet.Base
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! The bordered Hadamard bound and its consequences through order four. -/

@[expose] public section

open scoped ComplexOrder
open Finset Matrix Real SparseComponent
namespace SparseDet

/-- The squared determinant of a sign matrix is bounded by applying the
arithmetic-geometric mean inequality to the Gram eigenvalues. -/
theorem sign_bound {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (B : Matrix ι ι ℝ) (h : ∀ i j, B i j ^ 2 = 1) :
    B.det ^ 2 ≤ (Fintype.card ι : ℝ) ^ Fintype.card ι := by
  let m : ℝ := Fintype.card ι
  have hm : 0 < m := by unfold m; exact_mod_cast (Fintype.card_pos (α := ι))
  let G := B * B.transpose
  have hG : G.PosSemidef := by
    unfold G
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  let x := hG.isHermitian.eigenvalues
  have hprod : ∏ i, x i = B.det ^ 2 := by
    have he : ∏ i, x i = G.det := by
      simpa only [x, RCLike.ofReal_real_eq_id, id_eq] using
        hG.isHermitian.det_eq_prod_eigenvalues.symm
    rw [he]
    unfold G
    rw [det_mul, det_transpose, pow_two]
  have hsum : ∑ i, x i = m * m := by
    have he : ∑ i, x i = G.trace := by
      simpa only [x, RCLike.ofReal_real_eq_id, id_eq] using
        hG.isHermitian.trace_eq_sum_eigenvalues.symm
    rw [he]
    simp [G, trace, Matrix.diag, Matrix.mul_apply, ← pow_two, h, m]
  by_cases hz : B.det = 0
  · rw [hz, zero_pow (by decide : 2 ≠ 0)]
    exact pow_nonneg hm.le _
  have hp : 0 < B.det ^ 2 := sq_pos_of_ne_zero hz
  have hx (i : ι) : 0 < x i := by
    have hu : ∏ j, x j ≠ 0 := hprod ▸ hp.ne'
    exact lt_of_le_of_ne (hG.eigenvalues_nonneg i)
      ((prod_ne_zero_iff.mp hu) i (mem_univ i)).symm
  have hi (i : ι) : log (x i) - log m ≤ x i / m - 1 := by
    rw [← log_div (hx i).ne' hm.ne']
    exact log_le_sub_one_of_pos (div_pos (hx i) hm)
  have hb := sum_le_sum (s := univ) fun i _ => hi i
  rw [sum_sub_distrib, sum_sub_distrib, ← log_prod (fun i _ => (hx i).ne'),
    hprod, ← sum_div, hsum, mul_div_cancel_right₀ m hm.ne',
    sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul, mul_one] at hb
  apply (log_le_log_iff hp (pow_pos hm _)).mp
  rw [log_pow m]
  unfold m at hb ⊢
  linarith

/-- Adjoin a border of ones to 1−2A. The Schur complement is −2A. -/
theorem bordered_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : Binary A) :
    (2^n * A.det)^2 ≤ ((n : ℤ)+1)^(n+1) := by
  let U : Matrix Unit (Fin n) ℝ := fun _ _ => 1
  let V : Matrix (Fin n) Unit ℝ := fun _ _ => 1
  let C := A.map (fun z => (z : ℝ))
  let B := fromBlocks 1 U V (V * U - (2:ℝ) • C)
  have hs : ∀ i j, B i j ^ 2 = 1 := by
    rintro (i|i) (j|j)
    · simp [B]
    · change (1 : ℝ)^2 = 1; norm_num
    · change (1 : ℝ)^2 = 1; norm_num
    · change ((V * U - (2:ℝ) • C) i j)^2 = 1
      have hvu : (V * U) i j = 1 := by
        change ∑ _x : Unit, (1:ℝ) * 1 = 1
        simp
      rcases hA i j with he|he <;> norm_num [hvu, C, he]
  have hb := sign_bound B hs
  have hd : B.det = (-2 : ℝ)^n * (A.det : ℝ) := by
    have he : V * U - (2:ℝ) • C - V * U = (-2:ℝ) • C := by
      rw [neg_smul, sub_right_comm, sub_self, zero_sub]
    unfold B
    rw [det_fromBlocks_one₁₁, he, det_smul, Fintype.card_fin, Int.cast_det]
  rw [hd, mul_pow, ← pow_mul, Nat.mul_comm n 2, pow_mul, neg_sq, ← pow_mul,
    Nat.mul_comm 2 n, pow_mul, ← mul_pow, Fintype.card_sum, Fintype.card_unit,
    Fintype.card_fin, Nat.add_comm 1 n] at hb
  exact_mod_cast hb

theorem small_order {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : Binary A) :
    (n ≤ 2 → |A.det| ≤ 1) ∧ (n ≤ 4 → |A.det| ≤ 3) := by
  have hb := bordered_bound A hA
  rw [mul_pow, ← sq_abs A.det] at hb
  have aux (b : ℤ) (hp : 0 ≤ b) (hc : ((n : ℤ)+1)^(n+1) < ((2:ℤ)^n)^2 * (b+1)^2) :
      |A.det| ≤ b := by
    by_contra! ht
    have hsq := pow_le_pow_left₀ (show 0 ≤ b+1 by omega) (show b+1 ≤ |A.det| by omega) 2
    exact hc.not_ge <| (mul_le_mul_of_nonneg_left hsq (sq_nonneg _)).trans hb
  constructor
  · intro hn
    apply aux _ (by decide)
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl <;> decide
  · intro hn
    apply aux _ (by decide)
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 by omega) with
      rfl | rfl | rfl | rfl | rfl <;> decide

end SparseDet
