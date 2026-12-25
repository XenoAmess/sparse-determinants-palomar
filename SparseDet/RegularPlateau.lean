module

public import SparseDet.Cycle
public import SparseDet.Split

/-! Two-regular supports at the two nontrivial plateaux. -/

@[expose] public section
open Finset Matrix SparseComponent SparseComponent.TotalOnes
namespace SparseDet

set_option backward.isDefEq.respectTransparency false

/-- Among the three other rows at most two can meet the first one.
A disjoint row complements it, and the two rows then sum to half the
sum of all four rows. -/
theorem regular_four (A : Matrix (Fin 4) (Fin 4) ℤ) (hA : Binary A)
    (hd : ∀ i, rowDegree A i = 2) (hc : ∀ j, columnDegree A j = 2) : A.det = 0 := by
  have hg : ∑ i, gram A 0 i = 4 := by
    change rowSum (gram A) 0 = 4
    rw [gram_rowSum]
    simp_rw [hc, ← sum_mul]
    change rowDegree A 0 * 2 = 4
    rw [hd]
    decide
  obtain ⟨q, hq⟩ : ∃ q, gram A 0 q = 0 := by
    by_contra! h
    have hmin (i : Fin 4) : 1 + (if i = 0 then (1:ℤ) else 0) ≤ gram A 0 i := by
      by_cases hi : i = 0
      · subst i
        simp [gram_diagonal A hA, hd]
      · rw [ite_eq_right hi]
        have := h i
        have := gram_nonneg A hA 0 i
        omega
    have hs := sum_le_sum (s := univ) (fun i _ => hmin i)
    norm_num [sum_add_distrib, hg] at hs
  have hdisj (j : Fin 4) : A 0 j + A q j ≤ 1 := by
    have hz : A 0 j * A q j = 0 :=
      (sum_eq_zero_iff_of_nonneg (s := univ) (fun k _ =>
        mul_nonneg (binary_nonneg A hA 0 k) (binary_nonneg A hA q k))).mp hq j (mem_univ j)
    rcases hA 0 j with h0|h0 <;> rcases hA q j with h1|h1 <;> simp [h0,h1] at hz <;> norm_num [h0,h1]
  have hsum : ∑ j, (A 0 j + A q j) = ∑ _j : Fin 4, (1:ℤ) := by
    rw [sum_add_distrib]
    change rowDegree A 0 + rowDegree A q = _
    rw [hd, hd]
    norm_num
  have hcompl (j) : A 0 j + A q j = 1 :=
    (sum_eq_sum_iff_of_le (fun k _ => hdisj k)).mp hsum j (mem_univ j)
  let x : Fin 4 → ℤ := fun i =>
    (if i = 0 then 2 else 0) + (if i = q then 2 else 0) - 1
  have hnull : x ᵥ* A = 0 := by
    funext j
    change ∑ i, x i * A i j = 0
    simp only [x, sub_mul, add_mul, one_mul, ite_mul, zero_mul,
      sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    change 2 * A 0 j + 2 * A q j - columnDegree A j = 0
    rw [hc]
    have := hcompl j
    omega
  by_contra hne
  have hx : x 0 = 0 := congrFun (eq_zero_of_vecMul_eq_zero hne hnull) 0
  unfold x at hx
  split_ifs at hx <;> omega

theorem regular_minimum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : Binary A)
    (hpos : 0 < n) (hne : A.det ≠ 0) (hd : ∀ i, rowDegree A i = 2) : 3 ≤ n := by
  have hle (i : Fin n) : (2 : ℤ) ≤ n := by
    rw [← hd i]
    simpa only [sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_fin,
      rowDegree] using sum_le_sum (s := univ) (fun j _ => binary_le_one A hA i j)
  have hn := hle ⟨0, hpos⟩
  by_contra h
  have he : n = 2 := by omega
  subst n
  have hrow (i j : Fin 2) : A i j = 1 := by
    have hsum : ∑ j, A i j = ∑ _j : Fin 2, (1:ℤ) := by
      change rowDegree A i = _
      norm_num [hd i]
    exact (sum_eq_sum_iff_of_le (fun k _ => binary_le_one A hA i k)).mp hsum j (mem_univ j)
  apply hne
  rw [det_fin_two]
  simp [hrow]

/-- A connected support offers at most two matching terms. A disconnected
nonsingular one would have blocks of orders three and four, which is impossible. -/
theorem regular_seven (A : Matrix (Fin 7) (Fin 7) ℤ) (hA : Binary A)
    (hd : ∀ i, rowDegree A i = 2) (hc : ∀ j, columnDegree A j = 2) : |A.det| ≠ 4 := by
  intro he
  by_cases hj : Joined A
  · have := cycle_bound hA hj hd hc 0
    omega
  have hne : A.det ≠ 0 := by intro hz; rw [hz, abs_zero] at he; omega
  obtain ⟨a, b, B, C, ha, hb, hn, hB, hC, _, hprod, e, f, hblk⟩ :=
    split_support_blocks A hA hne hj
  have hbn : B.det ≠ 0 := by
    intro hz
    rw [hz, abs_zero, zero_mul, he] at hprod
    omega
  have hcn : C.det ≠ 0 := by
    intro hz
    rw [hz, abs_zero, mul_zero, he] at hprod
    omega
  have hrow (x) : rowDegree (fromBlocks B 0 0 C) x = 2 := by
    rw [← hblk]
    simpa only [rowDegree, submatrix_apply, Equiv.sum_comp] using hd (e x)
  have hcol (y) : columnDegree (fromBlocks B 0 0 C) y = 2 := by
    rw [← hblk]
    exact (e.sum_comp (fun i => A i (f y))).trans (hc (f y))
  have hbrow (x) : rowDegree B x = 2 := by
    simpa [rowDegree, Fintype.sum_sum_type] using hrow (Sum.inl x)
  have hcrow (x) : rowDegree C x = 2 := by
    simpa [rowDegree, Fintype.sum_sum_type] using hrow (Sum.inr x)
  have hbcol (y) : columnDegree B y = 2 := by
    simpa [columnDegree, Fintype.sum_sum_type] using hcol (Sum.inl y)
  have hccol (y) : columnDegree C y = 2 := by
    simpa [columnDegree, Fintype.sum_sum_type] using hcol (Sum.inr y)
  have h1 := regular_minimum B hB ha hbn hbrow
  have h2 := regular_minimum C hC hb hcn hcrow
  rcases (show a = 4 ∨ b = 4 by omega) with rfl | rfl
  · exact hbn (regular_four B hB hbrow hbcol)
  · exact hcn (regular_four C hC hcrow hccol)

end SparseDet
