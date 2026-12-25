module

public import SparseDet.RigidBase

/-! Strict bounds at the exceptional small orders in the dense case. -/

@[expose] public section

open Finset Matrix SparseComponent SparseComponent.TotalOnes
namespace SparseDet
variable {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}

/-- When two degree-three rows overlap twice, subtracting them leaves at most
two cofactor terms, each with at least four units of excess removed. -/
theorem exclude_overlap (t : Tight A k) (hc : ∀ j, 3 ≤ columnDegree A j)
    (hk : 2 * best (k-4) < best k) (i u : Fin n)
    (hi : rowDegree A i = 3) (hu : rowDegree A u = 3) (hne : i ≠ u) :
    gram A i u ≤ 1 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    by_contra! h
    have hm (j : Fin (n+1)) : |(laplaceMinor A i j).det| ≤ best (k-4) := by
      apply upper n _ (laplaceMinor_binary A t.bin i j)
      rw [general_edgeCount_minor A i j, hi, t.cost]
      have := binary_le_one A t.bin i j
      have := hc j
      omega
    have hb := det_row_difference_le A t.bin i u hne _ hm
    rw [t.eq, hi, hu] at hb
    exact hk.not_ge <| hb.trans <| mul_le_mul_of_nonneg_right (by omega) (best_pos _).le

/-- For a family of m triples with pairwise intersections at most one, count
ordered intersections by column and use d² ≥ 5d − 6 for each integer d. -/
theorem triples_bound (S : Finset (Fin n)) (hA : Binary A)
    (hS : ∀ i ∈ S, rowDegree A i = 3)
    (h : ∀ i ∈ S, ∀ u ∈ S, i ≠ u → gram A i u ≤ 1) :
    (S.card : ℤ) * (13 - S.card) ≤ 6 * n := by
  let d (j : Fin n) := ∑ i ∈ S, A i j
  have hd : ∑ j, d j = (S.card : ℤ) * 3 := by
    unfold d
    rw [sum_comm]
    change ∑ i ∈ S, rowDegree A i = _
    rw [sum_congr rfl hS, sum_const, nsmul_eq_mul]
  have hl : 15 * (S.card : ℤ) - 6 * n ≤ ∑ j, d j ^ 2 := by
    have ineq (j : Fin n) : 5 * d j - 6 ≤ d j ^ 2 := by
      rcases le_or_gt (d j) 2 with hj | hj
      · nlinarith [mul_nonneg_of_nonpos_of_nonpos (show d j - 2 ≤ 0 by omega)
          (show d j - 3 ≤ 0 by omega)]
      · nlinarith [mul_nonneg (show 0 ≤ d j - 2 by omega) (show 0 ≤ d j - 3 by omega)]
    have hb := sum_le_sum (s := (univ : Finset (Fin n))) fun j _ => ineq j
    rw [sum_sub_distrib, ← mul_sum, hd, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hb
    linarith
  have he : ∑ i ∈ S, ∑ u ∈ S, gram A i u = ∑ j, d j ^ 2 := by
    unfold gram
    calc
      _ = ∑ i ∈ S, ∑ j, ∑ u ∈ S, A i j * A u j := sum_congr rfl fun _ _ => sum_comm
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro j _
        simp only [d, pow_two, ← mul_sum, ← sum_mul]
  have hu (i : Fin n) (hi : i ∈ S) : ∑ u ∈ S, gram A i u ≤ (S.card : ℤ) + 2 := by
    calc
      _ ≤ ∑ u ∈ S, (1 + if i = u then 2 else 0 : ℤ) := by
        apply sum_le_sum
        intro u hu
        by_cases eq : i = u
        · subst u
          simp [gram_diagonal A hA, hS i hi]
        · simpa only [ite_eq_right eq, add_zero] using h i hi u hu eq
      _ = _ := by simp [sum_add_distrib, hi]
  have hb := sum_le_sum hu
  rw [he, sum_const, nsmul_eq_mul] at hb
  linarith

/-- For orders four through six there are at least n−1 triples. Their
intersections force a strict loss. The order-three budget is inefficient. -/
theorem no_tiny_eq {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (t : Tight A k) (hd : ∀ i, 3 ≤ rowDegree A i) (hc : ∀ j, 3 ≤ columnDegree A j)
    (h : (n=3 ∧ k=7) ∨ (n=4 ∧ k=8) ∨ (n=5 ∧ k=10) ∨ (n=6 ∧ k=13)) : False := by
  have hn : 4 ≤ n ∧ n ≤ 6 := by
    have hf := t.eff
    unfold Efficient at hf
    omega
  have hk : 2 * best (k-4) < best k := by
    rcases (show k = 8 ∨ k = 10 ∨ k = 13 by omega) with rfl | rfl | rfl <;> decide
  let S := univ.filter (fun i => rowDegree A i = 3)
  have hS (i : Fin n) (hi : i ∈ S) : rowDegree A i = 3 := (mem_filter.mp hi).2
  have hp := triples_bound S t.bin hS (fun i hi u hu =>
    exclude_overlap t hc hk i u (hS i hi) (hS u hu))
  have hm : n - 1 ≤ S.card := by
    have he (i : Fin n) :
        (4 : ℤ) - (if rowDegree A i = 3 then 1 else 0) ≤ rowDegree A i := by
      have := hd i
      split <;> omega
    have hl := sum_le_sum (s := (univ : Finset (Fin n))) fun i _ => he i
    rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at hl
    change (n : ℤ) * 4 - (S.card : ℤ) * 1 ≤ edgeCount A at hl
    rw [t.cost] at hl
    omega
  have hmax : S.card ≤ n := by simpa using S.card_le_univ
  have mh : ((n : ℤ) - 1) * (14 - n) ≤ (S.card : ℤ) * (13 - S.card) := by
    have h1 : 0 ≤ (S.card : ℤ) - (n - 1 : ℤ) := by omega
    have h2 : 0 ≤ (14 : ℤ) - S.card - n := by omega
    nlinarith [mul_nonneg h1 h2]
  have := mh.trans hp
  rcases (show n=4 ∨ n=5 ∨ n=6 by omega) with rfl | rfl | rfl <;> norm_num at this

/-- Neither exceptional cubic order can attain the integer bound. -/
theorem no_cubic_eq {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (t : Tight A k) (hd : ∀ i, 3 ≤ rowDegree A i) (hc : ∀ j, 3 ≤ columnDegree A j)
    (h : (n=8 ∨ n=11) ∧ k=2*n) : False := by
  have he : edgeCount A = 3 * (n : ℤ) := by rw [t.cost]; omega
  have hr := all_three A hd he
  have hcol : ∀ j, columnDegree A j = 3 :=
    all_three A.transpose hc (by rw [edgeCount_transpose, he])
  have hk : 2 * best (k-4) < best k := by
    rcases (show k = 16 ∨ k = 22 by omega) with rfl | rfl <;> decide
  have lin (i u : Fin n) : i ≠ u → gram A i u ≤ 1 :=
    exclude_overlap t hc hk i u (hr i) (hr u)
  have hb := cubic_small_strict A t.bin hr hcol h.1 lin
  rw [t.eq, h.2] at hb
  exact (lt_irrefl _ hb)

end SparseDet
