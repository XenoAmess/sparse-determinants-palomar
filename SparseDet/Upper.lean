module
public import SparseDet.Arithmetic
public import SparseDet.LowMinors
public import SparseDet.Low
public import SparseDet.Dense
public import SparseDet.Cubic

/-! Strong induction in the order. No restriction on the budget for the minors. -/

@[expose] public section
open Finset Matrix SparseComponent SparseComponent.TotalOnes
namespace SparseDet
variable {n : ℕ}

theorem peel_one (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (hA : Binary A)
    (ih : BoundAt n) (i : Fin (n+1)) (hi : rowDegree A i = 1)
    (k : ℕ) (he : edgeCount A ≤ ((n+1 : ℕ) : ℤ) + k) : |A.det| ≤ best k := by
  obtain ⟨j, hij, hz⟩ := rowDegree_one_support A hA i hi
  rw [← abs_det_laplaceMinor A i j hij hz]
  apply ih _ (laplaceMinor_binary A hA i j)
  rw [edgeCount_laplaceMinor A i j hz]
  have := incident_columnDegree_ge_one A hA i j hij
  omega

theorem cubic_overlap (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (hA : Binary A)
    (ih : BoundAt n) (hd : ∀ i, rowDegree A i = 3) (hc : ∀ j, columnDegree A j = 3)
    (i u : Fin (n+1)) (hne : i ≠ u) (hs : 2 ≤ gram A i u)
    (k : ℕ) (hk : 4 ≤ k) (he : edgeCount A ≤ ((n+1 : ℕ) : ℤ) + k) :
    |A.det| ≤ best k := by
  have hm (j : Fin (n+1)) : |(laplaceMinor A i j).det| ≤ best (k - 4) := by
    apply ih _ (laplaceMinor_binary A hA i j)
    rw [general_edgeCount_minor A i j, hd, hc]
    have := binary_le_one A hA i j
    omega
  apply (det_row_difference_le A hA i u hne _ hm).trans
  calc
    _ ≤ 2 * best (k - 4) := mul_le_mul_of_nonneg_right (by rw [hd, hd]; omega)
      (best_pos _).le
    _ ≤ 2 * best (k - 3) := mul_le_mul_of_nonneg_left (best_mono (by omega)) (by decide)
    _ ≤ best k := by rw [two_mul]; exact best_three k (by omega)

theorem all_three (A : Matrix (Fin n) (Fin n) ℤ)
    (hd : ∀ i, 3 ≤ rowDegree A i) (he : edgeCount A = 3 * (n:ℤ)) :
    ∀ i, rowDegree A i = 3 := by
  have hs : (∑ _i : Fin n, (3 : ℤ)) = ∑ i, rowDegree A i := by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_comm]
    exact he.symm
  exact fun i => ((sum_eq_sum_iff_of_le (fun j _ => hd j)).mp hs i (mem_univ i)).symm

theorem high_bound (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (hA : Binary A)
    (ih : BoundAt n) (hdet : A.det ≠ 0)
    (hd : ∀ i, 3 ≤ rowDegree A i) (hc : ∀ j, 3 ≤ columnDegree A j)
    (k : ℕ) (he : edgeCount A ≤ ((n+1 : ℕ) : ℤ) + k) : |A.det| ≤ best k := by
  by_cases h : (n+1 = 8 ∨ n+1 = 11) ∧ edgeCount A = 3 * ((n+1 : ℕ) : ℤ)
  · have hd' := all_three A hd h.2
    have hc' : ∀ j, columnDegree A j = 3 :=
      all_three A.transpose hc (by rw [edgeCount_transpose, h.2])
    by_cases lin : ∀ i j, i ≠ j → gram A i j ≤ 1
    · exact (cubic_small A hA hd' hc' h.1 lin).trans (best_mono (by omega))
    push Not at lin
    obtain ⟨i, u, hne, hs⟩ := lin
    exact cubic_overlap A hA ih hd' hc' i u hne hs k (by omega) he
  · exact dense_bound A hA hdet hd hc (fun hn heq => h ⟨hn, heq⟩) k he

/-- The integer bound holds at every order and every budget, including k > n. -/
theorem upper (n : ℕ) : BoundAt n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A hA k he
    cases n with
    | zero =>
      rw [det_fin_zero, abs_one]
      exact best_pos k
    | succ n =>
      have ih' := ih n (by omega)
      by_cases hdet : A.det = 0
      · rw [hdet, abs_zero]
        exact (best_pos k).le
      have hT := binary_transpose A hA
      have heT : edgeCount A.transpose ≤ ((n+1 : ℕ) : ℤ) + k := by
        rw [edgeCount_transpose]; exact he
      by_cases hrow : ∃ i, rowDegree A i = 1
      · obtain ⟨i, hi⟩ := hrow
        exact peel_one A hA ih' i hi k he
      by_cases hcol : ∃ j, columnDegree A j = 1
      · obtain ⟨j, hj⟩ := hcol
        rw [← det_transpose]
        exact peel_one A.transpose hT ih' j hj k heT
      push Not at hrow hcol
      have hd (i) : 2 ≤ rowDegree A i := by
        have := rowDegree_pos_of_det_ne_zero A hA hdet i
        have := hrow i
        omega
      have hc (j) : 2 ≤ columnDegree A j := by
        have := columnDegree_pos_of_det_ne_zero A hA hdet j
        have := hcol j
        omega
      by_cases hr : ∃ i, rowDegree A i = 2
      · exact low_bound ih A hA hdet hd hc hr k he
      by_cases hh : ∃ j, columnDegree A j = 2
      · rw [← det_transpose]
        exact low_bound ih A.transpose hT (by rwa [det_transpose]) hc hd hh k heT
      push Not at hr hh
      exact high_bound A hA ih' hdet
        (fun i => by have := hd i; have := hr i; omega)
        (fun j => by have := hc j; have := hh j; omega) k he

end SparseDet
