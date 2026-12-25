module
public import SparseDet.GapLow
public import SparseDet.GapDense

/-! An absolute relative gap from the sparse determinant envelope. -/
@[expose] public section
open Matrix SparseComponent SparseComponent.TotalOnes
namespace SparseDet

private theorem gap_single {n k : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (hb : Binary A) (ih : GapAt n) (i : Fin (n+1)) (hi : rowDegree A i = 1)
    (he : edgeCount A ≤ ((n+1:ℕ):ℤ)+k) (hlt : |A.det| < best k) :
    192*|A.det| ≤ 191*best k := by
  obtain ⟨j,hij,hz⟩ := rowDegree_one_support A hb i hi
  rw [← abs_det_laplaceMinor A i j hij hz] at hlt ⊢
  apply ih _ (laplaceMinor_binary A hb i j) _ _ hlt
  rw [edgeCount_laplaceMinor A i j hz]
  have := incident_columnDegree_ge_one A hb i j hij
  omega

theorem gap_at (n : ℕ) : GapAt n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A hb k he hlt
    by_cases hsmall : k ≤ 23
    · have h : best k ≤ 192 := best_mono hsmall
      omega
    have hk : 24 ≤ k := by omega
    by_cases hne : A.det = 0
    · rw [hne, abs_zero]
      have := best_pos k
      omega
    by_cases hcost : edgeCount A = (n:ℤ) + k
    case neg =>
      have := upper n A hb (k-1) (by omega)
      have := gap_step k hk
      omega
    cases n with
    | zero => simp [edgeCount] at hcost; omega
    | succ n =>
      have ht := binary_transpose A hb
      have he' : edgeCount A.transpose ≤ ((n+1:ℕ):ℤ)+k := by rwa [edgeCount_transpose]
      have hlt' : |A.transpose.det| < best k := by rwa [det_transpose]
      by_cases hr : ∃ i, rowDegree A i = 1
      · obtain ⟨i,hi⟩ := hr
        exact gap_single A hb (ih n (by omega)) i hi he hlt
      by_cases hc : ∃ j, columnDegree A j = 1
      · obtain ⟨j,hj⟩ := hc
        rw [← det_transpose]
        exact gap_single A.transpose ht (ih n (by omega)) j hj he' hlt'
      push Not at hr hc
      have dr (i) : 2 ≤ rowDegree A i := by
        have := rowDegree_pos_of_det_ne_zero A hb hne i
        have := hr i
        omega
      have dc (j) : 2 ≤ columnDegree A j := by
        have := columnDegree_pos_of_det_ne_zero A hb hne j
        have := hc j
        omega
      by_cases h : ∃ i, rowDegree A i = 2
      · exact gap_low ih A hb hne dr dc h k he hk hlt
      by_cases h' : ∃ j, columnDegree A j = 2
      · rw [← det_transpose]
        exact gap_low ih A.transpose ht (by rwa [det_transpose]) dc dr h' k he' hk hlt'
      push Not at h h'
      exact gap_dense A hb hne (fun i => by have := dr i; have := h i; omega)
        (fun j => by have := dc j; have := h' j; omega) hcost hk hlt

theorem uniform_gap {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hb : Binary A) (he : edgeCount A ≤ (n:ℤ) + k) :
    |A.det| = best k ∨ 192*|A.det| ≤ 191*best k :=
  (upper n A hb k he).eq_or_lt.imp_right (gap_at n A hb k he)

end SparseDet
