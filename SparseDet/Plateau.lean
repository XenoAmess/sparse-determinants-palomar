module

public import SparseDet.Five
public import SparseDet.BridgeCanonical
public import SparseDet.OddRow
public import SparseDet.RegularPlateau
public import SparseDet.Peel
public import SparseDet.SmallOrder

/-! All equality cases at the flat parts of the envelope. -/
@[expose] public section
open Finset Matrix SparseComponent SparseComponent.TotalOnes
namespace SparseDet

/-- A test on entries alone, applied after the last unit-line deletion. -/
inductive PlateauEnd : {m : ℕ} → Matrix (Fin m) (Fin m) ℤ → ℕ → Prop
  | empty {A : Matrix (Fin 0) (Fin 0) ℤ} {k : ℕ} (h : k ≤ 2) : PlateauEnd A k
  | one {A : Matrix (Fin 3) (Fin 3) ℤ} (h : ∃ e f : Equiv.Perm (Fin 3),
      A.submatrix e f = triangle) : PlateauEnd A 4
  | two {A : Matrix (Fin 6) (Fin 6) ℤ} (h : ∃ e f : Fin 3 ⊕ Fin 3 ≃ Fin 6,
      A.submatrix e f = fromBlocks triangle 0 0 triangle) : PlateauEnd A 7
  | extra {A : Matrix (Fin 6) (Fin 6) ℤ} (h : ∃ e f : Equiv.Perm (Fin 6),
      A.submatrix e f = bridgeCanonical) : PlateauEnd A 7
  | small {A : Matrix (Fin 5) (Fin 5) ℤ} (h : FiveShape A) : PlateauEnd A 7

variable {n m k : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {B : Matrix (Fin m) (Fin m) ℤ}

theorem PlateauEnd.value (h : PlateauEnd A k) : |A.det| = best k := by
  cases h with
  | empty hk =>
    rw [det_isEmpty, abs_one]
    rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl <;> decide
  | @one D hw =>
    obtain ⟨e,f,h⟩ := hw
    rw [← abs_det_submatrix_equiv_equiv e f D, h, triangle_data.2.2]
    decide
  | @two D hw =>
    obtain ⟨e,f,h⟩ := hw
    rw [← abs_det_submatrix_equiv_equiv e f D, h, det_fromBlocks_zero₂₁, abs_mul, triangle_data.2.2]
    decide
  | @extra D hw =>
    obtain ⟨e,f,h⟩ := hw
    rw [← abs_det_submatrix_equiv_equiv e f D, h, bridge_canonical_data.2.2]
    decide
  | small h => exact h.value

private theorem row_lower (hr : ∀ i, 2 ≤ rowDegree A i) : 2*(n:ℤ) ≤ edgeCount A := by
  simpa [edgeCount, mul_comm] using sum_le_sum (s:=univ) (fun i _ => hr i)

private theorem regular_rows (hr : ∀ i, 2 ≤ rowDegree A i) (he : edgeCount A ≤ 2 * (n:ℤ)) :
    ∀ i, rowDegree A i = 2 := by
  have eq : ∑ _ : Fin n, (2:ℤ) = ∑ i, rowDegree A i := by
    have h := le_antisymm (row_lower hr) he
    simpa [edgeCount, mul_comm] using h
  exact fun i => ((sum_eq_sum_iff_of_le (fun j _ => hr j)).mp eq i (mem_univ i)).symm

private theorem one_triple (hr : ∀ i, 2 ≤ rowDegree A i) (he : edgeCount A = 2 * (n:ℤ)+1) :
    ∃ r, rowDegree A r = 3 ∧ ∀ i, i ≠ r → rowDegree A i = 2 := by
  obtain ⟨r, h⟩ : ∃ r, rowDegree A r ≠ 2 := by
    by_contra! h
    simp [edgeCount,h,mul_comm] at he
  have hs : rowDegree A r + (∑ i ∈ univ.erase r, rowDegree A i) = 2*(n:ℤ)+1 :=
    (add_sum_erase univ (rowDegree A) (mem_univ r)).trans he
  have hm : (∑ _i ∈ univ.erase r, (2:ℤ)) = 2*(n:ℤ)-2 := by
    rw [sum_const,card_erase_of_mem (mem_univ r),card_univ,Fintype.card_fin,nsmul_eq_mul]
    have := Fin.pos r
    omega
  have hl := sum_le_sum (s:=univ.erase r) (fun i _ => hr i)
  have := hr r
  refine ⟨r,by omega,fun i hi => ?_⟩
  have eq : (∑ _i ∈ univ.erase r, (2:ℤ)) = ∑ i ∈ univ.erase r, rowDegree A i := by omega
  exact ((sum_eq_sum_iff_of_le (fun j _ => hr j)).mp eq i
    (mem_erase.mpr ⟨hi,mem_univ i⟩)).symm

private theorem order_three (D : Matrix (Fin 3) (Fin 3) ℤ) (hb : Binary D)
    (hr : ∀ i, 2 ≤ rowDegree D i) (he : edgeCount D ≤ 7) (hd : |D.det| = 2) :
    PlateauEnd D 4 := by
  by_cases h6 : edgeCount D ≤ 6
  · have t : Tight D 3 :=
      ⟨hb,by have := row_lower hr; omega,hd,Or.inl rfl⟩
    exact .one (size_three_block t (regular_rows hr h6))
  obtain ⟨r,ht,ho⟩ := one_triple hr (by omega)
  have hf (j) : D r j = 1 := by
    have h : (∑ j, D r j) = ∑ _j : Fin 3, (1:ℤ) := by
      change rowDegree D r = _
      norm_num [ht]
    exact (sum_eq_sum_iff_of_le (fun j _ => binary_le_one D hb r j)).mp h j (mem_univ j)
  obtain ⟨i,hi⟩ := exists_ne r
  obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero
    (show (∑ j, D i j) ≠ 0 from (ho i hi).trans_ne (by decide))
  have hij := (hb i j).resolve_left hj
  obtain ⟨v,hv,hiv⟩ := second_neighbor _ hb i j (ho i hi) hij
  have hs := exclude_low_square (k:=4) hb (by omega) (by rw [hd]; decide)
  exact (hs i r j v hi.symm hv (ho i hi) hij hiv (hf j) (hf v)).elim

private theorem order_six (D : Matrix (Fin 6) (Fin 6) ℤ) (hb : Binary D)
    (hr : ∀ i, 2 ≤ rowDegree D i) (he : edgeCount D ≤ 13) (hd : |D.det| = 4) :
    PlateauEnd D 7 := by
  by_cases h12 : edgeCount D ≤ 12
  · exact .two (twin_triangles hb (by have := row_lower hr; omega) hd (regular_rows hr h12))
  have h13 : edgeCount D = 13 := by omega
  obtain ⟨r,ht,ho⟩ := one_triple hr h13
  obtain ⟨j,hj,_,hb',he',hd'⟩ := odd_row_erase D hb r ht ho hd le_rfl
  have hrows (i) : rowDegree (eraseOne D r j) i = 2 := by
    by_cases hi : i = r
    · subst i
      simp only [rowDegree,eraseOne_apply,ite_true,sum_sub_distrib]
      simp [show ∑ j, D r j = 3 from ht]
    · simpa [rowDegree,eraseOne_apply,hi] using ho i hi
  have hz : eraseOne D r j r j = 0 := by simp [eraseOne_apply,hj]
  have hfix (u v) (h : u ≠ r ∨ v ≠ j) : D u v = eraseOne D r j u v := by
    rcases h with h|h <;> simp [eraseOne_apply,h]
  have hs := exclude_low_square (k:=7) hb (by omega) (by rw [hd]; decide)
  exact .extra ((bridge_iff_canonical hb h13).mp
    (bridge_of_erasure r j hj hz hfix hb' (by omega) (by rwa [hd']) hrows hs))


private theorem plateau_core (hb : Binary A) (hs : Stopped A) (hk : ¬ Efficient k)
    (he : edgeCount A ≤ (n : ℤ)+k) (hd : |A.det| = best k) : PlateauEnd A k := by
  have hn : A.det ≠ 0 := fun h => (best_pos k).ne (by rwa [h,abs_zero] at hd)
  have hr (i) : 2 ≤ rowDegree A i := by
    have := rowDegree_pos_of_det_ne_zero A hb hn i
    have := hs.1 i
    omega
  have hc (j) : 2 ≤ columnDegree A j := by
    have := columnDegree_pos_of_det_ne_zero A hb hn j
    have := hs.2 j
    omega
  have lower := row_lower hr
  have upperOrder : n ≤ k := by omega
  have hc' (j) : 2 ≤ rowDegree A.transpose j := hc j
  have heT : edgeCount A.transpose ≤ (n:ℤ)+k := by rwa [edgeCount_transpose]
  unfold Efficient at hk
  rcases (show k ≤ 2 ∨ k=4 ∨ k=7 by omega) with hk'|rfl|rfl
  · have hz : n = 0 := by
      by_contra hne
      have hm : n = 2 := by
        have hi := hr ⟨0,by omega⟩
        have hu : rowDegree A ⟨0,by omega⟩ ≤ n := by
          exact (sum_le_sum (s:=(univ : Finset (Fin n)))
            (fun j _ => binary_le_one A hb ⟨0,by omega⟩ j)).trans
              (show (∑ _j : Fin n, (1:ℤ)) ≤ n by simp)
        omega
      have := regular_minimum A hb (by omega) hn (regular_rows hr (by omega))
      omega
    subst n
    exact .empty hk'
  · have := (small_order A hb).1
    change |A.det| = 2 at hd
    rcases (show n=3 ∨ n=4 by omega) with rfl|rfl
    · exact order_three A hb hr (by omega) hd
    exact (hn (regular_four A hb (regular_rows hr (by omega)) (regular_rows (A := A.transpose) hc' (by omega)))).elim
  · have := (small_order A hb).2
    change |A.det| = 4 at hd
    rcases (show n=5 ∨ n=6 ∨ n=7 by omega) with rfl|rfl|rfl
    · have h12 : edgeCount A = 12 := by
        by_contra h
        have t : Tight A 6 := ⟨hb,efficient_cost hb (by unfold Efficient; decide)
          (by omega) hd,hd,by unfold Efficient; decide⟩
        obtain ⟨a,b,f,h1,h2,_⟩ := tight_counts t
        omega
      exact .small (five_shape A hb h12 hr hc hd)
    · exact order_six A hb hr (by omega) hd
    exact (regular_seven A hb (regular_rows hr (by omega)) (regular_rows (A := A.transpose) hc' (by omega)) hd).elim

/-- For every completed sequence of deletions the remaining support
decides equality, including singular matrices and order zero. -/
theorem plateau_iff (hb : Binary A) (he : edgeCount A ≤ (n:ℤ)+k) (hk : ¬ Efficient k)
    (hp : Peels A B) : |A.det| = best k ↔ PlateauEnd B k := by
  obtain ⟨hb',hs,hc,hd⟩ := hp.data hb
  rw [← hd]
  exact ⟨plateau_core hb' hs hk (by omega), PlateauEnd.value⟩

end SparseDet
