module

public import SparseDet.Bridge
import Mathlib.Tactic.FinCases

/-! Normalization of the unique off-diagonal entry in the order-six bridge. -/

@[expose] public section
open Finset Matrix SparseComponent SparseComponent.TotalOnes
namespace SparseDet

abbrev sixIndices : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv

/-- Two copies of the triangle block and the first entry of the upper
off-diagonal block. The first three indices precede the last three. -/
def bridgeCanonical : Matrix (Fin 6) (Fin 6) ℤ :=
  reindex sixIndices sixIndices (fromBlocks triangle (Matrix.single 0 0 1) 0 triangle)

private theorem canonical_blocks :
    bridgeCanonical.submatrix sixIndices sixIndices =
      fromBlocks triangle (Matrix.single 0 0 1) 0 triangle := by
  ext i j
  simp only [bridgeCanonical, submatrix_apply, reindex_apply, Equiv.symm_apply_apply]

private theorem upper_count {A : Matrix (Fin 6) (Fin 6) ℤ}
    (e g : Fin 3 ⊕ Fin 3 ≃ Fin 6) (X : Matrix (Fin 3) (Fin 3) ℤ)
    (h : A.submatrix e g = fromBlocks triangle X 0 triangle) :
    edgeCount A = 12 + edgeCount X := by
  have he : edgeCount (A.submatrix e g) = edgeCount A := by
    simp only [edgeCount, rowDegree, submatrix_apply, Equiv.sum_comp]
    exact Equiv.sum_comp e (fun i => ∑ j, A i j)
  have hs : edgeCount (fromBlocks triangle X 0 triangle) =
      edgeCount triangle + edgeCount X + edgeCount triangle := by
    simp [edgeCount, rowDegree, Fintype.sum_sum_type, sum_add_distrib, add_assoc]
  rw [← he, h, hs, triangle_data.2.1]
  omega

theorem bridge_canonical_data :
    Binary bridgeCanonical ∧ edgeCount bridgeCanonical = 13 ∧ |bridgeCanonical.det| = 4 := by
  have h : Bridge bridgeCanonical :=
    ⟨sixIndices,sixIndices,_,_,canonical_blocks,Or.inr rfl⟩
  refine ⟨?_,?_,h.det⟩
  · have hb : Binary (bridgeCanonical.submatrix sixIndices sixIndices) := by
      rw [canonical_blocks]
      rintro (i|i) (j|j)
      · exact triangle_data.1 i j
      · simp only [fromBlocks_apply₁₂, Matrix.single_apply]
        split <;> simp
      · exact Or.inl rfl
      · exact triangle_data.1 i j
    intro i j
    simpa only [submatrix_apply, Equiv.apply_symm_apply] using
      hb (sixIndices.symm i) (sixIndices.symm j)
  · rw [upper_count sixIndices sixIndices _ canonical_blocks]
    simp only [edgeCount, rowDegree, Fin.sum_univ_succ, univ_eq_empty, sum_empty]
    decide

private theorem upper_bridge {A : Matrix (Fin 6) (Fin 6) ℤ} (h : Bridge A) :
    ∃ (e g : Fin 3 ⊕ Fin 3 ≃ Fin 6) (X : Matrix (Fin 3) (Fin 3) ℤ),
      A.submatrix e g = fromBlocks triangle X 0 triangle := by
  obtain ⟨e,g,X,Y,he,hz⟩ := h
  rcases hz with rfl | rfl
  · let s := Equiv.sumComm (Fin 3) (Fin 3)
    refine ⟨s.trans e,s.trans g,Y,?_⟩
    change (A.submatrix e g).submatrix s s = _
    rw [he]
    ext (i|i) (j|j) <;> rfl
  · exact ⟨e,g,X,he⟩

/-- A binary off-diagonal block of total weight one has a unique entry. -/
private theorem single_entry (X : Matrix (Fin 3) (Fin 3) ℤ)
    (hb : Binary X) (he : edgeCount X = 1) :
    ∃ r c, X = Matrix.single r c 1 := by
  obtain ⟨r,_,hr⟩ := exists_ne_zero_of_sum_ne_zero
    (show (∑ i, rowDegree X i) ≠ 0 from (show edgeCount X ≠ 0 by omega))
  have hp := rowDegree_nonneg X hb r
  have hl := single_le_sum (f := rowDegree X) (fun i _ => rowDegree_nonneg X hb i) (mem_univ r)
  unfold edgeCount at he
  have hr1 : rowDegree X r = 1 := by omega
  obtain ⟨c,hc,hzero⟩ := rowDegree_one_support X hb r hr1
  refine ⟨r,c,?_⟩
  ext i j
  rw [Matrix.single_apply]
  by_cases hi : i = r
  · subst i
    by_cases hj : j = c
    · simp [hj,hc]
    · simp [Ne.symm hj,hzero j hj]
  · rw [ite_eq_right (fun h => hi h.1.symm)]
    have hs := sum_erase_add univ (rowDegree X) (mem_univ r)
    have hs0 : ∑ u ∈ univ.erase r, rowDegree X u = 0 := by omega
    have hi0 : rowDegree X i = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun u _ => rowDegree_nonneg X hb u)).mp hs0 i
        (mem_erase.mpr ⟨hi,mem_univ i⟩)
    exact (sum_eq_zero_iff_of_nonneg (fun v _ => binary_nonneg X hb i v)).mp hi0 j (mem_univ j)

private theorem triangle_shift (s i j : Fin 3) :
    triangle (Equiv.addRight s i) (Equiv.addRight s j) = triangle i j := by
  fin_cases s <;> fin_cases i <;> fin_cases j <;> decide

private theorem single_shift (r c i j : Fin 3) :
    Matrix.single r c (1:ℤ) (Equiv.addRight r i) (Equiv.addRight c j) =
      Matrix.single (0 : Fin 3) (0 : Fin 3) 1 i j := by
  have hi : r = Equiv.addRight r i ↔ 0 = i := by
    rw [← (Equiv.addRight r).injective.eq_iff (a := 0) (b := i)]
    change r = i+r ↔ 0+r = i+r
    rw [zero_add]
  have hj : c = Equiv.addRight c j ↔ 0 = j := by
    rw [← (Equiv.addRight c).injective.eq_iff (a := 0) (b := j)]
    change c = j+c ↔ 0+c = j+c
    rw [zero_add]
  simp only [Matrix.single_apply, hi, hj]

theorem bridge_iff_canonical {A : Matrix (Fin 6) (Fin 6) ℤ}
    (hb : Binary A) (he : edgeCount A = 13) :
    Bridge A ↔ ∃ e g : Equiv.Perm (Fin 6), A.submatrix e g = bridgeCanonical := by
  constructor
  · intro h
    obtain ⟨e,g,X,hx⟩ := upper_bridge h
    have hxb : Binary X := by
      have hs : Binary (fromBlocks triangle X 0 triangle) := by
        rw [← hx]
        exact fun u v => hb (e u) (g v)
      exact fun i j => hs (Sum.inl i) (Sum.inr j)
    have hxe : edgeCount X = 1 := by have := upper_count e g X hx; omega
    obtain ⟨r,c,rfl⟩ := single_entry X hxb hxe
    let s := Equiv.sumCongr (Equiv.addRight r) (Equiv.addRight c)
    have ht : A.submatrix (s.trans e) (s.trans g) =
        fromBlocks triangle (Matrix.single 0 0 1) 0 triangle := by
      change (A.submatrix e g).submatrix s s = _
      rw [hx]
      ext (i|i) (j|j)
      · exact triangle_shift r i j
      · exact single_shift r c i j
      · rfl
      · exact triangle_shift c i j
    refine ⟨sixIndices.symm.trans (s.trans e),sixIndices.symm.trans (s.trans g),?_⟩
    change (A.submatrix (s.trans e) (s.trans g)).submatrix sixIndices.symm sixIndices.symm = _
    rw [ht, ← canonical_blocks]
    ext i j
    simp only [submatrix_apply, Equiv.apply_symm_apply]
  · rintro ⟨e,g,h⟩
    refine ⟨sixIndices.trans e,sixIndices.trans g,Matrix.single 0 0 1,0,?_,Or.inr rfl⟩
    change (A.submatrix e g).submatrix sixIndices sixIndices = _
    rw [h,canonical_blocks]

end SparseDet
