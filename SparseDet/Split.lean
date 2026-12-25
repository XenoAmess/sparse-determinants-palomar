module

public import SparseDet.Connectivity

/-! A disconnected nonsingular support splits into two nonempty square blocks. -/

@[expose] public section

open Finset Matrix SparseComponent SparseComponent.TotalOnes
namespace SparseDet

/-- Both colour classes have matching cardinalities on the two sides. -/
theorem colour_card {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : Binary A)
    (hne : A.det ≠ 0) (r c : Fin n → Prop) [DecidablePred r] [DecidablePred c]
    (h : ∀ i j, A i j = 1 → (r i ↔ c j)) :
    Fintype.card {j // c j} = Fintype.card {i // r i} := by
  have hs := support_balance hA hne (fun i => if r i then 1 else 0)
    (fun j => if c j then 1 else 0) (by
      intro i j hij
      simp only [h i j hij])
  simpa only [Fintype.card_subtype, sum_boole, Nat.cast_id] using hs.symm

/-- The two blocks are obtained by independent row and column reindexing. -/
theorem split_support_blocks {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : Binary A) (hne : A.det ≠ 0) (h : ¬ Joined A) :
    ∃ (a b : ℕ) (B : Matrix (Fin a) (Fin a) ℤ) (C : Matrix (Fin b) (Fin b) ℤ),
      0 < a ∧ 0 < b ∧ n = a + b ∧ Binary B ∧ Binary C ∧
      edgeCount A = edgeCount B + edgeCount C ∧ |A.det| = |B.det| * |C.det| ∧
      ∃ e f : Fin a ⊕ Fin b ≃ Fin n, A.submatrix e f = fromBlocks B 0 0 C := by
  classical
  unfold Joined at h
  push Not at h
  obtain ⟨r, c, hcol, i, j, hij⟩ := h
  let a := Fintype.card {x // r x}
  let b := Fintype.card {x // ¬r x}
  have ha : Fintype.card {y // c y} = a := colour_card A hA hne r c hcol
  have hb : Fintype.card {y // ¬c y} = b :=
    colour_card A hA hne (fun x => ¬r x) (fun y => ¬c y) fun x y e => not_congr (hcol x y e)
  have hpos : 0 < a ∧ 0 < b := by
    rcases hij with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · rw [← hb]
      exact ⟨Fintype.card_pos_iff.mpr ⟨⟨i, hi⟩⟩, Fintype.card_pos_iff.mpr ⟨⟨j, hj⟩⟩⟩
    · rw [← ha]
      exact ⟨Fintype.card_pos_iff.mpr ⟨⟨j, hj⟩⟩, Fintype.card_pos_iff.mpr ⟨⟨i, hi⟩⟩⟩
  let e : Fin a ⊕ Fin b ≃ Fin n :=
    (Equiv.sumCongr (Fintype.equivFin {x // r x}).symm
      (Fintype.equivFin {x // ¬r x}).symm).trans (Equiv.sumCompl r)
  let f : Fin a ⊕ Fin b ≃ Fin n :=
    (Equiv.sumCongr (Fintype.equivFinOfCardEq ha).symm
      (Fintype.equivFinOfCardEq hb).symm).trans (Equiv.sumCompl c)
  have hn : n = a + b := by
    simpa only [Fintype.card_sum, Fintype.card_fin] using (Fintype.card_congr e).symm
  let B := A.submatrix (fun x => e (Sum.inl x)) (fun y => f (Sum.inl y))
  let C := A.submatrix (fun x => e (Sum.inr x)) (fun y => f (Sum.inr y))
  have hblk : A.submatrix e f = fromBlocks B 0 0 C := by
    ext (x|x) (y|y)
    · rfl
    · have hx : r (e (Sum.inl x)) := ((Fintype.equivFin {x // r x}).symm x).property
      have hy : ¬ c (f (Sum.inr y)) := ((Fintype.equivFinOfCardEq hb).symm y).property
      exact (hA _ _).resolve_right fun he => hy ((hcol _ _ he).mp hx)
    · have hx : ¬ r (e (Sum.inr x)) := ((Fintype.equivFin {x // ¬r x}).symm x).property
      have hy : c (f (Sum.inl y)) := ((Fintype.equivFinOfCardEq ha).symm y).property
      exact (hA _ _).resolve_right fun he => hx ((hcol _ _ he).mpr hy)
    · rfl
  refine ⟨a, b, B, C, hpos.1, hpos.2, hn, fun x y => hA _ _, fun x y => hA _ _, ?_, ?_,
    e, f, hblk⟩
  · have he : edgeCount (A.submatrix e f) = edgeCount A := by
      simp only [edgeCount, rowDegree, submatrix_apply, Equiv.sum_comp]
      exact Equiv.sum_comp e (fun i => ∑ j, A i j)
    rw [← he, hblk]
    simp [edgeCount, rowDegree, Fintype.sum_sum_type]
  · rw [← abs_det_submatrix_equiv_equiv e f A, hblk, det_fromBlocks_zero₂₁, abs_mul]

theorem split_support {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : Binary A) (hne : A.det ≠ 0) (h : ¬ Joined A) :
    ∃ (a b : ℕ) (B : Matrix (Fin a) (Fin a) ℤ) (C : Matrix (Fin b) (Fin b) ℤ),
      0 < a ∧ 0 < b ∧ n = a + b ∧ Binary B ∧ Binary C ∧
      edgeCount A = edgeCount B + edgeCount C ∧ |A.det| = |B.det| * |C.det| := by
  obtain ⟨a, b, B, C, ha, hb, hn, hB, hC, he, hd, _⟩ := split_support_blocks A hA hne h
  exact ⟨a, b, B, C, ha, hb, hn, hB, hC, he, hd⟩

end SparseDet
