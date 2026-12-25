module

public import SparseDet.Partition
public import SparseDet.SquareFree
import Mathlib.Tactic.FinCases

/-! The order-six support with one extra entry joining two triangles. -/

@[expose] public section
open Finset Matrix SparseComponent SparseComponent.TotalOnes

namespace SparseDet

/-- Independent row and column permutations give a block triangular
matrix with two triangle blocks. With thirteen binary ones the off-diagonal
blocks together contain exactly one entry equal to one. -/
def Bridge (A : Matrix (Fin 6) (Fin 6) ℤ) : Prop :=
  ∃ (e g : Fin 3 ⊕ Fin 3 ≃ Fin 6) (X Y : Matrix (Fin 3) (Fin 3) ℤ),
    A.submatrix e g = fromBlocks triangle X Y triangle ∧ (X = 0 ∨ Y = 0)

theorem Bridge.det {A : Matrix (Fin 6) (Fin 6) ℤ} (h : Bridge A) : |A.det| = 4 := by
  obtain ⟨e,g,X,Y,he,hz⟩ := h
  rw [← abs_det_submatrix_equiv_equiv e g A, he]
  rcases hz with rfl | rfl
  · rw [det_fromBlocks_zero₁₂, abs_mul, triangle_data.2.2]; decide
  · rw [det_fromBlocks_zero₂₁, abs_mul, triangle_data.2.2]; decide

/-- In a split of a tight support with row sums two, each block's
excess is its order, so neither block is a zero-excess component. -/
private theorem split_twos {n : ℕ} {D : Matrix (Fin n) (Fin n) ℤ}
    (t : Tight D n) (hr : ∀ i, rowDegree D i = 2) (h : ¬ Joined D) :
    ∃ (m l : ℕ) (B : Matrix (Fin m) (Fin m) ℤ) (C : Matrix (Fin l) (Fin l) ℤ),
      3 ≤ m ∧ 3 ≤ l ∧ n = m+l ∧ Tight B m ∧ Tight C l ∧
      (∀ i, rowDegree B i = 2) ∧ (∀ i, rowDegree C i = 2) ∧
      ∃ e g : Fin m ⊕ Fin l ≃ Fin n, D.submatrix e g = fromBlocks B 0 0 C := by
  obtain ⟨m,l,B,C,hm,hl,hn,hb,hc,he,hd,e,g,hblk⟩ := split_support_blocks D t.bin t.ne h
  obtain ⟨p,q,_,_,hp,hq⟩ := tight_split t B C hn hb hc he hd
  have hrow (x) : rowDegree (fromBlocks B 0 0 C) x = 2 := by
    rw [← hblk]
    simpa only [rowDegree, submatrix_apply, Equiv.sum_comp] using hr (e x)
  have hrb (i) : rowDegree B i = 2 := by
    simpa [rowDegree, Fintype.sum_sum_type] using hrow (Sum.inl i)
  have hrc (i) : rowDegree C i = 2 := by
    simpa [rowDegree, Fintype.sum_sum_type] using hrow (Sum.inr i)
  have sub {a r : ℕ} {M : Matrix (Fin a) (Fin a) ℤ} (ha : 0 < a)
      (hM : ∀ i, rowDegree M i = 2)
      (hpart : r = 0 ∧ edgeCount M = a ∧ M.det ≠ 0 ∨ Tight M r) :
      3 ≤ a ∧ Tight M a := by
    have hsum : edgeCount M = (a : ℤ) * 2 := by simp [edgeCount, hM]
    rcases hpart with hzero | tm
    · omega
    have heq : r = a := by have := tm.cost; omega
    subst r
    exact ⟨by have heff := tm.eff; unfold Efficient at heff; omega, tm⟩
  obtain ⟨hm3,tb⟩ := sub hm hrb hp
  obtain ⟨hl3,tc⟩ := sub hl hrc hq
  exact ⟨m,l,B,C,hm3,hl3,hn,tb,tc,hrb,hrc,e,g,hblk⟩

theorem size_three_block {D : Matrix (Fin 3) (Fin 3) ℤ}
    (t : Tight D 3) (hr : ∀ i, rowDegree D i = 2) :
    ∃ e g : Equiv.Perm (Fin 3), D.submatrix e g = triangle := by
  apply triangle_equiv t
  by_contra h
  obtain ⟨m,l,_,_,hm,hl,hn,_⟩ := split_twos t hr h
  omega

theorem twin_triangles {B : Matrix (Fin 6) (Fin 6) ℤ}
    (hb : Binary B) (he : edgeCount B = 12) (hd : |B.det| = 4)
    (hr : ∀ u, rowDegree B u = 2) :
    ∃ e g : Fin 3 ⊕ Fin 3 ≃ Fin 6, B.submatrix e g = fromBlocks triangle 0 0 triangle := by
  have t : Tight B 6 := ⟨hb,he,hd,Or.inr (Or.inr (Or.inl rfl))⟩
  have h : ¬ Joined B := fun hj => by have := joined_types t hj; omega
  obtain ⟨m,l,U,V,hm,hl,hn,tu,tv,hu,hv,e,g,hblk⟩ := split_twos t hr h
  have hm3 : m = 3 := by omega
  have hl3 : l = 3 := by omega
  subst m l
  obtain ⟨r,c,hu'⟩ := size_three_block tu hu
  obtain ⟨s,d,hv'⟩ := size_three_block tv hv
  refine ⟨(Equiv.sumCongr r s).trans e, (Equiv.sumCongr c d).trans g, ?_⟩
  change (B.submatrix e g).submatrix (Equiv.sumCongr r s) (Equiv.sumCongr c d) = _
  rw [hblk]
  ext (i|i) (j|j)
  · exact congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M i j) hu'
  · rfl
  · rfl
  · exact congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M i j) hv'

/-- Filling an internal zero completes a square through a row whose two
original entries have not changed. -/
private theorem internal_square {A B : Matrix (Fin 6) (Fin 6) ℤ}
    (r c : Fin 3 → Fin 6) (hr : Function.Injective r) (hc : Function.Injective c)
    (ht : ∀ u v, B (r u) (c v) = triangle u v) (x y : Fin 3)
    (hxy : A (r x) (c y) = 1) (hz : B (r x) (c y) = 0)
    (hoff : ∀ u v, u ≠ r x ∨ v ≠ c y → A u v = B u v)
    (hrow : ∀ u, rowDegree B u = 2) (hs : SquareFreeAtTwo A) : False := by
  have local_edge (p q : Fin 3) : triangle p q = 0 →
      p+1 ≠ p ∧ p+1 ≠ q ∧ triangle (p+1) q = 1 ∧
      triangle (p+1) (p+1) = 1 ∧ triangle p (p+1) = 1 := by
    fin_cases p <;> fin_cases q <;> decide
  rw [ht] at hz
  obtain ⟨hu,hv,huy,huv,hxv⟩ := local_edge x y hz
  have hu' := hr.ne hu
  have hv' := hc.ne hv
  have hdeg : rowDegree A (r (x+1)) = 2 := by
    rw [← hrow (r (x+1))]
    exact sum_congr rfl (fun v _ => hoff _ v (Or.inl hu'))
  apply hs _ _ _ _ hu'.symm hv' hdeg _ _ hxy
  · rw [hoff _ _ (Or.inr hv'), ht, hxv]
  · rw [hoff _ _ (Or.inl hu'), ht, huy]
  · rw [hoff _ _ (Or.inl hu'), ht, huv]

/-- Restoring one entry in the two-triangle support must put it between
the blocks if every square through a degree-two row is forbidden. -/
theorem bridge_of_erasure {A B : Matrix (Fin 6) (Fin 6) ℤ} (i j : Fin 6)
    (hij : A i j = 1) (hzero : B i j = 0)
    (hoff : ∀ u v, u ≠ i ∨ v ≠ j → A u v = B u v)
    (hb : Binary B) (he : edgeCount B = 12) (hd : |B.det| = 4)
    (hr : ∀ u, rowDegree B u = 2) (hs : SquareFreeAtTwo A) : Bridge A := by
  obtain ⟨e,g,hblk⟩ := twin_triangles hb he hd hr
  obtain ⟨x,rfl⟩ := e.surjective i
  obtain ⟨y,rfl⟩ := g.surjective j
  have hblock (u v) :
      B (e u) (g v) = fromBlocks triangle 0 0 triangle u v :=
    congrArg (fun M => M u v) hblk
  have hfix (u v) (h : u ≠ x ∨ v ≠ y) :
      A.submatrix e g u v = fromBlocks triangle 0 0 triangle u v :=
    (hoff _ _ (h.imp (fun h => e.injective.ne h) (fun h => g.injective.ne h))).trans (hblock u v)
  cases x <;> cases y
  · rename_i x y
    exact False.elim (internal_square (fun i => e (Sum.inl i)) (fun j => g (Sum.inl j))
      (e.injective.comp Sum.inl_injective) (g.injective.comp Sum.inl_injective)
      (fun u v => hblock (Sum.inl u) (Sum.inl v)) x y hij hzero hoff hr hs)
  · refine ⟨e,g,(A.submatrix e g).toBlocks₁₂,0,?_,Or.inr rfl⟩
    ext (u|u) (v|v)
    · exact hfix _ _ (Or.inr (by simp))
    · rfl
    · exact hfix _ _ (Or.inl (by simp))
    · exact hfix _ _ (Or.inl (by simp))
  · refine ⟨e,g,0,(A.submatrix e g).toBlocks₂₁,?_,Or.inl rfl⟩
    ext (u|u) (v|v)
    · exact hfix _ _ (Or.inl (by simp))
    · exact hfix _ _ (Or.inl (by simp))
    · rfl
    · exact hfix _ _ (Or.inr (by simp))
  · rename_i x y
    exact False.elim (internal_square (fun i => e (Sum.inr i)) (fun j => g (Sum.inr j))
      (e.injective.comp Sum.inr_injective) (g.injective.comp Sum.inr_injective)
      (fun u v => hblock (Sum.inr u) (Sum.inr v)) x y hij hzero hoff hr hs)

end SparseDet
