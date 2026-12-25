module

public import SparseDet.Partition
public import SparseDet.Products

/-! Recovery of the order, excess and determinant from any block decomposition. -/

@[expose] public section
open Finset Matrix SparseComponent SparseComponent.TotalOnes
namespace SparseDet

variable {n k a b f : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}

theorem abs_det_units (hb : Binary A) (hr : ∀ i, rowDegree A i = 1)
    (hc : ∀ j, columnDegree A j = 1) : |A.det| = 1 := by
  have hg : A * A.transpose = 1 := by
    ext i j
    rw [Matrix.one_apply]
    change gram A i j = _
    by_cases h : i = j
    · subst j
      rw [gram_diagonal A hb, hr, ite_eq_left rfl]
    rw [ite_eq_right h]
    apply sum_eq_zero
    intro c _
    obtain ⟨r, _, hz⟩ := rowDegree_one_support A.transpose (binary_transpose A hb) c (hc c)
    by_cases hri : i = r
    · have hj : A j c = 0 := hz j (by exact fun hjr => h (hri.trans hjr.symm))
      rw [hj,mul_zero]
    · have hi : A i c = 0 := hz i hri
      rw [hi,zero_mul]
  have hs : |A.det|^2 = 1 := by
    have hd := congrArg Matrix.det hg
    rw [Matrix.det_mul, det_transpose, det_one] at hd
    rwa [sq_abs, pow_two]
  nlinarith [abs_nonneg A.det]

theorem reindexed_data {D : Matrix (Fin n) (Fin n) ℤ}
    (eqv : ∃ e f : Equiv.Perm (Fin n), A.submatrix e f = D) (hb : Binary D) :
    Binary A ∧ edgeCount A = edgeCount D ∧ |A.det| = |D.det| := by
  obtain ⟨e,f,rfl⟩ := eqv
  refine ⟨?_, ?_, (abs_det_submatrix_equiv_equiv e f A).symm⟩
  · intro i j
    simpa only [submatrix_apply, Equiv.apply_symm_apply] using hb (e.symm i) (f.symm j)
  · simp only [edgeCount, rowDegree, submatrix_apply, Equiv.sum_comp]
    exact (Equiv.sum_comp e (fun i => ∑ j, A i j)).symm

theorem BlockCounts.sound (h : BlockCounts A a b f) :
    Binary A ∧ 3*a+4*b+7*f ≤ n ∧ edgeCount A = (n : ℤ) + ↑(3*a+5*b+14*f) ∧
      |A.det| = 2^a*3^b*(24:ℤ)^f := by
  induction h with
  | units hb hr hc =>
    exact ⟨hb,by omega,by simp [edgeCount,hr],by simp [abs_det_units hb hr hc]⟩
  | three eqv =>
    obtain ⟨hb,he,hd⟩ := reindexed_data eqv triangle_data.1
    exact ⟨hb,by decide,he.trans triangle_data.2.1,hd.trans triangle_data.2.2⟩
  | four eqv =>
    obtain ⟨hb,he,hd⟩ := reindexed_data eqv theta_data.1
    exact ⟨hb,by decide,he.trans theta_data.2.1,hd.trans theta_data.2.2⟩
  | @seven D hb hp =>
    have hg (i j) := hp.2 i (mem_univ _) j (mem_univ _)
    have hr (i) : rowDegree D i = 3 := by
      rw [← gram_diagonal D hb, hg, ite_eq_left rfl]
    exact ⟨hb,by decide,by norm_num [edgeCount,hr],plane_det D hg⟩
  | @split d m l a b f u v w D B C hB hC e g he ihB ihC =>
    obtain ⟨hb,ho,hc,hd⟩ := ihB
    obtain ⟨hb',ho',hc',hd'⟩ := ihC
    have hn : d = m+l := by
      simpa only [Fintype.card_sum, Fintype.card_fin] using (Fintype.card_congr e).symm
    refine ⟨?_,by omega,?_,?_⟩
    · have hbin : Binary (D.submatrix e g) := by
        rw [he]
        rintro (i|i) (j|j)
        · exact hb i j
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact hb' i j
      intro i j
      simpa only [submatrix_apply, Equiv.apply_symm_apply] using hbin (e.symm i) (g.symm j)
    · have hs : edgeCount (D.submatrix e g) = edgeCount D := by
        simp only [edgeCount, rowDegree, submatrix_apply, Equiv.sum_comp]
        exact Equiv.sum_comp e (fun i => ∑ j, D i j)
      have ht : edgeCount D = edgeCount B + edgeCount C := by
        rw [← hs, he]
        simp [edgeCount, rowDegree, Fintype.sum_sum_type]
      omega
    · rw [← abs_det_submatrix_equiv_equiv e g D, he, det_fromBlocks_zero₂₁,
        abs_mul, hd, hd', pow_add, pow_add, pow_add]
      ring

/-- Both directions of the equality criterion at a positive efficient budget. -/
theorem tight_iff_partition :
    Tight A k ↔ ∃ a b f : ℕ, BlockCounts A a b f ∧
      3*a+5*b+14*f=k ∧ 0 < k ∧ b+f ≤ 2 := by
  constructor
  · intro t
    obtain ⟨a,b,f,h,_,hk,hd⟩ := tight_partition t
    have he := t.eff
    unfold Efficient at he
    exact ⟨a,b,f,h,hk,by omega,(product_iff a b f).mp (by rw [hk,hd])⟩
  · rintro ⟨a,b,f,h,rfl,hp,hf⟩
    obtain ⟨hb,_,hc,hd⟩ := h.sound
    refine ⟨hb,hc,hd.trans ((product_iff a b f).mpr hf),?_⟩
    unfold Efficient
    by_cases h1 : 0 < f
    · omega
    by_cases h2 : 1 < b
    · omega
    by_cases h3 : b = 1
    · by_cases h4 : 0 < a <;> omega
    omega

end SparseDet
