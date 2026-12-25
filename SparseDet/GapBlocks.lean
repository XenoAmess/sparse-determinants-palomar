module

public import SparseDet.PartitionIff
public import SparseDet.GapBorder

/-! A common inverse denominator for direct sums of the extremal blocks. -/

@[expose] public section
open Finset Matrix SparseComponent SparseComponent.TotalOnes
namespace SparseDet

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- A single block is cleared by an integer multiple of its adjugate. -/
theorem clears_of_abs_det_dvd {B : Matrix ι ι ℤ} (hd : |B.det| ∣ (6 : ℤ)) :
    Clears B := by
  obtain ⟨q,hq⟩ := (abs_dvd _ _).mp hd
  refine ⟨q • B.adjugate, ?_⟩
  rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, mul_comm q, ← hq]

/-- The inverse uses the reverse order of the two index maps. -/
theorem Clears.submatrix {B : Matrix ι ι ℤ} (h : Clears B) (e g : κ ≃ ι) :
    Clears (B.submatrix e g) := by
  obtain ⟨X,hx⟩ := h
  refine ⟨X.submatrix g e, ?_⟩
  rw [submatrix_mul_equiv B X e g e, hx]
  change (6 : ℤ) • ((1 : Matrix ι ι ℤ).submatrix e e) = _
  rw [submatrix_one_equiv]

/-- An arbitrary direct sum needs no increase of the common multiplier. -/
theorem Clears.direct_sum {B : Matrix ι ι ℤ} {C : Matrix κ κ ℤ}
    (hb : Clears B) (hc : Clears C) : Clears (fromBlocks B 0 0 C) := by
  obtain ⟨X,hx⟩ := hb
  obtain ⟨Y,hy⟩ := hc
  refine ⟨fromBlocks X 0 0 Y, ?_⟩
  rw [fromBlocks_multiply, ← fromBlocks_one (l := ι) (m := κ), fromBlocks_smul]
  simp only [hx,hy,Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,smul_zero]

theorem BlockCounts.clears {n a b f : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (h : BlockCounts A a b f) : Clears A := by
  induction h with
  | units hb hr hc =>
    apply clears_of_abs_det_dvd
    rw [abs_det_units hb hr hc]
    exact one_dvd _
  | three eqv =>
    apply clears_of_abs_det_dvd
    rw [(reindexed_data eqv triangle_data.1).2.2, triangle_data.2.2]
    decide
  | four eqv =>
    apply clears_of_abs_det_dvd
    rw [(reindexed_data eqv theta_data.1).2.2, theta_data.2.2]
    decide
  | @seven D hb hp =>
    have hg (i j) := hp.2 i (mem_univ _) j (mem_univ _)
    have hr (i) : rowDegree D i = 3 := by
      rw [← gram_diagonal D hb, hg]
      simp
    refine ⟨(3 : ℤ) • D.transpose - Matrix.of (fun _ _ => (1 : ℤ)), ?_⟩
    rw [Matrix.mul_sub, Matrix.mul_smul]
    ext i j
    have he : (D * D.transpose) i j = gram D i j := rfl
    rw [Matrix.sub_apply, Matrix.smul_apply, he, hg, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply, mul_one, smul_eq_mul]
    change 3 * _ - rowDegree D i = _
    rw [hr]
    split <;> decide
  | @split d m l a b f u v w D B C hB hC e g he ihB ihC =>
    have hs := (ihB.direct_sum ihC).submatrix e.symm g.symm
    rw [← he] at hs
    have hm : (D.submatrix e g).submatrix e.symm g.symm = D := by
      ext i j
      simp only [submatrix_apply, Equiv.apply_symm_apply]
    rwa [hm] at hs

end SparseDet
