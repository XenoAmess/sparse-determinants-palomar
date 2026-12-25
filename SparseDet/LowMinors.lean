module

public import SparseDet.Base

/-! Literal minors and cancellation for zero-one matrices. -/

@[expose] public section
open Finset Matrix SparseComponent SparseComponent.TotalOnes

namespace SparseDet
variable {n : ℕ}

/-- Count the two deleted lines with their intersection counted just once. -/
theorem general_edgeCount_minor (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (i j : Fin (n+1)) :
    edgeCount (laplaceMinor A i j) =
      edgeCount A - rowDegree A i - columnDegree A j + A i j := by
  have hrow (a : Fin n) : rowDegree A (i.succAbove a) =
      A (i.succAbove a) j + rowDegree (laplaceMinor A i j) a :=
    Fin.sum_univ_succAbove (fun b => A (i.succAbove a) b) j
  have htotal := Fin.sum_univ_succAbove (rowDegree A) i
  simp_rw [hrow] at htotal
  rw [sum_add_distrib] at htotal
  have hcol := Fin.sum_univ_succAbove (fun a => A a j) i
  unfold edgeCount columnDegree
  omega

/-- Subtracting two rows leaves exactly their symmetric difference as the
nonzero support of the changed row.  Its cofactor matrices are unchanged. -/
theorem det_row_difference_le (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (hA : Binary A) (i u : Fin (n+1)) (hne : i ≠ u)
    (b : ℤ) (hb : ∀ j, |(laplaceMinor A i j).det| ≤ b) :
    |A.det| ≤ (rowDegree A i + rowDegree A u - 2 * gram A i u) * b := by
  let B := A.updateRow i (A i + (-1 : ℤ) • A u)
  have hd : B.det = A.det := A.det_updateRow_add_smul_self hne (-1)
  have hm (j : Fin (n+1)) : B.submatrix i.succAbove j.succAbove =
      laplaceMinor A i j := by
    ext a c
    simp only [B, laplaceMinor, submatrix_apply, updateRow_ne (Fin.succAbove_ne i a)]
  have hs : ∑ j, |B i j| = rowDegree A i + rowDegree A u - 2 * gram A i u := by
    unfold rowDegree gram
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    simp only [B, updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases hA i j with hij | hij <;> rcases hA u j with huj | huj <;> norm_num [hij,huj]
  rw [← hd, Matrix.det_succ_row B i, ← hs, sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  rw [hm, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact mul_le_mul_of_nonneg_left (hb j) (abs_nonneg _)

end SparseDet
