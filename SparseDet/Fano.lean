module

public import SparseDet.Construct
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FinCases

/-! The Fano matrix and arbitrary direct sums of the three blocks. -/

@[expose] public section

open Finset Matrix SparseComponent SparseComponent.TotalOnes
namespace SparseDet

/-- The seven translates of the difference set {0,1,3} modulo seven. -/
def fano : Matrix (Fin 7) (Fin 7) ℤ :=
  of fun i j => ![1,1,0,1,0,0,0] (j-i)

theorem fano_binary : Binary fano := by
  intro i j
  change ![1,1,0,1,0,0,0] (j-i) = (0 : ℤ) ∨ ![1,1,0,1,0,0,0] (j-i) = (1 : ℤ)
  generalize j-i = k
  fin_cases k <;> decide

theorem fano_gram (i j : Fin 7) : gram fano i j = if i = j then 3 else 1 := by
  simp only [gram, Fin.sum_univ_succ, univ_eq_empty, sum_empty]
  fin_cases i <;> fin_cases j <;> decide

/-- Factor 2 out of each row of the Gram matrix, then evaluate the
remaining rank-one perturbation of the identity over the rationals. -/
theorem plane_det (D : Matrix (Fin 7) (Fin 7) ℤ)
    (hgD : ∀ i j, gram D i j = if i = j then 3 else 1) : |D.det| = 24 := by
  let B := D.map (fun z => (z : ℚ))
  let u : Fin 7 → ℚ := fun _ => 1
  let v : Fin 7 → ℚ := fun _ => 1/2
  have hg : B * B.transpose = (2 : ℚ) •
      (1 + replicateCol Unit u * replicateRow Unit v) := by
    ext i j
    have h : (B * B.transpose) i j = (gram D i j : ℚ) := by
      simp [B, gram, Matrix.mul_apply]
    rw [h, hgD]
    by_cases hij : i = j <;>
      norm_num [smul_apply, one_apply, Matrix.mul_apply, u, v, hij]
  have hp : (D.det : ℚ)^2 = 576 := by
    have hd := congrArg det hg
    rw [det_mul, det_transpose, det_smul, det_one_add_replicateCol_mul_replicateRow] at hd
    rw [Int.cast_det, pow_two]
    norm_num [B, dotProduct, u, v] at hd
    exact hd
  have hs : D.det ^ 2 = 576 := by exact_mod_cast hp
  have hsq : |D.det| ^ 2 = 576 := by rw [sq_abs, hs]
  have aux (x : ℤ) (hx : |x|^2 = 576) : |x| = 24 := by
    nlinarith only [abs_nonneg x, hx]
  exact aux _ hsq

theorem fano_det : |fano.det| = 24 := plane_det fano fano_gram

theorem fano_realizes : Realizes 7 14 24 := by
  refine ⟨fano, fano_binary, ?_, fano_det⟩
  have hr (i : Fin 7) : rowDegree fano i = 3 := by
    rw [← gram_diagonal fano fano_binary, fano_gram]
    simp
  norm_num [edgeCount, hr]

theorem construct_all (a b f n : ℕ) (h : 3*a + 4*b + 7*f ≤ n) :
    Realizes n (3*a + 5*b + 14*f) (2^a * 3^b * 24^f) := by
  have g := (construct a b (n - 7*f) (by omega)).add (fano_realizes.repeat f)
  rwa [Nat.sub_add_cancel (show 7*f ≤ n by omega)] at g

end SparseDet
