module

public import SparseDet.Base
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Clearing a denominator in an inverse and in a one-line extension. -/

@[expose] public section

open Finset Matrix SparseComponent SparseComponent.TotalOnes
namespace SparseDet

/-- The inverse of the matrix is integral after multiplication by 6. -/
def Clears {ι : Type} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℤ) : Prop :=
  ∃ X : Matrix ι ι ℤ, B * X = (6:ℤ) • (1 : Matrix ι ι ℤ)

/-- A right inverse up to a nonzero scalar is also a left inverse up to
that scalar. Cancellation here takes place over the integers. -/
theorem clear_reverse {ι : Type} [Fintype ι] [DecidableEq ι]
    (B X : Matrix ι ι ℤ) (h : B * X = (6 : ℤ) • (1 : Matrix ι ι ℤ)) :
    X * B = (6 : ℤ) • (1 : Matrix ι ι ℤ) := by
  have hn : B.det ≠ 0 := by
    have hd := congrArg det h
    rw [det_mul, det_smul, det_one, mul_one] at hd
    intro hz
    rw [hz, zero_mul] at hd
    exact (pow_ne_zero _ (by decide : (6 : ℤ) ≠ 0)) hd.symm
  have he : B * (X * B) = B * ((6 : ℤ) • (1 : Matrix ι ι ℤ)) := by
    rw [← Matrix.mul_assoc, h, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  have hm := congrArg (fun D => B.adjugate * D) he
  rw [← Matrix.mul_assoc B.adjugate B, ← Matrix.mul_assoc B.adjugate B, adjugate_mul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.one_mul, Matrix.one_mul] at hm
  ext i j
  have hj := congrArg (fun D : Matrix ι ι ℤ => D i j) hm
  exact mul_left_cancel₀ hn hj

theorem clear_transpose {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (h : Clears A.transpose) : Clears A := by
  obtain ⟨X, hX⟩ := h
  refine ⟨X.transpose, ?_⟩
  have he := congrArg Matrix.transpose (clear_reverse _ _ hX)
  rwa [transpose_mul, transpose_transpose, transpose_smul, transpose_one] at he

/-- Solve all equations off the deleted row while prescribing one
coordinate, with a common multiplier of 6. -/
theorem clear_lift {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (i j : Fin (n+1)) (h : Clears (laplaceMinor A i j))
    (d : ℤ) (c : Fin (n+1) → ℤ) :
    ∃ z : Fin (n+1) → ℤ, z j = 6 * d ∧
      ∀ u, u ≠ i → (A *ᵥ z) u = 6 * c u := by
  obtain ⟨X,hX⟩ := h
  let w (a : Fin n) := c (i.succAbove a) - A (i.succAbove a) j * d
  let y := X *ᵥ w
  let z : Fin (n+1) → ℤ := Fin.insertNth (α := fun _ => ℤ) j (6 * d) y
  have hz : z j = 6 * d := Fin.insertNth_apply_same _ _ _
  have hy (b : Fin n) : z (j.succAbove b) = y b := Fin.insertNth_apply_succAbove _ _ _ _
  have he : (laplaceMinor A i j) *ᵥ y = (6 : ℤ) • w := by
    unfold y
    rw [mulVec_mulVec, hX, smul_mulVec, one_mulVec]
  refine ⟨z, hz, ?_⟩
  intro u hu
  obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hu
  rw [mulVec_apply_eq_sum, Fin.sum_univ_succAbove _ j, hz]
  simp_rw [hy]
  have ha : (∑ b, A (i.succAbove a) (j.succAbove b) * y b) = 6 * w a :=
    congrFun he a
  rw [ha]
  unfold w
  ring

theorem clear_border {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (i j : Fin (n+1)) (h : Clears (laplaceMinor A i j)) :
    (laplaceMinor A i j).det ∣ 6 * A.det := by
  obtain ⟨z, hj, hz⟩ := clear_lift A i j h 1 (fun _ => 0)
  have he : (A.adjugate *ᵥ A *ᵥ z) j = A.det * z j := by
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul]
  rw [mulVec_apply_eq_sum, sum_eq_single i (fun u _ hu => by rw [hz u hu, mul_zero, mul_zero])
    (by simp), adjugate_fin_succ_eq_det_submatrix, hj, mul_one, mul_comm A.det] at he
  refine ⟨(-1) ^ ((i : ℕ)+(j : ℕ)) * (A *ᵥ z) i, ?_⟩
  rw [← he, laplaceMinor]
  ring

theorem clear_unit {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (i j : Fin (n+1)) (hij : A i j = 1) (hz : ∀ v, v ≠ j → A i v = 0)
    (h : Clears (laplaceMinor A i j)) : Clears A := by
  have hs (c : Fin (n+1) → ℤ) : ∃ z : Fin (n+1) → ℤ, ∀ u, (A *ᵥ z) u = 6 * c u := by
    obtain ⟨z, hj, ho⟩ := clear_lift A i j h (c i) c
    refine ⟨z, ?_⟩
    intro u
    by_cases hu : u = i
    · subst u
      rw [mulVec_apply_eq_sum, sum_eq_single j (fun v _ hv => by rw [hz v hv, zero_mul])
        (by simp), hij, one_mul, hj]
    · exact ho u hu
  let E : Matrix (Fin (n+1)) (Fin (n+1)) ℤ := 1
  choose z he using (fun l => hs (fun u => E u l))
  refine ⟨Matrix.of (fun u l => z l u), ?_⟩
  ext u l
  exact he l u

end SparseDet
