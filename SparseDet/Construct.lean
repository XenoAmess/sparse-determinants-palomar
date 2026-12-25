module
public import SparseDet.Base
import Mathlib.Tactic.FinCases

/-! Direct sums and exact witnesses for the sparse determinant problem. -/

@[expose] public section
open Finset Matrix SparseComponent SparseComponent.TotalOnes
namespace SparseDet

/-- A binary matrix of order n with *exactly* n + k ones and absolute determinant d. -/
def Realizes (n k : ℕ) (d : ℤ) : Prop :=
  ∃ A : Matrix (Fin n) (Fin n) ℤ, Binary A ∧ edgeCount A = (n : ℤ) + k ∧ |A.det| = d

theorem pad (n : ℕ) : Realizes n 0 1 := by
  refine ⟨1, ?_, ?_, by simp⟩
  · intro i j
    rw [Matrix.one_apply]
    split <;> simp
  · have hh (i j : Fin n) : (1 : Matrix (Fin n) (Fin n) ℤ) i j = if i = j then 1 else 0 := Matrix.one_apply
    simp [edgeCount, rowDegree, hh]

theorem Realizes.add {n m k l : ℕ} {d e : ℤ} (h : Realizes n k d) (g : Realizes m l e) :
    Realizes (n+m) (k+l) (d*e) := by
  obtain ⟨A, hA, heA, hdA⟩ := h
  obtain ⟨B, hB, heB, hdB⟩ := g
  let C := fromBlocks A 0 0 B
  let f : Fin n ⊕ Fin m ≃ Fin (n+m) := finSumFinEquiv
  have hC : Binary C := by
    rintro (i|i) (j|j)
    · exact hA i j
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact hB i j
  refine ⟨reindex f f C, fun i j => hC (f.symm i) (f.symm j), ?_, ?_⟩
  · have hsum : edgeCount (reindex f f C) = edgeCount C := by
      unfold edgeCount rowDegree
      simp only [reindex_apply, submatrix_apply, Equiv.sum_comp]
      exact Equiv.sum_comp f.symm (fun i => ∑ j, C i j)
    have hc : edgeCount C = edgeCount A + edgeCount B := by
      simp [edgeCount, rowDegree, C, Fintype.sum_sum_type]
    rw [hsum, hc, heA, heB]
    omega
  · rw [det_reindex_self]
    simp only [C, det_fromBlocks_zero₂₁, abs_mul, hdA, hdB]

theorem Realizes.repeat {n k : ℕ} {d : ℤ} (h : Realizes n k d) (a : ℕ) :
    Realizes (n*a) (k*a) (d^a) := by
  induction a with
  | zero => simpa using pad 0
  | succ a ih =>
    rw [Nat.mul_succ, Nat.mul_succ, pow_succ]
    exact ih.add h

def triangle : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1,1,0; 0,1,1; 1,0,1]
def theta : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0,1,1,1; 1,1,0,0; 1,0,1,0; 1,0,0,1]

theorem triangle_data : Binary triangle ∧ edgeCount triangle = 6 ∧ |triangle.det| = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · simp [edgeCount, rowDegree, Fin.sum_univ_succ, triangle]
  · rw [det_fin_three]
    decide

theorem triangle_realizes : Realizes 3 3 2 := ⟨triangle, triangle_data⟩

theorem theta_data : Binary theta ∧ edgeCount theta = 9 ∧ |theta.det| = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · simp [edgeCount, rowDegree, Fin.sum_univ_succ, theta]
  · rw [det_succ_row theta 0, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty]
    simp only [det_fin_three]
    decide

theorem theta_realizes : Realizes 4 5 3 := ⟨theta, theta_data⟩

theorem construct (a b n : ℕ) (h : 3*a+4*b ≤ n) :
    Realizes n (3*a+5*b) (2^a*3^b) := by
  have g := ((triangle_realizes.repeat a).add (theta_realizes.repeat b)).add
    (pad (n - (3*a+4*b)))
  rwa [Nat.add_sub_of_le h, add_zero, mul_one] at g

end SparseDet
