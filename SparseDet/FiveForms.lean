module

public import SparseDet.SquareFree
import Mathlib.Tactic.FinCases

/-! Three possible terminal supports with five rows and twelve ones. -/
@[expose] public section
open Finset Matrix SparseComponent SparseComponent.TotalOnes
namespace SparseDet

def starFive : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1,1,1,1,0; 1,0,0,0,1; 0,1,0,0,1; 0,0,1,0,1; 0,0,0,1,1]

def crossFive : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1,1,1,0,0; 1,0,0,1,1; 0,1,0,1,0; 0,1,0,0,1; 0,0,1,1,0]

def twinFive : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1,1,1,0,0; 1,1,0,1,0; 1,0,0,0,1; 0,1,0,0,1; 0,0,1,1,0]

/-- One-sided containment of row sets suffices for a nonsingular matrix. -/
theorem five_rows (A D : Matrix (Fin 5) (Fin 5) ℤ) (hne : A.det ≠ 0)
    (f : Equiv.Perm (Fin 5)) (h : ∀ i, ∃ u, (fun j => A i (f j)) = D u) :
    ∃ e g : Equiv.Perm (Fin 5), A.submatrix e g = D := by
  choose p hp using h
  have hinj : Function.Injective p := by
    intro i j hij
    by_contra ne
    apply hne
    apply det_zero_of_row_eq ne
    funext v
    obtain ⟨w, rfl⟩ := f.surjective v
    exact congrFun ((hp i).trans (hij ▸ (hp j).symm)) w
  let e := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hinj)
  refine ⟨e.symm, f, ?_⟩
  ext i j
  have hx := congrFun (hp (e.symm i)) j
  change A _ _ = D (e (e.symm i)) j at hx
  rwa [Equiv.apply_symm_apply] at hx

end SparseDet
