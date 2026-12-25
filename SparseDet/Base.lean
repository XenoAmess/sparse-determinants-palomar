module
public import SparseComponent.TotalOnes.LaplacePeeling
@[expose] public section
open Finset Matrix SparseComponent SparseComponent.TotalOnes
namespace SparseDet

def best (k : ℕ) : ℤ :=
  if k % 3 = 2 ∧ 5 ≤ k then 3 * 2 ^ ((k - 5) / 3)
  else if k % 3 = 1 ∧ 10 ≤ k then 9 * 2 ^ ((k - 10) / 3)
  else 2 ^ (k / 3)

def BoundAt (n : ℕ) : Prop :=
  ∀ (A : Matrix (Fin n) (Fin n) ℤ), Binary A →
    ∀ k : ℕ, edgeCount A ≤ (n : ℤ) + k → |A.det| ≤ best k

end SparseDet
