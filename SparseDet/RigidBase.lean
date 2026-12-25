module
public import SparseDet.Upper
@[expose] public section
open Finset Matrix SparseComponent SparseComponent.TotalOnes
namespace SparseDet

def Efficient (k : ℕ) : Prop := k = 3 ∨ k = 5 ∨ k = 6 ∨ 8 ≤ k

/-- A support is connected when a two-colouring constant along edges is constant. -/
def Joined {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ r c : Fin n → Prop, (∀ i j, A i j = 1 → (r i ↔ c j)) → ∀ i j, r i ↔ c j

structure Tight {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) : Prop where
  bin : Binary A
  cost : edgeCount A = (n : ℤ) + k
  eq : |A.det| = best k
  eff : Efficient k

variable {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}

theorem Tight.ne (t : Tight A k) : A.det ≠ 0 := by
  intro h
  have e := t.eq
  rw [h, abs_zero] at e
  exact (best_pos k).ne e

theorem Tight.tr (t : Tight A k) : Tight A.transpose k :=
  ⟨binary_transpose _ t.bin, by rw [edgeCount_transpose, t.cost],
    by rw [det_transpose, t.eq], t.eff⟩

theorem Joined.tr (j : Joined A) : Joined A.transpose := by
  intro r c h a b
  exact (j c r (fun i l e => (h l i e).symm) b a).symm

def HasTwo {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) : Prop :=
  ∃ j, A i j = 1 ∧ columnDegree A j = 2

def Center {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) : Prop :=
  rowDegree A i = 2 ∧ ∀ j, A i j = 1 → columnDegree A j = 2

end SparseDet
