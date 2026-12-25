module

public import SparseDet.Upper

/-! Cancellation on a square uses two units even at a flat part of the bound. -/

@[expose] public section
open Finset Matrix SparseComponent SparseComponent.TotalOnes
namespace SparseDet

variable {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}

def SquareFreeAtTwo (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ i u j v, u ≠ i → v ≠ j → rowDegree A i = 2 →
    A i j = 1 → A i v = 1 → A u j = 1 → A u v = 1 → False

theorem exclude_low_square (hbA : Binary A) (he : edgeCount A ≤ (n:ℤ) + k)
    (hd : best (k-2) < |A.det|) : SquareFreeAtTwo A := by
  intro i u j v hui hvj hi hij hiv huj huv
  let B := A.updateRow u (A u + (-1 : ℤ) • A i)
  have hdet : B.det = A.det := A.det_updateRow_add_smul_self hui (-1)
  have hb : Binary B := by
    intro x y
    by_cases hx : x = u
    · subst x
      simp only [B, updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hy : y = j
      · left; simp [hy, huj, hij]
      by_cases hz : y = v
      · left; simp [hz, huv, hiv]
      simpa [two_neighbors_only A hbA i j v hi hvj hij hiv y hy hz] using hbA u y
    · simpa only [B, updateRow_ne hx] using hbA x y
  have hsum (x : Fin n) :
      rowDegree B x = rowDegree A x - (if x = u then 2 else 0) := by
    by_cases hx : x = u
    · subst x
      simp only [B, rowDegree, updateRow_self, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, neg_one_mul, sum_add_distrib, sum_neg_distrib, ite_true]
      unfold rowDegree at hi
      rw [hi, sub_eq_add_neg]
    · simp [B, rowDegree, hx]
  have hc : edgeCount B = edgeCount A - 2 := by simp [edgeCount, hsum, sum_sub_distrib]
  have h := upper n B hb (k-2) (by omega)
  rw [hdet] at h
  exact hd.not_ge h

theorem SquareFreeAtTwo.permute (h : SquareFreeAtTwo A) (e f : Equiv.Perm (Fin n)) :
    SquareFreeAtTwo (A.submatrix e f) := by
  intro i u j v hui hvj hi hij hiv huj huv
  have hdeg : rowDegree A (e i) = 2 :=
    (Equiv.sum_comp f (fun z => A (e i) z)).symm.trans hi
  exact h (e i) (e u) (f j) (f v) (e.injective.ne hui) (f.injective.ne hvj) hdeg hij hiv huj huv

end SparseDet
