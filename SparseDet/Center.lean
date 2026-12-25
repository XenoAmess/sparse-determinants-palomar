module

public import SparseDet.Strict
public import SparseDet.Neighbor
public import SparseDet.Cycle

/-! Propagation of three consecutive degree-two lines at equality. -/

@[expose] public section
open Finset Matrix SparseComponent SparseComponent.TotalOnes

namespace SparseDet
variable {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}

/-- If a degree-two row meets two degree-two columns, the opposite row
at either column also has degree two. Otherwise the two cofactor terms
consume at least three and four units of excess, giving a strict loss. -/
theorem center_step (t : Tight A k) (hd : ∀ i, 2 ≤ rowDegree A i)
    (i j : Fin n) (hi : Center A i) (hij : A i j = 1) : Center A.transpose j := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    obtain ⟨hdeg, hn⟩ := hi
    have hj := hn j hij
    refine ⟨hj, ?_⟩
    intro u huj
    change A u j = 1 at huj
    change rowDegree A u = 2
    by_cases hui : u = i
    · exact hui ▸ hdeg
    obtain ⟨v, hvj, hiv⟩ := second_neighbor A t.bin i j hdeg hij
    have hv := hn v hiv
    obtain ⟨w, hwi, hwv⟩ := second_neighbor A.transpose t.tr.bin v i hv hiv
    have huv : A u v = 0 :=
      (t.bin u v).resolve_right (no_square_two t i u j v hui hvj hdeg hij hiv huj)
    have hwj : A w j = 0 :=
      (t.bin w j).resolve_right (no_square_two t i w v j hwi hvj.symm hdeg hiv hij hwv)
    by_contra hu
    have ih : ∀ l < m + 1, BoundAt l := fun l _ => upper l
    have h₁ := forced_branch A t.bin ih i v w j hwi hvj.symm hdeg hv hiv hij hwv k 3
      t.cost.le (by have := hd w; omega)
    have h₂ := forced_branch A t.bin ih i j u v hui hvj hdeg hj hij hiv huj k 4
      t.cost.le (by have := hd u; omega)
    have h := (pair_expansion A t.bin i j v hdeg hvj hij hiv).trans (add_le_add h₁ h₂)
    rw [t.eq] at h
    exact (best_strict_four t.eff).not_ge h

/-- The centre property agrees on both ends of every support edge.
Connectedness now makes every line have degree two. -/
theorem center_degrees (t : Tight A k) (h : Joined A)
    (hd : ∀ i, 2 ≤ rowDegree A i) (hc : ∀ j, 2 ≤ columnDegree A j)
    (i : Fin n) (hi : Center A i) :
    (∀ u, rowDegree A u = 2) ∧ ∀ j, columnDegree A j = 2 := by
  have same := h (Center A) (Center A.transpose) (fun u j e =>
    ⟨fun hu => center_step t hd u j hu e, fun hj => center_step t.tr hc j u hj e⟩)
  have hcol (j : Fin n) := (same i j).mp hi
  exact ⟨fun u => ((same u i).mpr (hcol i)).1, fun j => (hcol j).1⟩

/-- The only connected tight support containing three consecutive
degree-two lines is the six-cycle. -/
theorem center_eq (t : Tight A k) (h : Joined A)
    (hd : ∀ i, 2 ≤ rowDegree A i) (hc : ∀ j, 2 ≤ columnDegree A j)
    (i : Fin n) (hi : Center A i) : n = 3 ∧ k = 3 := by
  obtain ⟨hr, hs⟩ := center_degrees t h hd hc i hi
  exact cycle_eq t h hr hs

end SparseDet
