module

public import SparseDet.RigidBase
public import SparseDet.Strict

/-! Balanced colour classes and connectedness under the removal of a degree-two pair. -/

@[expose] public section

open Finset Matrix SparseComponent SparseComponent.TotalOnes
namespace SparseDet

/-- The two sides of each colour class of a nonsingular support have equal size.
A nonzero determinant term supplies the required bijection. -/
theorem support_balance {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : Binary A)
    (hne : A.det ≠ 0) (r c : Fin n → ℕ)
    (h : ∀ i j, A i j = 1 → r i = c j) : ∑ i, r i = ∑ j, c j := by
  rw [det_apply] at hne
  obtain ⟨σ, _, hσ⟩ := exists_ne_zero_of_sum_ne_zero hne
  rw [← Equiv.sum_comp σ r]
  apply sum_congr rfl
  intro j _
  apply h
  apply (hA (σ j) j).resolve_left
  intro hzero
  have hp : ∏ z, A (σ z) z = 0 := prod_eq_zero (mem_univ j) hzero
  rw [hp, smul_zero] at hσ
  exact hσ rfl

/-- If both first cofactors are nonsingular, deleting the two adjacent
degree-two lines keeps the support connected. -/
theorem joined_minor {n : ℕ} {A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ}
    (hA : Binary A) (h : Joined A) (i j u v : Fin (n+1))
    (hui : u ≠ i) (hvj : v ≠ j) (hi : rowDegree A i = 2) (hj : columnDegree A j = 2)
    (hij : A i j = 1) (hiv : A i v = 1) (huj : A u j = 1)
    (h1 : (laplaceMinor A i j).det ≠ 0) (h2 : (laplaceMinor A i v).det ≠ 0) :
    Joined (laplaceMinor A i j) := by
  classical
  intro r c hc
  obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hui
  let R : Fin (n+1) → Prop := Fin.insertNth (α := fun _ => Prop) i (r a) r
  let C : Fin (n+1) → Prop := Fin.insertNth (α := fun _ => Prop) j (r a) c
  have hR (x : Fin n) : R (i.succAbove x) = r x := Fin.insertNth_apply_succAbove ..
  have hC (y : Fin n) : C (j.succAbove y) = c y := Fin.insertNth_apply_succAbove ..
  have huv (x y : Fin (n+1)) (hx : x ≠ i) (he : A x y = 1) : R x ↔ C y := by
    by_cases hy : y = j
    · subst y
      have hxu : x = u := by
        by_contra hxu
        have hz : A x j = 0 :=
          two_neighbors_only A.transpose (binary_transpose A hA) j i u hj hui hij huj x hx hxu
        omega
      rw [hxu, ← ha, hR]
      simp [C]
    · obtain ⟨p, rfl⟩ := Fin.exists_succAbove_eq hx
      obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hy
      rw [hR, hC]
      exact hc p q he
  let w := fun p : Prop => if p then (1 : ℕ) else 0
  have balance (z : Fin (n+1)) (hz : (laplaceMinor A i z).det ≠ 0) :
      ∑ y, w (C y) = w (C z) + ∑ x, w (R (i.succAbove x)) := by
    rw [Fin.sum_univ_succAbove (fun y => w (C y)) z]
    congr 1
    symm
    apply support_balance (laplaceMinor_binary A hA i z) hz
    intro p q he
    exact congrArg w (propext (huv _ _ (Fin.succAbove_ne i p) he))
  have hcol : C j ↔ C v := by
    have hnum : w (C j) = w (C v) :=
      Nat.add_right_cancel ((balance j h1).symm.trans (balance v h2))
    by_cases hj' : C j <;> by_cases hv' : C v <;> simp [w, hj', hv'] at hnum ⊢
  have hfull : ∀ x y, A x y = 1 → (R x ↔ C y) := by
    intro x y he
    by_cases hx : x = i
    · subst x
      have hij' : R i ↔ C j := by simp [R, C]
      by_cases hy : y = j
      · exact hy.symm ▸ hij'
      by_cases hyv : y = v
      · exact hyv.symm ▸ hij'.trans hcol
      have hz := two_neighbors_only A hA i j v hi hvj hij hiv y hy hyv
      omega
    · exact huv x y hx he
  intro p q
  simpa only [hR, hC] using h R C hfull (i.succAbove p) (j.succAbove q)

/-- At a strict budget increase, any unit line would be isolated. -/
theorem joined_min {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (t : Tight A k) (h : Joined A) (i : Fin n) : 2 ≤ rowDegree A i := by
  by_contra hlt
  have hp := rowDegree_pos_of_det_ne_zero A t.bin t.ne i
  have hi : rowDegree A i = 1 := by omega
  obtain ⟨j, hij, hz⟩ := rowDegree_one_support A t.bin i hi
  have hj := t.unit i j hi hij
  obtain ⟨p, _, hc⟩ := rowDegree_one_support A.transpose t.tr.bin j hj
  have hip : i = p := by
    by_contra hne
    have hzero : A i j = 0 := hc i hne
    omega
  subst p
  have hlabel (x y) (he : A x y = 1) : x = i ↔ y = j := by
    constructor
    · rintro rfl
      by_contra hny
      have := hz y hny
      omega
    · intro hy; subst y
      by_contra hnx
      have hzero : A x j = 0 := hc x hnx
      omega
  have hrow (x : Fin n) : rowDegree A x = 1 := by
    have hxi := (h (fun x => x = i) (fun y => y = j) hlabel x j).mpr rfl
    rw [hxi, hi]
  have hcost := t.cost
  simp [edgeCount, hrow] at hcost
  have he := t.eff
  unfold Efficient at he
  omega

end SparseDet
