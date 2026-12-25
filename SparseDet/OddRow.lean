module

public import SparseDet.Upper
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! A removable entry in a matrix with one exceptional row. -/

@[expose] public section

open Finset Matrix SparseComponent SparseComponent.TotalOnes
namespace SparseDet
variable {n : ℕ}

/-- Subtract one in a single position. -/
def eraseOne (A : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) : Matrix (Fin n) (Fin n) ℤ :=
  A.updateRow i (A i - Pi.single j 1)

theorem eraseOne_apply (A : Matrix (Fin n) (Fin n) ℤ) (i j u v : Fin n) :
    eraseOne A i j u v = A u v - (if u = i then (if v = j then 1 else 0) else 0) := by
  by_cases h : u = i
  · subst u
    simp only [eraseOne, updateRow_self, Pi.sub_apply, Pi.single_apply, ite_true]
  · simp only [eraseOne, updateRow_ne h, ite_eq_right h, sub_zero]

theorem eraseOne_binary (A : Matrix (Fin n) (Fin n) ℤ) (hA : Binary A) (i j : Fin n)
    (h : A i j = 1) : Binary (eraseOne A i j) := by
  intro u v
  rw [eraseOne_apply]
  split_ifs with hu hv
  · subst u v
    exact Or.inl (by rw [h, sub_self])
  · simpa only [sub_zero] using hA u v
  · simpa only [sub_zero] using hA u v

theorem eraseOne_cost (A : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    edgeCount (eraseOne A i j) = edgeCount A - 1 := by
  unfold edgeCount rowDegree
  simp only [eraseOne_apply, sum_sub_distrib]
  congr 1
  rw [sum_eq_single i (fun u _ hu => by simp [hu]) (by simp)]
  simp

theorem eraseOne_det_sub (A : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    (eraseOne A i j).det = A.det - A.adjugate j i := by
  rw [eq_sub_iff_add_eq, eraseOne, adjugate_apply, ← det_updateRow_add,
    sub_add_cancel, updateRow_eq_self]

theorem eraseOne_det (A : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n)
    (h : A.adjugate j i = 0) : (eraseOne A i j).det = A.det := by
  rw [eraseOne_det_sub, h, sub_zero]

/-- Taking signs preserves a homogeneous two-term equation with both
coefficients equal to one. -/
theorem pair_sign (A : Matrix (Fin n) (Fin n) ℤ) (hA : Binary A) (i : Fin n)
    (hi : rowDegree A i = 2) (y : Fin n → ℤ) (hy : ∑ j, A i j * y j = 0) :
    ∑ j, A i j * (y j).sign = 0 := by
  obtain ⟨j, _, hj⟩ := exists_ne_zero_of_sum_ne_zero
    (show (∑ j, A i j) ≠ 0 from (show rowDegree A i ≠ 0 by omega))
  have hij := (hA i j).resolve_left hj
  obtain ⟨v, hvj, hiv⟩ := second_neighbor A hA i j hi hij
  have he (f : Fin n → ℤ) : ∑ l, A i l * f l = f j + f v := by
    rw [← sum_subset (subset_univ ({j,v} : Finset _)) ?_, sum_pair hvj.symm, hij, hiv,
      one_mul, one_mul]
    intro l _ hl
    simp only [mem_insert, mem_singleton, not_or] at hl
    rw [two_neighbors_only A hA i j v hi hvj hij hiv l hl.1 hl.2, zero_mul]
  rw [he] at hy
  rw [he (fun j => (y j).sign), show y j = -y v by omega, Int.sign_neg, neg_add_cancel]

/-- If only row r may have degree different from two and deleting
any one in r cannot improve the absolute determinant, then either its
degree divides the determinant or one of its ones has zero cofactor. -/
theorem exceptional_row_zero (A : Matrix (Fin n) (Fin n) ℤ) (hA : Binary A) (r : Fin n)
    (ho : ∀ i, i ≠ r → rowDegree A i = 2)
    (hc : ∀ j, A r j = 1 → |(eraseOne A r j).det| ≤ |A.det|)
    (hdiv : ¬ rowDegree A r ∣ A.det) :
    ∃ j, A r j = 1 ∧ A.adjugate j r = 0 := by
  by_contra h
  have hd : A.det ≠ 0 := fun he => hdiv (he.symm ▸ dvd_zero _)
  let y := fun j => A.adjugate j r
  let z := fun j => (y j).sign
  have hz (j : Fin n) (hj : A r j = 1) : z j = A.det.sign := by
    have hy : y j ≠ 0 := fun he => h ⟨j, hj, he⟩
    have hb := hc j hj
    rw [eraseOne_det_sub, abs_le] at hb
    change -|A.det| ≤ A.det - y j ∧ A.det - y j ≤ |A.det| at hb
    unfold z
    rcases lt_or_gt_of_ne hd with hs | hs
    · rw [abs_of_neg hs] at hb
      rw [Int.sign_eq_neg_one_of_neg hs, Int.sign_eq_neg_one_of_neg (by omega : y j < 0)]
    · rw [abs_of_pos hs] at hb
      rw [Int.sign_eq_one_of_pos hs, Int.sign_eq_one_of_pos (by omega : 0 < y j)]
  have hother (i : Fin n) (hi : i ≠ r) : (A *ᵥ z) i = 0 := by
    apply pair_sign A hA i (ho i hi) y
    change (A * A.adjugate) i r = 0
    rw [mul_adjugate]
    change A.det * (1 : Matrix (Fin n) (Fin n) ℤ) i r = 0
    rw [Matrix.one_apply, ite_eq_right hi, mul_zero]
  have hsum : (A *ᵥ z) r = rowDegree A r * A.det.sign := by
    change ∑ j, A r j * z j = (∑ j, A r j) * A.det.sign
    rw [sum_mul]
    apply sum_congr rfl
    intro j _
    rcases hA r j with hj | hj
    · rw [hj, zero_mul, zero_mul]
    · rw [hz j hj]
  obtain ⟨j, _, hj⟩ := exists_ne_zero_of_sum_ne_zero
    (show (∑ j, A r j) ≠ 0 from (rowDegree_pos_of_det_ne_zero A hA hd r).ne')
  have hsign := hz j ((hA r j).resolve_left hj)
  have he : (A.adjugate *ᵥ A *ᵥ z) j = A.det * z j := by
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul]
  change (∑ i, A.adjugate j i * (A *ᵥ z) i) = _ at he
  rw [sum_eq_single r (fun i _ hi => by rw [hother i hi, mul_zero]) (by simp),
    hsum, hsign] at he
  apply hdiv
  refine ⟨A.adjugate j r, ?_⟩
  apply mul_right_cancel₀ (show A.det.sign ≠ 0 from mt Int.sign_eq_zero_iff_zero.mp hd)
  rw [← he]
  ring

/-- With one triple and at most five other rows, a one in the triple
can be deleted without changing the signed determinant of magnitude four. -/
theorem odd_row_erase {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : Binary A)
    (r : Fin n) (hr : rowDegree A r = 3) (ho : ∀ i, i ≠ r → rowDegree A i = 2)
    (hd : |A.det| = 4) (hn : n ≤ 6) :
    ∃ j, A r j = 1 ∧ A.adjugate j r = 0 ∧ Binary (eraseOne A r j) ∧
      edgeCount (eraseOne A r j) = edgeCount A - 1 ∧ (eraseOne A r j).det = A.det := by
  have he : edgeCount A = 2 * (n : ℤ) + 1 := by
    have hh (i : Fin n) : rowDegree A i = 2 + if i = r then 1 else 0 := by
      by_cases hi : i = r
      · subst i
        rw [hr]
        simp
      · rw [ho i hi, ite_eq_right hi, add_zero]
    simp [edgeCount, hh, sum_add_distrib, mul_comm]
  have hc (j : Fin n) (hj : A r j = 1) : |(eraseOne A r j).det| ≤ |A.det| := by
    rw [hd, show (4 : ℤ) = best 6 by decide]
    apply upper n _ (eraseOne_binary A hA r j hj)
    rw [eraseOne_cost, he]
    omega
  have hdiv : ¬ rowDegree A r ∣ A.det := by
    rw [hr]
    rcases abs_choice A.det with h | h <;> omega
  obtain ⟨j, hj, hz⟩ := exceptional_row_zero A hA r ho hc hdiv
  exact ⟨j, hj, hz, eraseOne_binary A hA r j hj, eraseOne_cost A r j, eraseOne_det A r j hz⟩

end SparseDet
