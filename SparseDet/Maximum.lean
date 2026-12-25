module
public import SparseDet.Construct
public import SparseDet.Upper
import Mathlib.Tactic.FinCases

/-! Both an upper budget and a prescribed number of ones. -/

@[expose] public section
open Finset Matrix SparseComponent SparseComponent.TotalOnes
namespace SparseDet
variable {n k : ℕ}

theorem Realizes.padTo {d : ℤ} (h : Realizes n k d) {m : ℕ} (le : n ≤ m) :
    Realizes m k d := by
  have g := h.add (pad (m-n))
  rwa [Nat.add_sub_of_le le, add_zero, mul_one] at g

theorem one_extra : Realizes 2 1 1 := by
  refine ⟨!![1,1; 0,1], ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · simp [edgeCount, rowDegree, Fin.sum_univ_succ]
  · rw [det_fin_two]; decide

theorem two_extra : Realizes 3 2 1 := by
  refine ⟨!![1,1,0; 0,1,1; 0,0,1], ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · simp [edgeCount, rowDegree, Fin.sum_univ_succ]
  · rw [det_fin_three]; decide

theorem four_extra : Realizes 4 4 2 := by
  refine ⟨!![1,1,0,1; 0,1,1,0; 1,0,1,0; 0,0,0,1], ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · simp [edgeCount, rowDegree, Fin.sum_univ_succ]
  · rw [det_succ_row _ 0, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty]
    simp only [det_fin_three]
    decide

theorem attain_exact (h : k ≤ n) (h1 : k = 1 → 2 ≤ n) (h2 : k = 2 → 3 ≤ n) :
    Realizes n k (best k) := by
  by_cases h5 : k % 3 = 2 ∧ 5 ≤ k
  · have g := construct ((k-5)/3) 1 n (by omega)
    rw [show 3*((k-5)/3)+5*1=k by omega, pow_one, mul_comm] at g
    simpa only [best, ite_eq_left h5] using g
  by_cases h10 : k % 3 = 1 ∧ 10 ≤ k
  · have g := construct ((k-10)/3) 2 n (by omega)
    rw [show 3*((k-10)/3)+5*2=k by omega, show (3:ℤ)^2=9 by decide, mul_comm] at g
    simpa only [best, ite_eq_right h5, ite_eq_left h10] using g
  by_cases h3 : k % 3 = 0
  · have g := construct (k/3) 0 n (by omega)
    rw [show 3*(k/3)+5*0=k by omega, pow_zero, mul_one] at g
    simpa only [best, ite_eq_right h5, ite_eq_right h10] using g
  rcases (show k=1 ∨ k=2 ∨ k=4 ∨ k=7 by omega) with rfl | rfl | rfl | rfl
  · exact one_extra.padTo (h1 rfl)
  · exact two_extra.padTo (h2 rfl)
  · exact four_extra.padTo h
  · exact (four_extra.add triangle_realizes).padTo h

theorem attain (h : k ≤ n) :
    ∃ A : Matrix (Fin n) (Fin n) ℤ, Binary A ∧ edgeCount A ≤ (n:ℤ) + k ∧ |A.det| = best k := by
  by_cases h0 : k ≤ 2
  · obtain ⟨A, hb, he, ha⟩ := pad n
    refine ⟨A,hb,by omega,?_⟩
    rw [ha]
    rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl | rfl | rfl <;> decide
  obtain ⟨A,hb,he,ha⟩ := attain_exact h (by omega) (by omega)
  exact ⟨A,hb,he.le,ha⟩

theorem exact_maximum (n k : ℕ) (h : k ≤ n) :
    IsGreatest {d : ℤ | ∃ A : Matrix (Fin n) (Fin n) ℤ,
      Binary A ∧ edgeCount A ≤ (n:ℤ) + k ∧ |A.det| = d} (best k) := by
  refine ⟨attain h, ?_⟩
  rintro d ⟨A, hb, he, rfl⟩
  exact upper n A hb k he

theorem prescribed_maximum (n k : ℕ) (h : k ≤ n) (hn : 3 ≤ n) :
    IsGreatest {d : ℤ | Realizes n k d} (best k) := by
  refine ⟨attain_exact h (by omega) (by omega), ?_⟩
  rintro d ⟨A,hb,he,rfl⟩
  exact upper n A hb k he.le

theorem best_mul (k l : ℕ) : best k * best l ≤ best (k+l) := by
  have g := (attain_exact (show k ≤ k+3 by omega) (by omega) (by omega)).add
    (attain_exact (show l ≤ l+3 by omega) (by omega) (by omega))
  obtain ⟨A,hb,he,ha⟩ := g
  rw [← ha]
  exact upper _ A hb _ he.le

end SparseDet
