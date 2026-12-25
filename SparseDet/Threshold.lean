module
public import SparseDet.Partition
public import SparseDet.Products
public import SparseDet.Fano
public import SparseDet.Theta
public import SparseDet.FiveStar
public import SparseDet.FiveData

/-! Exact first order of attainment. -/
@[expose] public section
open Finset Matrix SparseComponent SparseComponent.TotalOnes
namespace SparseDet

def Attains (n k : ℕ) : Prop :=
  ∃ A : Matrix (Fin n) (Fin n) ℤ, Binary A ∧ edgeCount A ≤ (n:ℤ)+k ∧ |A.det| = best k

theorem attain_iff_blocks (n k : ℕ) (hk : Efficient k) :
    Attains n k ↔ ∃ a b f : ℕ, 3*a+4*b+7*f ≤ n ∧ 3*a+5*b+14*f = k ∧ b+f ≤ 2 := by
  constructor
  · rintro ⟨A, hb, he, ha⟩
    have t : Tight A k := ⟨hb, efficient_cost hb hk he ha, ha, hk⟩
    obtain ⟨a,b,f,hn,hc,hd⟩ := tight_counts t
    exact ⟨a,b,f,hn,hc,(product_iff a b f).mp (by rwa [hc])⟩
  · rintro ⟨a,b,f,hn,rfl,hc⟩
    obtain ⟨A,hb,he,ha⟩ := construct_all a b f n hn
    exact ⟨A,hb,he.le,ha.trans ((product_iff a b f).mpr hc)⟩

def threes (k : ℕ) : ℕ := (2*k)%3

def threshold (k : ℕ) : ℕ :=
  if k ≤ 2 then 0 else if k = 4 then 3 else if k = 7 then 5 else
    k - threes k - 6 * min (threes k) ((k - 5 * threes k)/9)

theorem threshold_efficient (n k : ℕ) (hk : Efficient k) :
    Attains n k ↔ threshold k ≤ n := by
  rw [attain_iff_blocks n k hk]
  unfold Efficient at hk
  rw [threshold, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  unfold threes
  constructor
  · rintro ⟨a,b,f,hn,hcost,hb⟩
    have ht : 2*k%3 = b+f := by
      rw [show 2*k = b+f+3*(2*a+3*b+9*f) by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [ht]
    omega
  · intro hn
    let t := (2*k)%3
    let f := min t ((k-5*t)/9)
    have hb : 5*t ≤ k := by
      unfold t
      omega
    refine ⟨(k-5*t)/3-3*f,t-f,f,?_⟩
    unfold f t at *
    omega

/-- The smallest order realizing four at excess seven. -/
theorem seven_realizes : Realizes 5 7 4 :=
  ⟨starFive, starFive_data.1, starFive_data.2.1, five_values.1⟩

end SparseDet
