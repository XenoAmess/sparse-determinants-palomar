module

public import SparseDet.Maximum

@[expose] public section
open Matrix SparseComponent SparseComponent.TotalOnes
namespace SparseDet

/-- Three factors of three can be replaced at the same cost by five
factors of two, with a strict gain. With at most two, the cost determines
the corresponding branch of the envelope. -/
private theorem two_three_iff (a b : ℕ) :
    (2:ℤ)^a * 3^b = best (3*a + 5*b) ↔ b ≤ 2 := by
  constructor
  · intro he
    by_contra h
    obtain ⟨A, hb, hc, ha⟩ := construct (a+5) (b-3) _ le_rfl
    have hu := upper _ A hb _ hc.le
    rw [ha, show 3*(a+5) + 5*(b-3) = 3*a + 5*b by omega, ← he] at hu
    have gain : (2:ℤ)^a * 3^(b-3) * 27 < 2^a * 3^(b-3) * 32 :=
      mul_lt_mul_of_pos_left (by decide) (by positivity)
    apply gain.not_ge
    calc
      _ = (2:ℤ)^(a+5) * 3^(b-3) := by rw [pow_add]; ring
      _ ≤ (2:ℤ)^a * 3^b := hu
      _ = (2:ℤ)^a * 3^(b-3) * 27 := by
        rw [mul_assoc, show (27:ℤ) = 3^3 by decide, ← pow_add, show b-3+3=b by omega]
  · intro h
    rcases (show b=0 ∨ b=1 ∨ b=2 by omega) with rfl | rfl | rfl
    · unfold best
      rw [ite_eq_right (by omega), ite_eq_right (by omega),
        show (3*a + 5*0)/3 = a by omega, pow_zero, mul_one]
    · unfold best
      rw [ite_eq_left (by omega), show (3*a + 5*1-5)/3 = a by omega, pow_one, mul_comm]
    · unfold best
      rw [ite_eq_right (by omega), ite_eq_left (by omega),
        show (3*a + 5*2-10)/3 = a by omega, show (3:ℤ)^2 = 9 by decide, mul_comm]

/-- A Fano factor costs as much as three triangles and one theta. -/
theorem product_iff (a b f : ℕ) :
    2^a * 3^b * (24:ℤ)^f = best (3*a + 5*b + 14*f) ↔ b+f ≤ 2 := by
  have h : 2^a * 3^b * (24:ℤ)^f = 2^(a+3*f) * 3^(b+f) := by
    rw [show (24:ℤ) = 2^3*3 by decide, mul_pow, pow_add, pow_add, pow_mul]
    ring
  rw [h, show 3*a + 5*b + 14*f = 3*(a+3*f) + 5*(b+f) by omega]
  exact two_three_iff _ _

end SparseDet
