module
public import SparseDet.PartitionIff
public import SparseDet.Threshold
public import SparseDet.Examples
public import SparseDet.SmallOrder
public import SparseDet.Plateau
public import SparseDet.Gap

/-! Main statements. All counts include the diagonal. -/
@[expose] public section
open Finset Matrix SparseComponent SparseComponent.TotalOnes

namespace SparseDet

/-- Product formulation independent of a residue convention. -/
theorem envelope (k : ℕ) :
    IsGreatest {d : ℤ | ∃ a b : ℕ, 3*a + 5*b ≤ k ∧ d = 2^a * 3^b} (best k) := by
  constructor
  · by_cases h : Efficient k
    · obtain ⟨A,hb,he,hd⟩ := attain (show k ≤ k from le_rfl)
      obtain ⟨a,b,f,_,hc,hp⟩ := (attain_iff_blocks k k h).mp ⟨A,hb,he,hd⟩
      refine ⟨a+3*f,b+f,by omega,?_⟩
      rw [← hc, show 3*a + 5*b + 14*f = 3*(a+3*f)+5*(b+f)+14*0 by omega,
        ← (product_iff (a+3*f) (b+f) 0).mpr (by omega), pow_zero, mul_one]
    · unfold Efficient at h
      refine ⟨k/3,0,by omega,?_⟩
      rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=4 ∨ k=7 by omega) with rfl|rfl|rfl|rfl|rfl <;> decide
  · rintro d ⟨a,b,h,rfl⟩
    obtain ⟨A,hb,he,hd⟩ := construct a b k (by omega)
    rw [← hd]
    exact upper k A hb k (by omega)

/-- A support criterion that never asks for determinants of the blocks. -/
theorem equality_iff {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hk : Efficient k) :
    (Binary A ∧ edgeCount A ≤ (n:ℤ) + k ∧ |A.det| = best k) ↔
    ∃ a b f : ℕ, BlockCounts A a b f ∧ 3*a + 5*b + 14*f = k ∧ b+f ≤ 2 := by
  constructor
  · rintro ⟨hb,he,h⟩
    have t : Tight A k := ⟨hb, efficient_cost hb hk he h,h,hk⟩
    obtain ⟨a,b,f,hc,hs,_,hl⟩ := tight_iff_partition.mp t
    exact ⟨a,b,f,hc,hs,hl⟩
  · rintro ⟨a,b,f,hc,hs,hl⟩
    have t : Tight A k :=
      tight_iff_partition.mpr ⟨a,b,f,hc,hs,by unfold Efficient at hk; omega,hl⟩
    exact ⟨t.bin,t.cost.le,t.eq⟩

/-- Includes the four positive budgets on a plateau, and order zero. -/
theorem first_order (n k : ℕ) : Attains n k ↔ threshold k ≤ n := by
  by_cases hk : Efficient k
  · exact threshold_efficient n k hk
  unfold Efficient at hk
  by_cases hl : k ≤ 2
  · have ht : threshold k = 0 := ite_eq_left hl
    rw [ht]
    refine ⟨fun _ => Nat.zero_le _, fun _ => ?_⟩
    obtain ⟨A,hb,he,hd⟩ := pad n
    refine ⟨A,hb,by omega,?_⟩
    rw [hd]
    rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl <;> decide
  rcases (show k=4 ∨ k=7 by omega) with rfl|rfl
  · change Attains n 4 ↔ 3 ≤ n
    constructor
    · rintro ⟨A,hb,_,hd⟩
      change |A.det| = 2 at hd
      have := (small_order A hb).1
      omega
    · intro hn
      obtain ⟨A,hb,he,hd⟩ := triangle_realizes.padTo hn
      exact ⟨A,hb,by omega,hd⟩
  · change Attains n 7 ↔ 5 ≤ n
    constructor
    · rintro ⟨A,hb,_,hd⟩
      change |A.det| = 4 at hd
      have := (small_order A hb).2
      omega
    · intro hn
      obtain ⟨A,hb,he,hd⟩ := seven_realizes.padTo hn
      exact ⟨A,hb,he.le,hd⟩

/-- The two support tests together cover all budgets, including zero. -/
def ExtremalSupport {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) : Prop :=
  (Efficient k ∧ ∃ a b f : ℕ, BlockCounts A a b f ∧ 3*a + 5*b + 14*f = k ∧ b+f ≤ 2) ∨
  (¬ Efficient k ∧ ∃ m, ∃ B : Matrix (Fin m) (Fin m) ℤ, Peels A B ∧ PlateauEnd B k)

theorem support_iff {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hb : Binary A) (he : edgeCount A ≤ (n:ℤ)+k) :
    |A.det| = best k ↔ ExtremalSupport A k := by
  constructor
  · intro hd
    by_cases hk : Efficient k
    · exact .inl ⟨hk,(equality_iff A hk).mp ⟨hb,he,hd⟩⟩
    obtain ⟨m,B,hp⟩ := peeling_exists hb
    exact .inr ⟨hk,m,B,hp,(plateau_iff hb he hk hp).mp hd⟩
  · rintro (⟨hk,h⟩ | ⟨hk,m,B,hp,h⟩)
    · exact ((equality_iff A hk).mpr h).2.2
    · exact (plateau_iff hb he hk hp).mpr h

theorem near_iff {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hb : Binary A) (he : edgeCount A ≤ (n:ℤ)+k) :
    191*best k < 192*|A.det| ↔ ExtremalSupport A k := by
  rw [← support_iff A hb he]
  have := uniform_gap A hb he
  have := best_pos k
  omega

theorem below_threshold {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hb : Binary A) (he : edgeCount A ≤ (n:ℤ)+k) (hn : n < threshold k) :
    192*|A.det| ≤ 191*best k := by
  exact (uniform_gap A hb he).resolve_left fun hd =>
    (Nat.not_le_of_gt hn) ((first_order n k).mp ⟨A,hb,he,hd⟩)

/-- Exactly four ones in order two forces the singular all-ones matrix. -/
theorem full_two (A : Matrix (Fin 2) (Fin 2) ℤ) (hb : Binary A) (he : edgeCount A = 4) :
    A.det = 0 := by
  have h (i j) : A i j = 1 := by
    have hs : (∑ x, rowDegree A x) = ∑ _x : Fin 2, (2:ℤ) := by
      change edgeCount A = _
      simp [he]
    have hu (x) : rowDegree A x ≤ 2 := by
      simpa [rowDegree] using sum_le_sum (s := univ) (fun y _ => binary_le_one A hb x y)
    have hi := (sum_eq_sum_iff_of_le (fun x _ => hu x)).mp hs i (mem_univ i)
    apply (sum_eq_sum_iff_of_le (s := univ) (fun y _ => binary_le_one A hb i y)).mp _ j (mem_univ j)
    simpa [rowDegree] using hi
  simp [det_fin_two, h]

/-- First order when the exact number of ones is prescribed. -/
def prescribedThreshold (k : ℕ) : ℕ :=
  if k = 1 then 2 else if k = 2 then 3 else if k = 4 then 4 else threshold k

private theorem Peels.order_cost {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {B : Matrix (Fin m) (Fin m) ℤ} (hp : Peels A B) :
    m ≤ n ∧ (m = n → edgeCount A = edgeCount B) := by
  induction hp with
  | stop _ => exact ⟨le_rfl, fun _ => rfl⟩
  | step _ _ _ _ _ ih => exact ⟨by omega,fun _ => by omega⟩

private theorem two_required {n k : ℕ} (hk : 0 < k) (h : Realizes n k (best k)) :
    2 ≤ n := by
  obtain ⟨A,hb,he,_⟩ := h
  by_contra h
  have hsum (i : Fin n) : rowDegree A i ≤ 1 := by
    have hi := sum_le_sum (s := univ) (fun j _ => binary_le_one A hb i j)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hi
    exact le_trans hi (by omega)
  have := sum_le_sum (s := univ) (fun i _ => hsum i)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
  change edgeCount A ≤ (n : ℤ) at this
  omega

theorem prescribed_first (n k : ℕ) : Realizes n k (best k) ↔ prescribedThreshold k ≤ n := by
  by_cases hk : Efficient k
  · have ht : prescribedThreshold k = threshold k := by
      unfold prescribedThreshold
      unfold Efficient at hk
      split_ifs <;> omega
    rw [ht, ← first_order]
    constructor
    · rintro ⟨A,hb,he,hd⟩
      exact ⟨A,hb,he.le,hd⟩
    · rintro ⟨A,hb,he,hd⟩
      exact ⟨A,hb,efficient_cost hb hk he hd,hd⟩
  unfold Efficient at hk
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=4 ∨ k=7 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact ⟨fun _ => Nat.zero_le _,fun _ => pad n⟩
  · exact ⟨two_required (by decide),fun h => one_extra.padTo h⟩
  · refine ⟨fun h => ?_,fun h => two_extra.padTo h⟩
    have := two_required (by decide) h
    change 3 ≤ n
    by_contra hn
    obtain rfl : n = 2 := by omega
    obtain ⟨A,hb,he,hd⟩ := h
    rw [full_two A hb (by omega),abs_zero] at hd
    exact (by decide : (0 : ℤ) ≠ best 2) hd
  · refine ⟨?_,fun h => four_extra.padTo h⟩
    rintro ⟨A,hb,he,hd⟩
    obtain ⟨m,B,hp⟩ := peeling_exists hb
    have h := hp.order_cost
    have hf := (plateau_iff hb he.le (by unfold Efficient; decide) hp).mp hd
    cases hf with
    | empty hx => omega
    | one eqv =>
      change 4 ≤ n
      have := (reindexed_data eqv triangle_data.1).2.1.trans triangle_data.2.1
      by_contra hl
      have := h.2 (by omega)
      omega
  · refine ⟨?_,fun h => seven_realizes.padTo h⟩
    rintro ⟨A,hb,he,hd⟩
    exact (first_order n 7).mp ⟨A,hb,he.le,hd⟩

theorem prescribed_below {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hb : Binary A) (he : edgeCount A = (n:ℤ)+k) (hn : n < prescribedThreshold k) :
    192*|A.det| ≤ 191*best k := by
  exact (uniform_gap A hb he.le).resolve_left fun hd =>
    (Nat.not_le_of_gt hn) ((prescribed_first n k).mp ⟨A,hb,he,hd⟩)

/-- A row transposition realizes the absolute determinant with its positive sign. -/
theorem signed_witness {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℤ)
    (hb : Binary A) :
    ∃ D : Matrix (Fin n) (Fin n) ℤ, Binary D ∧ edgeCount D = edgeCount A ∧ D.det = |A.det| := by
  rcases le_total 0 A.det with h|h
  · exact ⟨A,hb,rfl,(abs_of_nonneg h).symm⟩
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hi : i ≠ j := by simp [i,j]
  let e := Equiv.swap i j
  refine ⟨A.submatrix e id,fun r c => hb (e r) c,?_,?_⟩
  · exact Equiv.sum_comp e (fun r => ∑ c, A r c)
  · rw [det_permute, abs_of_nonpos h]
    simp [e, Equiv.Perm.sign_swap hi]

/-- Signed maximum with exactly twice the order in ones, including order two. -/
theorem twice_order (n : ℕ) (hn : 2 ≤ n) :
    IsGreatest {d : ℤ | ∃ A : Matrix (Fin n) (Fin n) ℤ,
      Binary A ∧ edgeCount A = 2 * (n:ℤ) ∧ A.det = d} (if n=2 then 0 else best n) := by
  by_cases h : n = 2
  · subst n
    rw [ite_eq_left rfl]
    constructor
    · refine ⟨fun _ _ => 1,fun _ _ => Or.inr rfl,?_,?_⟩
      · simp [edgeCount,rowDegree]
      · change (Matrix.of fun (_ _ : Fin 2) => (1 : ℤ)).det = 0
        simp [det_fin_two]
    · rintro d ⟨A,hb,he,rfl⟩
      exact (full_two A hb (by simpa using he)).le
  rw [ite_eq_right h]
  constructor
  · obtain ⟨A,hb,he,hd⟩ := attain_exact (le_refl n) (by omega) (by omega)
    obtain ⟨D,hd',hc,hs⟩ := signed_witness hn A hb
    exact ⟨D,hd',by omega,hs.trans hd⟩
  · rintro d ⟨A,hb,he,rfl⟩
    exact (le_abs_self _).trans (upper n A hb n (by omega))

end SparseDet
