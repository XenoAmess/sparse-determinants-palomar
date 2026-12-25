module
public import SparseDet.Center
public import SparseDet.Connectivity
public import SparseDet.DenseEq

/-! At a strict increase, the connected supports have only three possible types. -/
@[expose] public section
open Finset Matrix SparseComponent SparseComponent.TotalOnes
namespace SparseDet
variable {n k : ℕ}

/-- A new degree-two row in the smaller support finds a degree-two column.
That column already had a degree-two neighbour before deletion. -/
theorem after_pair {A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ}
    (t : Tight A k) (i j u : Fin (n+1)) (hui : u ≠ i)
    (hi : rowDegree A i = 2) (hij : A i j = 1) (huj : A u j = 1)
    (hu : rowDegree A u = 3) (tb : Tight (laplaceMinor A i j) (k-2))
    (hb : Joined (laplaceMinor A i j)) : n = 3 ∧ k-2 = 3 := by
  let B := laplaceMinor A i j
  obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hui
  have ha2 : rowDegree B a = 2 := by
    have h := rowDegree_minor (B := A) i j a
    rw [ha, hu, huj] at h
    unfold B
    omega
  obtain ⟨z, haz, hz⟩ := two_neighbor tb a ha2
  change A (i.succAbove a) (j.succAbove z) = 1 at haz
  rw [ha] at haz
  have hiz : A i (j.succAbove z) = 0 := by
    refine (t.bin _ _).resolve_right (fun e => ?_)
    exact no_square_two t i u j _ hui (Fin.succAbove_ne j z) hi hij e huj haz
  have hz2 : columnDegree A (j.succAbove z) = 2 := by
    rw [columnDegree_minor i j z, hiz, zero_add, hz]
  obtain ⟨w, hwz, hw⟩ := two_neighbor t.tr (j.succAbove z) hz2
  change A w (j.succAbove z) = 1 at hwz
  change rowDegree A w = 2 at hw
  have hwi : w ≠ i := by intro e; rw [e, hiz] at hwz; contradiction
  obtain ⟨b, hb'⟩ := Fin.exists_succAbove_eq hwi
  have hba : b ≠ a := by intro e; rw [e, ha] at hb'; rw [← hb'] at hw; omega
  have hb2 : rowDegree B b = 2 := by
    have h := rowDegree_minor (B := A) i j b
    rw [hb', hw] at h
    have := joined_min tb hb b
    have := binary_nonneg A t.bin w j
    unfold B
    omega
  have hza : B.transpose z a = 1 := by
    change A (i.succAbove a) (j.succAbove z) = 1
    rwa [ha]
  have hzb : B.transpose z b = 1 := by
    change A (i.succAbove b) (j.succAbove z) = 1
    rwa [hb']
  apply center_eq tb.tr hb.tr (joined_min tb.tr hb.tr) (joined_min tb hb) z
  refine ⟨hz, ?_⟩
  intro x hx
  by_cases ex : x = a
  · subst x; exact ha2
  by_cases ey : x = b
  · subst x; exact hb2
  exact False.elim (one_ne_zero (hx.symm.trans
    (two_neighbors_only _ tb.tr.bin z a b hz hba hza hzb x ex ey)))

theorem pair_sizes {A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ}
    (t : Tight A k) (h : Joined A) (i j u v : Fin (n+1))
    (hui : u ≠ i) (hvj : v ≠ j) (hi : rowDegree A i = 2) (hj : columnDegree A j = 2)
    (hij : A i j = 1) (hiv : A i v = 1) (huj : A u j = 1)
    (hu : 3 ≤ rowDegree A u) (hv : 3 ≤ columnDegree A v) : n+1 = 4 ∧ k = 5 := by
  have ih : ∀ m < n+1, BoundAt m := fun m _ => upper m
  have huv := (t.bin u v).resolve_right (no_square_two t i u j v hui hvj hi hij hiv huj)
  have hp := pair_expansion A t.bin i j v hi hvj hij hiv
  rw [t.eq] at hp
  have hcost : edgeCount (laplaceMinor A i j) = (n:ℤ) + k - 2 := by
    rw [general_edgeCount_minor, t.cost, hi, hj, hij]; omega
  have h1 := remaining_budget _ (laplaceMinor_binary A t.bin i j) (upper n) k 2 hcost.le
  have h2 := forced_branch A t.bin ih i j u v hui hvj hi hj hij hiv huj k 5 t.cost.le (by omega)
  have hu3 : rowDegree A u = 3 := by
    by_contra hgt
    have h6 := forced_branch A t.bin ih i j u v hui hvj hi hj hij hiv huj k 6 t.cost.le (by omega)
    exact (best_strict_six t.eff).not_ge (hp.trans (add_le_add h1 h6))
  have hh : Efficient (k-2) := by
    have he := t.eff
    have hk : best k ≤ remainderBound k 2 + remainderBound k 5 := hp.trans (add_le_add h1 h2)
    have hbad : k ≠ 3 ∧ k ≠ 6 ∧ k ≠ 9 := by
      refine ⟨?_, ?_, ?_⟩ <;> intro e <;> subst k <;> exact absurd hk (by decide)
    unfold Efficient at *
    omega
  have hk : 2 ≤ k := by unfold Efficient at hh; omega
  have hb : Tight (laplaceMinor A i j) (k-2) := by
    refine ⟨laplaceMinor_binary A t.bin i j, by omega, ?_, hh⟩
    have r := remainder_pair k
    rw [show remainderBound k 2 = best (k-2) by exact ite_eq_left hk] at h1 r
    omega
  have hvn : (laplaceMinor A i v).det ≠ 0 := by
    intro hz
    rw [hz, abs_zero, add_zero, hb.eq] at hp
    exact (best_strict t.eff).not_ge (hp.trans (best_mono (by omega)))
  have hb' := joined_minor t.bin h i j u v hui hvj hi hj hij hiv huj hb.ne hvn
  have heq := after_pair t i j u hui hi hij huj hu3 hb hb'
  omega

theorem two_sizes {A : Matrix (Fin n) (Fin n) ℤ}
    (t : Tight A k) (h : Joined A) (i : Fin n) (hi : rowDegree A i = 2) :
    (n=3 ∧ k=3) ∨ (n=4 ∧ k=5) := by
  obtain ⟨j, hij, hj⟩ := two_neighbor t i hi
  obtain ⟨v, hvj, hiv⟩ := second_neighbor A t.bin i j hi hij
  obtain ⟨u, hui, huj⟩ := second_neighbor A.transpose t.tr.bin j i hj hij
  by_cases hv : columnDegree A v = 2
  · left
    apply center_eq t h (joined_min t h) (joined_min t.tr h.tr) i
    refine ⟨hi, ?_⟩
    intro w hw
    by_cases e : w = j
    · rwa [e]
    by_cases f : w = v
    · rwa [f]
    exact False.elim (one_ne_zero (hw.symm.trans (two_neighbors_only A t.bin i j v hi hvj hij hiv w e f)))
  by_cases hu : rowDegree A u = 2
  · left
    apply center_eq t.tr h.tr (joined_min t.tr h.tr) (joined_min t h) j
    refine ⟨hj, ?_⟩
    intro w hw
    by_cases e : w = i
    · subst w; exact hi
    by_cases f : w = u
    · subst w; exact hu
    exact False.elim (one_ne_zero (hw.symm.trans
      (two_neighbors_only _ t.tr.bin j i u hj hui hij huj w e f)))
  have hd : 2 ≤ rowDegree A u := joined_min t h u
  have hc : 2 ≤ columnDegree A v := joined_min t.tr h.tr v
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    exact Or.inr (pair_sizes t h i j u v hui hvj hi hj hij hiv huj (by omega) (by omega))

theorem joined_types {A : Matrix (Fin n) (Fin n) ℤ} (t : Tight A k) (h : Joined A) :
    (n=3 ∧ k=3) ∨ (n=4 ∧ k=5) ∨ (n=7 ∧ k=14) := by
  by_cases hr : ∃ i, rowDegree A i = 2
  · obtain ⟨i, hi⟩ := hr
    exact (two_sizes t h i hi).imp_right Or.inl
  by_cases hs : ∃ j, columnDegree A j = 2
  · obtain ⟨j, hj⟩ := hs
    exact (two_sizes t.tr h.tr j hj).imp_right Or.inl
  push Not at hr hs
  have hd (i) : 3 ≤ rowDegree A i := by have := joined_min t h i; have := hr i; omega
  have hc (j) : 3 ≤ columnDegree A j := by
    have : 2 ≤ columnDegree A j := joined_min t.tr h.tr j
    have := hs j
    omega
  have d := dense_joined t h hd hc
  exact Or.inr (Or.inr ⟨d.1, d.2.1⟩)

end SparseDet
