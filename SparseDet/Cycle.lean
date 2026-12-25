module

public import SparseDet.RigidBase

@[expose] public section

open Finset Matrix SparseComponent SparseComponent.TotalOnes
namespace SparseDet

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}

/-- If two matchings agree in a column, they agree on each incident row
of degree two. -/
private theorem match_along (hA : Binary A) (hd : ∀ i, rowDegree A i = 2)
    (σ τ : Equiv.Perm (Fin n)) (hs : ∀ j, A (σ j) j = 1) (ht : ∀ j, A (τ j) j = 1)
    (i j : Fin n) (hij : A i j = 1) (h : σ j = τ j) :
    σ.symm i = τ.symm i := by
  by_contra hne
  have hu : A i (σ.symm i) = 1 := by simpa using hs (σ.symm i)
  have hv : A i (τ.symm i) = 1 := by simpa using ht (τ.symm i)
  have hju : j ≠ σ.symm i := by
    intro e
    rw [e, Equiv.apply_symm_apply] at h
    exact hne (τ.injective (by rw [Equiv.apply_symm_apply]; exact h.symm))
  have hjv : j ≠ τ.symm i := by
    intro e
    rw [e, Equiv.apply_symm_apply] at h
    exact hne (σ.injective (by rw [Equiv.apply_symm_apply]; exact h.symm))
  have := two_neighbors_only A hA i _ _ (hd i) (Ne.symm hne) hu hv j hju hjv
  omega

/-- Projection onto one column injects the supporting permutations into
its neighbours. Summing their absolute Leibniz terms gives at most two. -/
theorem cycle_bound (hA : Binary A) (h : Joined A)
    (hd : ∀ i, rowDegree A i = 2) (hc : ∀ j, columnDegree A j = 2) (q : Fin n) :
    |A.det| ≤ 2 := by
  let p := fun σ : Equiv.Perm (Fin n) => ∀ j, A (σ j) j = 1
  have inj : Set.InjOn (fun σ : Equiv.Perm (Fin n) => σ q) ↑(univ.filter p) := by
    intro σ hσ τ hτ he
    have hs : p σ := (mem_filter.mp hσ).2
    have ht : p τ := (mem_filter.mp hτ).2
    have along (i j) (hij : A i j = 1) : σ.symm i = τ.symm i ↔ σ j = τ j := by
      refine ⟨?_, match_along hA hd σ τ hs ht i j hij⟩
      exact match_along (binary_transpose A hA) hc σ.symm τ.symm
        (fun i => by simpa using hs (σ.symm i)) (fun i => by simpa using ht (τ.symm i))
        j i hij
    have const := h (fun i => σ.symm i = τ.symm i) (fun j => σ j = τ j) along
    exact Equiv.ext (fun j => (const q j).mp ((const q q).mpr he))
  rw [det_apply', ← hc q]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [← sum_filter_of_ne (p := p) (by
    intro σ _ hne j
    rcases hA (σ j) j with he | he
    · exact False.elim (hne (by rw [prod_eq_zero (f := fun i => A (σ i) i) (mem_univ j) he, mul_zero, abs_zero]))
    · exact he)]
  unfold columnDegree
  apply sum_le_sum_of_injOn (fun σ : Equiv.Perm (Fin n) => σ q) inj (subset_univ _)
  · intro σ hσ
    have hs : p σ := (mem_filter.mp hσ).2
    rw [prod_eq_one (fun j _ => hs j), hs q, mul_one]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hu | hu <;> simp [hu]
  · exact fun i _ _ => binary_nonneg A hA i q

theorem cycle_eq {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (t : Tight A k) (h : Joined A)
    (hd : ∀ i, rowDegree A i = 2) (hc : ∀ j, columnDegree A j = 2) :
    n = 3 ∧ k = 3 := by
  have he := t.cost
  simp only [edgeCount, hd, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at he
  have hk := t.eff
  unfold Efficient at hk
  have hn : 0 < n := by omega
  have hb := cycle_bound t.bin h hd hc ⟨0, hn⟩
  rw [t.eq] at hb
  by_cases h5 : 5 ≤ k
  · exact False.elim ((show 2 < best 5 by decide).not_ge ((best_mono h5).trans hb))
  · omega

end SparseDet
