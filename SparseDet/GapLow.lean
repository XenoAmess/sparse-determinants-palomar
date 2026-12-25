module

public import SparseDet.GapBranch
public import SparseDet.SquareFree

/-! Propagating a uniform relative gap through a degree-two expansion. -/

@[expose] public section
open Finset Matrix SparseComponent SparseComponent.TotalOnes

namespace SparseDet
variable {n : ℕ}

/-- Either minor may already force the desired gap in the whole matrix.
Otherwise both terms in the expansion have the same relative saving. -/
private theorem gap_add {k t u : ℕ} {d x y : ℤ}
    (hk : 24 ≤ k) (ht : t ≤ 5) (hu : u ≤ 5) (hd : d ≤ x+y)
    (hr : remainderBound k t + remainderBound k u ≤ best k)
    (hx : 192*d ≤ 191*best k ∨ 192*x ≤ 191*best (k-t))
    (hy : 192*d ≤ 191*best k ∨ 192*y ≤ 191*best (k-u)) :
    192*d ≤ 191*best k := by
  simp only [remainderBound, ite_eq_left (show t ≤ k by omega),
    ite_eq_left (show u ≤ k by omega)] at hr
  omega

/-- A square can only occur below the preceding envelope value. -/
private theorem gap_square_free {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : Binary A) (k : ℕ) (he : edgeCount A ≤ (n:ℤ)+k) (hk : 24 ≤ k)
    (h : ¬ 192*|A.det| ≤ 191*best k) : SquareFreeAtTwo A := by
  apply exclude_low_square hA he
  have h₁ := gap_step k hk
  have h₂ := best_mono (show k-2 ≤ k-1 by omega)
  omega

private theorem gap_middle (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (hA : Binary A) (ih : ∀ m < n+1, GapAt m)
    (hd : ∀ i, 2 ≤ rowDegree A i)
    (i j v : Fin (n+1)) (hvj : v ≠ j)
    (hi : rowDegree A i = 2) (hj : columnDegree A j = 2) (hv : columnDegree A v = 2)
    (hij : A i j = 1) (hiv : A i v = 1)
    (k : ℕ) (he : edgeCount A ≤ ((n+1 : ℕ) : ℤ) + k)
    (hk : 24 ≤ k) (hlt : |A.det| < best k) :
    192*|A.det| ≤ 191*best k := by
  by_cases h : 192*|A.det| ≤ 191*best k
  · exact h
  have hs := gap_square_free hA k he hk h
  obtain ⟨u, hui, huj⟩ := second_neighbor A.transpose (binary_transpose A hA) j i hj hij
  obtain ⟨w, hwi, hwv⟩ := second_neighbor A.transpose (binary_transpose A hA) v i hv hiv
  have huv := (hA u v).resolve_right (hs i u j v hui hvj hi hij hiv huj)
  have hwj := (hA w j).resolve_right (hs i w v j hwi hvj.symm hi hiv hij hwv)
  exact gap_add hk (by decide) (by decide) (pair_expansion A hA i j v hi hvj hij hiv)
    (remainder_three k)
    (gap_forced A hA ih i v w j hwi hvj.symm hi hv hiv hij hwv k 3 he
      (by have := hd w; omega) hk (by decide) hlt)
    (gap_forced A hA ih i j u v hui hvj hi hj hij hiv huj k 3 he
      (by have := hd u; omega) hk (by decide) hlt)

private theorem gap_adjacent (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (hA : Binary A) (ih : ∀ m < n+1, GapAt m)
    (hd : ∀ i, 2 ≤ rowDegree A i) (hc : ∀ j, 2 ≤ columnDegree A j)
    (i j v : Fin (n+1)) (hvj : v ≠ j)
    (hi : rowDegree A i = 2) (hj : columnDegree A j = 2)
    (hij : A i j = 1) (hiv : A i v = 1)
    (k : ℕ) (he : edgeCount A ≤ ((n+1 : ℕ) : ℤ) + k)
    (hk : 24 ≤ k) (hlt : |A.det| < best k) :
    192*|A.det| ≤ 191*best k := by
  by_cases hv : columnDegree A v = 2
  · exact gap_middle A hA ih hd i j v hvj hi hj hv hij hiv k he hk hlt
  obtain ⟨u, hui, huj⟩ := second_neighbor A.transpose (binary_transpose A hA) j i hj hij
  by_cases hu : rowDegree A u = 2
  · simpa only [det_transpose] using
      gap_middle A.transpose (binary_transpose A hA) ih hc j i u hui hj hi hu hij huj k
        (by simpa only [edgeCount_transpose] using he) hk (by rwa [det_transpose])
  by_cases h : 192*|A.det| ≤ 191*best k
  · exact h
  have hs := gap_square_free hA k he hk h
  have huv := (hA u v).resolve_right (hs i u j v hui hvj hi hij hiv huj)
  exact gap_add hk (by decide) (by decide) (pair_expansion A hA i j v hi hvj hij hiv)
    (remainder_pair k)
    (gap_branch A hA ih i j k 2 hk (by decide) hlt
      (by rw [general_edgeCount_minor]; omega))
    (gap_forced A hA ih i j u v hui hvj hi hj hij hiv huj k 5 he
      (by have := hd u; have := hc v; omega) hk (by decide) hlt)

/-- The uniform gap in minimum degree two with a degree-two row. -/
theorem gap_low (ih : ∀ m < n, GapAt m) (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : Binary A) (hdet : A.det ≠ 0)
    (hd : ∀ i, 2 ≤ rowDegree A i) (hc : ∀ j, 2 ≤ columnDegree A j)
    (h : ∃ i, rowDegree A i = 2) (k : ℕ) (he : edgeCount A ≤ (n:ℤ) + k)
    (hk : 24 ≤ k) (hlt : |A.det| < best k) :
    192*|A.det| ≤ 191*best k := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hij⟩ : ∃ j, A i j = 1 := by
    by_contra h
    exact hdet (Matrix.det_eq_zero_of_row_eq_zero i
      (fun j => (hA i j).resolve_right (fun hij => h ⟨j,hij⟩)))
  obtain ⟨v, hvj, hiv⟩ := second_neighbor A hA i j hi hij
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    by_cases hj : columnDegree A j = 2
    · exact gap_adjacent A hA ih hd hc i j v hvj hi hj hij hiv k he hk hlt
    by_cases hv : columnDegree A v = 2
    · exact gap_adjacent A hA ih hd hc i v j hvj.symm hi hv hiv hij k he hk hlt
    exact gap_add hk (by decide) (by decide) (pair_expansion A hA i j v hi hvj hij hiv)
      (remainder_three k)
      (gap_branch A hA ih i j k 3 hk (by decide) hlt
        (by rw [general_edgeCount_minor]; have := hc j; omega))
      (gap_branch A hA ih i v k 3 hk (by decide) hlt
        (by rw [general_edgeCount_minor]; have := hc v; omega))

end SparseDet
