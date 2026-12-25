module
public import SparseDet.FiveSort
public import SparseDet.FiveStar
public import SparseDet.FiveCross
public import SparseDet.FiveTwin

/-! Classification by the large rows and the size of their intersection. -/
@[expose] public section
open Matrix SparseComponent SparseComponent.TotalOnes
namespace SparseDet

def FiveShape (A : Matrix (Fin 5) (Fin 5) ℤ) : Prop :=
  ∃ e f : Equiv.Perm (Fin 5), A.submatrix e f = starFive ∨
    A.submatrix e f = crossFive ∨ A.submatrix e f = twinFive

theorem FiveShape.value {A : Matrix (Fin 5) (Fin 5) ℤ} (h : FiveShape A) :
    |A.det| = 4 := by
  obtain ⟨e,f,h⟩ := h
  rw [← abs_det_submatrix_equiv_equiv e f A]
  rcases h with h|h|h <;> rw [h]
  · exact five_values.1
  · exact five_values.2.1
  · exact five_values.2.2

theorem five_shape (A : Matrix (Fin 5) (Fin 5) ℤ) (hb : Binary A)
    (he : edgeCount A = 12) (hr : ∀ i, 2 ≤ rowDegree A i)
    (hc : ∀ j, 2 ≤ columnDegree A j) (hd : |A.det| = 4) : FiveShape A := by
  have hn : A.det ≠ 0 := by intro hz; rw [hz, abs_zero] at hd; omega
  obtain ⟨e,f,hh⟩ := five_sort A hb he hr hn
  let B := A.submatrix e f
  have hb' : Binary B := fun i j => hb (e i) (f j)
  have hn' : B.det ≠ 0 := by
    have hz := abs_det_submatrix_equiv_equiv e f A
    exact abs_ne_zero.mp (hz ▸ abs_ne_zero.mpr hn)
  have hs : SquareFreeAtTwo B :=
    (exclude_low_square (k:=7) hb (by omega) (by rw [hd]; decide)).permute e f
  have ht : SquareFreeAtTwo B.transpose :=
    (exclude_low_square (k:=7) (binary_transpose A hb) (by rw [edgeCount_transpose]; omega)
      (by rw [det_transpose,hd]; decide)).permute f e
  have hc' (j) : 2 ≤ columnDegree B j := by
    have hh' : columnDegree B j = columnDegree A (f j) := Equiv.sum_comp e (fun i => A i (f j))
    rw [hh']
    exact hc _
  rcases hh with ⟨h0,h⟩ | ⟨h0,h1,h⟩ | ⟨h0,h1,h⟩
  · obtain ⟨u,v,hu⟩ := five_star B hb' hn' hs h0 h
    exact ⟨u.trans e,v.trans f,Or.inl hu⟩
  · obtain ⟨u,v,hu⟩ := five_cross B hb' hn' hs h0 h1 h
    exact ⟨u.trans e,v.trans f,Or.inr (Or.inl hu)⟩
  · obtain ⟨u,v,hu⟩ := five_twin B hb' hn' hs ht hc' h0 h1 h
    exact ⟨u.trans e,v.trans f,Or.inr (Or.inr hu)⟩

end SparseDet
