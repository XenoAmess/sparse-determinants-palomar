module

public import SparseDet.Theta
public import SparseDet.Construct
import Mathlib.Tactic.FinCases

/-! Independent row and column permutations for the two small blocks. -/

@[expose] public section
open Finset Matrix SparseComponent SparseComponent.TotalOnes

namespace SparseDet

/-- Move the unique one of each row onto the diagonal. -/
private theorem diagonalize_units {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (hb : Binary B) (hr : ∀ u, rowDegree B u = 1) (hc : ∀ v, columnDegree B v = 1) :
    ∃ f : Equiv.Perm (Fin n), ∀ u v, B u (f v) = if u = v then 1 else 0 := by
  choose g hg hz using fun u => rowDegree_one_support B hb u (hr u)
  have inj : Function.Injective g := by
    intro u v huv
    obtain ⟨w, _, hw⟩ := rowDegree_one_support B.transpose
      (binary_transpose B hb) (g v) (hc (g v))
    have h₁ : u = w := by
      by_contra hn
      have he : B u (g v) = 0 := hw u hn
      rw [← huv, hg] at he
      exact one_ne_zero he
    have h₂ : v = w := by
      by_contra hn
      exact one_ne_zero ((hg v).symm.trans (hw v hn))
    exact h₁.trans h₂.symm
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj), ?_⟩
  intro u v
  change B u (g v) = _
  split_ifs with e
  · subst v
    exact hg u
  · exact hz u (g v) (fun eq => e (inj eq.symm))

/-- The missing entries form a permutation matrix. -/
theorem triangle_equiv {A : Matrix (Fin 3) (Fin 3) ℤ} (t : Tight A 3) (h : Joined A) :
    ∃ e f : Equiv.Perm (Fin 3), A.submatrix e f = triangle := by
  obtain ⟨hr, hc⟩ := triangle_shape t h
  let B : Matrix (Fin 3) (Fin 3) ℤ := fun i j => 1 - A i j
  have hb : Binary B := by
    intro i j
    rcases t.bin i j with he | he <;> simp [B, he]
  have hrow (i) : rowDegree B i = 1 := by
    change ∑ j, (1 - A i j) = 1
    rw [sum_sub_distrib, show ∑ j, A i j = 2 from hr i]
    norm_num
  have hcol (j) : columnDegree B j = 1 := by
    change ∑ i, (1 - A i j) = 1
    rw [sum_sub_distrib, show ∑ i, A i j = 2 from hc j]
    norm_num
  obtain ⟨f, hf⟩ := diagonalize_units B hb hrow hcol
  let e := Equiv.addRight (2 : Fin 3)
  refine ⟨e, f, ?_⟩
  ext i j
  have ht : triangle i j = 1 - (if e i = j then 1 else 0 : ℤ) := by
    fin_cases i <;> fin_cases j <;> decide
  rw [submatrix_apply, ht, ← hf]
  simp [B]

/-- Remove the two high lines, diagonalize the residual matching, and
put the removed lines back into the first row and column. -/
theorem theta_equiv {A : Matrix (Fin 4) (Fin 4) ℤ} (t : Tight A 5) (h : Joined A) :
    ∃ e f : Equiv.Perm (Fin 4), A.submatrix e f = theta := by
  obtain ⟨i, j, _, _, hij, hr, hc⟩ := theta_shape t h
  let B := laplaceMinor A i j
  have hrow (u : Fin 3) : rowDegree B u = 1 := by
    obtain ⟨hd, he⟩ := hr _ (Fin.succAbove_ne i u)
    have hh : rowDegree A (i.succAbove u) = A (i.succAbove u) j + rowDegree B u :=
      Fin.sum_univ_succAbove (fun v => A (i.succAbove u) v) j
    omega
  have hcol (v : Fin 3) : columnDegree B v = 1 := by
    obtain ⟨hd, he⟩ := hc _ (Fin.succAbove_ne j v)
    have hh : columnDegree A (j.succAbove v) = A i (j.succAbove v) + columnDegree B v :=
      Fin.sum_univ_succAbove (fun u => A u (j.succAbove v)) i
    omega
  obtain ⟨g, hg⟩ := diagonalize_units B (laplaceMinor_binary A t.bin i j) hrow hcol
  let e := (finSuccEquiv 3).trans (finSuccEquiv' i).symm
  let f := ((finSuccEquiv 3).trans (Equiv.optionCongr g)).trans (finSuccEquiv' j).symm
  have he0 : e 0 = i := by simp [e]
  have hf0 : f 0 = j := by simp [f]
  have heu (u : Fin 3) : e u.succ = i.succAbove u := by simp [e]
  have hfv (v : Fin 3) : f v.succ = j.succAbove (g v) := by simp [f]
  refine ⟨e, f, ?_⟩
  ext u v
  rw [submatrix_apply]
  cases u using Fin.cases <;> cases v using Fin.cases
  · rw [he0, hf0, hij]
    rfl
  · rename_i v
    rw [he0, hfv, (hc _ (Fin.succAbove_ne j (g v))).2]
    fin_cases v <;> decide
  · rename_i u
    rw [heu, hf0, (hr _ (Fin.succAbove_ne i u)).2]
    fin_cases u <;> decide
  · rename_i u v
    rw [heu, hfv]
    change B u (g v) = _
    rw [hg]
    fin_cases u <;> fin_cases v <;> decide

end SparseDet
