module

public import SparseDet.Base

/-! Remove a line with a single one together with the opposite line at that entry.
The support test works for any sequence continued until no such line remains. -/
@[expose] public section
open Finset Matrix SparseComponent SparseComponent.TotalOnes
namespace SparseDet

def Stopped {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i, rowDegree A i ≠ 1) ∧ (∀ j, columnDegree A j ≠ 1)

inductive Peels : {n m : ℕ} → Matrix (Fin n) (Fin n) ℤ → Matrix (Fin m) (Fin m) ℤ → Prop
  | stop {d : ℕ} {D : Matrix (Fin d) (Fin d) ℤ} (h : Stopped D) : Peels D D
  | step {d l : ℕ} {D : Matrix (Fin (d+1)) (Fin (d+1)) ℤ}
      {E : Matrix (Fin l) (Fin l) ℤ} (i j : Fin (d+1)) (hit : D i j = 1)
      (line : (∀ v, v ≠ j → D i v = 0) ∨ (∀ u, u ≠ i → D u j = 0))
      (rest : Peels (laplaceMinor D i j) E) : Peels D E

variable {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {B : Matrix (Fin m) (Fin m) ℤ}

theorem peeling_exists (hb : Binary A) :
    ∃ m, ∃ B : Matrix (Fin m) (Fin m) ℤ, Peels A B := by
  induction n with
  | zero => exact ⟨0,A,.stop ⟨fun i => Fin.elim0 i, fun j => Fin.elim0 j⟩⟩
  | succ n ih =>
    by_cases hr : ∀ i, rowDegree A i ≠ 1
    · by_cases hc : ∀ j, columnDegree A j ≠ 1
      · exact ⟨n+1,A,.stop ⟨hr,hc⟩⟩
      push Not at hc
      obtain ⟨j,hj⟩ := hc
      obtain ⟨i,hij,hz⟩ := rowDegree_one_support A.transpose (binary_transpose A hb) j hj
      obtain ⟨m,B,h⟩ := ih (laplaceMinor_binary A hb i j)
      exact ⟨m,B,.step i j hij (.inr hz) h⟩
    · push Not at hr
      obtain ⟨i,hi⟩ := hr
      obtain ⟨j,hij,hz⟩ := rowDegree_one_support A hb i hi
      obtain ⟨m,B,h⟩ := ih (laplaceMinor_binary A hb i j)
      exact ⟨m,B,.step i j hij (.inl hz) h⟩

theorem Peels.data (hp : Peels A B) (hb : Binary A) :
    Binary B ∧ Stopped B ∧ edgeCount B - m ≤ edgeCount A - n ∧ |B.det| = |A.det| := by
  induction hp with
  | stop h => exact ⟨hb,h,le_rfl,rfl⟩
  | @step d l D E i j hij hline _ ih =>
    obtain ⟨hB,hs,hc,hd⟩ := ih (laplaceMinor_binary D hb i j)
    refine ⟨hB,hs,?_,hd.trans ?_⟩
    · rcases hline with hr|ht
      · rw [edgeCount_laplaceMinor D i j hr] at hc
        have := incident_columnDegree_ge_one D hb i j hij
        omega
      · have he := edgeCount_laplaceMinor D.transpose j i ht
        change edgeCount (laplaceMinor D i j).transpose = _ at he
        rw [edgeCount_transpose, edgeCount_transpose] at he
        have := incident_columnDegree_ge_one D.transpose (binary_transpose D hb) j i hij
        omega
    · rcases hline with hr|ht
      · exact abs_det_laplaceMinor D i j hij hr
      · have he := abs_det_laplaceMinor D.transpose j i hij ht
        change |(laplaceMinor D i j).transpose.det| = _ at he
        rwa [det_transpose,det_transpose] at he

end SparseDet
