module

public import SparseDet.Maximum
public import SparseDet.Strict
public import SparseDet.Split
public import SparseDet.Permute
public import SparseDet.Fano

/-! Equality through a decomposition into balanced components. -/

@[expose] public section
open Finset Matrix SparseComponent SparseComponent.TotalOnes
namespace SparseDet

variable {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}

/-- Equality for a product forces an optimal first factor. A positive
budget spent on this factor must itself be a strict increase. -/
private theorem optimal_factor {a b : ℕ} {x y : ℤ}
    (hk : Efficient k) (hs : a+b = k) (hy : 0 < y)
    (hx' : x ≤ best a) (hy' : y ≤ best b) (hxy : x*y = best k) :
    x = best a ∧ (a = 0 ∨ Efficient a) := by
  have hprod : best a * best b ≤ best k := hs ▸ best_mul a b
  have hxy' := mul_le_mul_of_nonneg_left hy' (best_pos a).le
  have hex : x = best a := by
    by_contra h
    have hlt := mul_lt_mul_of_pos_right (lt_of_le_of_ne hx' h) hy
    omega
  refine ⟨hex, ?_⟩
  by_contra h
  unfold Efficient at h
  have hsame : best a = best (a-1) := by
    rcases (show a=1 ∨ a=2 ∨ a=4 ∨ a=7 by omega) with rfl | rfl | rfl | rfl <;> decide
  apply (best_strict hk).not_ge
  calc
    best k = x*y := hxy.symm
    _ ≤ best a * best b := by rw [hex]; exact hxy'
    _ = best (a-1) * best b := by rw [hsame]
    _ ≤ best (a-1+b) := best_mul _ _
    _ = best (k-1) := by rw [show a-1+b = k-1 by omega]

/-- Partition the excess, retaining tightness for all positive parts. -/
theorem tight_split {m l : ℕ} (t : Tight A k)
    (B : Matrix (Fin m) (Fin m) ℤ) (C : Matrix (Fin l) (Fin l) ℤ)
    (hn : n = m+l) (hb : Binary B) (hc : Binary C)
    (he : edgeCount A = edgeCount B + edgeCount C)
    (hd : |A.det| = |B.det| * |C.det|) :
    ∃ p q : ℕ, p+q = k ∧ best p * best q = best k ∧
      (p = 0 ∧ edgeCount B = m ∧ B.det ≠ 0 ∨ Tight B p) ∧
      (q = 0 ∧ edgeCount C = l ∧ C.det ≠ 0 ∨ Tight C q) := by
  have hbn : B.det ≠ 0 := by
    intro hz
    rw [hz, abs_zero, zero_mul] at hd
    exact t.ne (abs_eq_zero.mp hd)
  have hcn : C.det ≠ 0 := by
    intro hz
    rw [hz, abs_zero, mul_zero] at hd
    exact t.ne (abs_eq_zero.mp hd)
  let p := (edgeCount B - m).toNat
  let q := (edgeCount C - l).toNat
  have hbp : edgeCount B = (m : ℤ) + p := by
    have := edge_ge_of_det B hb hbn
    unfold p
    omega
  have hcq : edgeCount C = (l : ℤ) + q := by
    have := edge_ge_of_det C hc hcn
    unfold q
    omega
  have hs : p+q = k := by have := t.cost; omega
  have hbest := hd.symm.trans t.eq
  have ub := upper m B hb p hbp.le
  have uc := upper l C hc q hcq.le
  obtain ⟨eb, ep⟩ := optimal_factor t.eff hs (abs_pos.mpr hcn) ub uc hbest
  obtain ⟨ec, eq⟩ := optimal_factor t.eff (show q+p=k by omega) (abs_pos.mpr hbn) uc ub
    ((mul_comm _ _).trans hbest)
  refine ⟨p, q, hs, by rwa [eb, ec] at hbest, ?_, ?_⟩
  · exact ep.imp (fun h => ⟨h, by omega, hbn⟩) (fun e => ⟨hb,hbp,eb,e⟩)
  · exact eq.imp (fun h => ⟨h, by omega, hcn⟩) (fun e => ⟨hc,hcq,ec,e⟩)

/-- At zero excess, positivity of every line forces all line sizes to be one. -/
theorem units_at_zero (hA : Binary A) (hne : A.det ≠ 0) (he : edgeCount A = n) :
    ∀ i, rowDegree A i = 1 := by
  have hs : (∑ _ : Fin n, (1 : ℤ)) = ∑ i, rowDegree A i := by
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using
      (show (n : ℤ) = ∑ i, rowDegree A i from he.symm)
  have hp (i : Fin n) : 1 ≤ rowDegree A i := rowDegree_pos_of_det_ne_zero A hA hne i
  exact fun i => ((sum_eq_sum_iff_of_le (fun j _ => hp j)).mp hs i (mem_univ i)).symm

/-- The row supports of the seven by seven leaf form a plane. -/
theorem seven_shape {A : Matrix (Fin 7) (Fin 7) ℤ} (t : Tight A 14) (h : Joined A) :
    PlaneRows A 3 univ := by
  have hd (i) : 3 ≤ rowDegree A i := by
    have := joined_min t h i
    by_contra hn
    have := two_sizes t h i (by omega)
    omega
  have hc (j) : 3 ≤ columnDegree A j := by
    have : 2 ≤ columnDegree A j := joined_min t.tr h.tr j
    by_contra hn
    have hj : columnDegree A j = 2 := by omega
    have := two_sizes t.tr h.tr j hj
    omega
  exact (dense_joined t h hd hc).2.2

/-- Concrete recursive decompositions with row and column bijections at
each split. The leaves are specified by their entries or their Gram matrices,
without a determinant condition. The indices count the three types of non-unit leaves. -/
inductive BlockCounts : {d : ℕ} → Matrix (Fin d) (Fin d) ℤ → ℕ → ℕ → ℕ → Prop
  | units {d : ℕ} {D : Matrix (Fin d) (Fin d) ℤ} (hb : Binary D)
      (hr : ∀ i, rowDegree D i = 1) (hc : ∀ j, columnDegree D j = 1) :
      BlockCounts D 0 0 0
  | three {D : Matrix (Fin 3) (Fin 3) ℤ} (eqv : ∃ e f : Equiv.Perm (Fin 3), D.submatrix e f = triangle) :
      BlockCounts D 1 0 0
  | four {D : Matrix (Fin 4) (Fin 4) ℤ} (eqv : ∃ e f : Equiv.Perm (Fin 4), D.submatrix e f = theta) :
      BlockCounts D 0 1 0
  | seven {D : Matrix (Fin 7) (Fin 7) ℤ} (hb : Binary D) (hp : PlaneRows D 3 univ) :
      BlockCounts D 0 0 1
  | split {d m l a b f u v w : ℕ} {D : Matrix (Fin d) (Fin d) ℤ}
      {B : Matrix (Fin m) (Fin m) ℤ} {C : Matrix (Fin l) (Fin l) ℤ}
      (hB : BlockCounts B a b f) (hC : BlockCounts C u v w)
      (e g : Fin m ⊕ Fin l ≃ Fin d) (he : D.submatrix e g = fromBlocks B 0 0 C) :
      BlockCounts D (a+u) (b+v) (f+w)

/-- An efficient extremizer admits actual block splits realizing the counts. -/
theorem tight_partition (t : Tight A k) :
    ∃ a b f : ℕ, BlockCounts A a b f ∧ 3*a+4*b+7*f ≤ n ∧
      3*a+5*b+14*f = k ∧ 2^a*3^b*(24:ℤ)^f = best k := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    by_cases h : Joined A
    · rcases joined_types t h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨1,0,0,BlockCounts.three (triangle_equiv t h),by decide⟩
      · exact ⟨0,1,0,BlockCounts.four (theta_equiv t h),by decide⟩
      · exact ⟨0,0,1,BlockCounts.seven t.bin (seven_shape t h),by decide⟩
    obtain ⟨m,l,B,C,hm,hl,hn,hb,hc,he,hd,e,g,hbg⟩ := split_support_blocks A t.bin t.ne h
    obtain ⟨p,q,hk,hprod,hp,hq⟩ := tight_split t B C hn hb hc he hd
    have sub {d s : ℕ} {D : Matrix (Fin d) (Fin d) ℤ}
        (hbin : Binary D) (hds : s=0 ∧ edgeCount D=d ∧ D.det ≠ 0 ∨ Tight D s)
        (hlt : d<n) :
        ∃ a b f : ℕ, BlockCounts D a b f ∧ 3*a+4*b+7*f ≤ d ∧
          3*a+5*b+14*f = s ∧ 2^a*3^b*(24:ℤ)^f = best s := by
      rcases hds with ⟨rfl,hdc,hne⟩ | ts
      · have hr := units_at_zero hbin hne hdc
        have hc' : ∀ j, columnDegree D j = 1 :=
          units_at_zero (A := D.transpose) (binary_transpose D hbin) (by rwa [det_transpose])
            (by rwa [edgeCount_transpose])
        exact ⟨0,0,0,BlockCounts.units hbin hr hc',by omega,by decide⟩
      · exact ih d hlt ts
    obtain ⟨a,b,f,hB,ho,hcost,hdet⟩ := sub hb hp (by omega)
    obtain ⟨u,v,w,hC,ho',hcost',hdet'⟩ := sub hc hq (by omega)
    refine ⟨a+u,b+v,f+w,BlockCounts.split hB hC e g hbg,by omega,by omega,?_⟩
    rw [← hprod, ← hdet, ← hdet', pow_add, pow_add, pow_add]
    ring

theorem tight_counts (t : Tight A k) :
    ∃ a b f : ℕ, 3*a+4*b+7*f ≤ n ∧ 3*a+5*b+14*f = k ∧
      2^a*3^b*(24:ℤ)^f = best k := by
  obtain ⟨a,b,f,_,h⟩ := tight_partition t
  exact ⟨a,b,f,h⟩

end SparseDet
