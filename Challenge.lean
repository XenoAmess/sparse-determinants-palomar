module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section
/- Statement interface for the preprint. Only Solution imports the proofs.
   SparseComponent interfaces © 2026 John Tripodo, MIT, see SparseComponent/LICENSE. -/
namespace SparseComponent -- SparseComponent.Energy
open Finset
variable {ι : Type*} [Fintype ι]
def Connected (B : ι → ι → ℤ) (i j : ι) : Prop :=
  Relation.ReflTransGen (fun a b => B a b ≠ 0) i j
end SparseComponent
namespace SparseComponent -- SparseComponent.Gram
open Finset
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
def Binary (A : ι → κ → ℤ) : Prop := ∀ i k, A i k = 0 ∨ A i k = 1
def rowDegree (A : ι → κ → ℤ) (i : ι) : ℤ := ∑ k, A i k
def columnDegree (A : ι → κ → ℤ) (k : κ) : ℤ := ∑ i, A i k
def gram (A : ι → κ → ℤ) (i j : ι) : ℤ := ∑ k, A i k * A j k
noncomputable def component (A : ι → κ → ℤ) (i : ι) : Finset ι :=
  @Finset.filter ι (Connected (gram A) i) (Classical.decPred _) univ
end SparseComponent
namespace SparseComponent.TotalOnes -- SparseComponent.TotalOnes.MatrixDefs
open Finset Matrix
variable {ι : Type*} [Fintype ι]
def edgeCount (A : Matrix ι ι ℤ) : ℤ := ∑ i, rowDegree A i
end SparseComponent.TotalOnes
namespace SparseComponent.TotalOnes -- SparseComponent.TotalOnes.Constants
open Real
noncomputable def curvature : ℝ := ((7 : ℝ)/2 - log (9/2)) / 49
noncomputable def edgeSlope : ℝ := 1/12 + 5*curvature/2
noncomputable def fanoRate : ℝ := log 24 / 7
end SparseComponent.TotalOnes
namespace SparseComponent.TotalOnes -- SparseComponent.TotalOnes.LaplacePeeling
open Finset Matrix
variable {n : ℕ}
def laplaceMinor (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (i j : Fin (n+1)) : Matrix (Fin n) (Fin n) ℤ :=
  A.submatrix i.succAbove j.succAbove
end SparseComponent.TotalOnes
namespace SparseDet -- SparseDet.Base
open Finset Matrix SparseComponent SparseComponent.TotalOnes
def best (k : ℕ) : ℤ :=
  if k % 3 = 2 ∧ 5 ≤ k then 3 * 2 ^ ((k - 5) / 3)
  else if k % 3 = 1 ∧ 10 ≤ k then 9 * 2 ^ ((k - 10) / 3)
  else 2 ^ (k / 3)
def BoundAt (n : ℕ) : Prop :=
  ∀ (A : Matrix (Fin n) (Fin n) ℤ), Binary A →
    ∀ k : ℕ, edgeCount A ≤ (n : ℤ) + k → |A.det| ≤ best k
end SparseDet
namespace SparseDet -- SparseDet.Construct
open Finset Matrix SparseComponent SparseComponent.TotalOnes
def Realizes (n k : ℕ) (d : ℤ) : Prop :=
  ∃ A : Matrix (Fin n) (Fin n) ℤ, Binary A ∧ edgeCount A = (n : ℤ) + k ∧ |A.det| = d
theorem pad (n : ℕ) : Realizes n 0 1 := by sorry
theorem Realizes.add {n m k l : ℕ} {d e : ℤ} (h : Realizes n k d) (g : Realizes m l e) : Realizes (n+m) (k+l)
    (d*e) := by sorry
theorem Realizes.repeat {n k : ℕ} {d : ℤ} (h : Realizes n k d) (a : ℕ) : Realizes (n*a) (k*a) (d^a) := by
    sorry
def triangle : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1,1,0; 0,1,1; 1,0,1]
def theta : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0,1,1,1; 1,1,0,0; 1,0,1,0; 1,0,0,1]
theorem triangle_data : Binary triangle ∧ edgeCount triangle = 6 ∧ |triangle.det| = 2 := by sorry
theorem triangle_realizes : Realizes 3 3 2 := by sorry
theorem theta_data : Binary theta ∧ edgeCount theta = 9 ∧ |theta.det| = 3 := by sorry
theorem theta_realizes : Realizes 4 5 3 := by sorry
theorem construct (a b n : ℕ) (h : 3*a+4*b ≤ n) : Realizes n (3*a+5*b) (2^a*3^b) := by sorry
end SparseDet
namespace SparseDet -- SparseDet.Arithmetic
open Finset Matrix SparseComponent SparseComponent.TotalOnes
theorem edge_ge_of_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : Binary A) (hdet : A.det ≠ 0) : (n : ℤ) ≤
    edgeCount A := by sorry
theorem best_pos (k : ℕ) : 0 < best k := by sorry
theorem best_period (k : ℕ) (hk : 8 ≤ k) : best (k+3) = 2 * best k := by sorry
theorem best_mono : Monotone best := by sorry
theorem best_three (k : ℕ) (hk : 3 ≤ k) : best (k-3) + best (k-3) ≤ best k := by sorry
theorem best_pair (k : ℕ) (hk : 5 ≤ k) : best (k-2) + best (k-5) ≤ best k := by sorry
end SparseDet
namespace SparseDet -- SparseDet.LowMinors
open Finset Matrix SparseComponent SparseComponent.TotalOnes
variable {n : ℕ}
theorem general_edgeCount_minor (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (i j : Fin (n+1)) : edgeCount
    (laplaceMinor A i j) = edgeCount A - rowDegree A i - columnDegree A j + A i j := by sorry
theorem det_row_difference_le (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (hA : Binary A) (i u : Fin (n+1)) (hne :
    i ≠ u) (b : ℤ) (hb : ∀ j, |(laplaceMinor A i j).det| ≤ b) : |A.det| ≤ (rowDegree A i + rowDegree A u - 2 *
    gram A i u) * b := by sorry
end SparseDet
namespace SparseDet -- SparseDet.Low
open Finset Matrix SparseComponent SparseComponent.TotalOnes
variable {n : ℕ}
def remainderBound (k t : ℕ) : ℤ := if t ≤ k then best (k-t) else 0
theorem remainder_three (k : ℕ) : remainderBound k 3 + remainderBound k 3 ≤ best k := by sorry
theorem remainder_pair (k : ℕ) : remainderBound k 2 + remainderBound k 5 ≤ best k := by sorry
theorem remaining_budget (B : Matrix (Fin n) (Fin n) ℤ) (hb : Binary B) (ih : BoundAt n) (k t : ℕ) (he :
    edgeCount B ≤ (n : ℤ) + k - t) : |B.det| ≤ remainderBound k t := by sorry
theorem second_neighbor (A : Matrix (Fin n) (Fin n) ℤ) (hA : Binary A) (i j : Fin n) (hd : rowDegree A i = 2)
    (hij : A i j = 1) : ∃ v, v ≠ j ∧ A i v = 1 := by sorry
theorem two_neighbors_only (A : Matrix (Fin n) (Fin n) ℤ) (hA : Binary A) (i j v : Fin n) (hd : rowDegree A i
    = 2) (hvj : v ≠ j) (hij : A i j = 1) (hiv : A i v = 1) (w : Fin n) (hwj : w ≠ j) (hwv : w ≠ v) : A i w = 0
    := by sorry
theorem pair_expansion (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (hA : Binary A) (i j v : Fin (n+1)) (hd :
    rowDegree A i = 2) (hvj : v ≠ j) (hij : A i j = 1) (hiv : A i v = 1) : |A.det| ≤ |(laplaceMinor A i
    j).det| + |(laplaceMinor A i v).det| := by sorry
theorem unit_step (B : Matrix (Fin n) (Fin n) ℤ) (hb : Binary B) (ih : ∀ m < n, BoundAt m) (x y : Fin n) (hxy
    : B x y = 1) (hr : rowDegree B x = 1) (k t : ℕ) (he : edgeCount B - columnDegree B y ≤ (n : ℤ) - 1 + k -
    t) : |B.det| ≤ remainderBound k t := by sorry
theorem forced_branch (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (hA : Binary A) (ih : ∀ m < n+1, BoundAt m) (i j
    u v : Fin (n+1)) (hui : u ≠ i) (hvj : v ≠ j) (hi : rowDegree A i = 2) (hj : columnDegree A j = 2) (hij : A
    i j = 1) (hiv : A i v = 1) (huj : A u j = 1) (k t : ℕ) (he : edgeCount A ≤ ((n+1 : ℕ) : ℤ) + k) (ht : (t :
    ℤ) ≤ columnDegree A v + rowDegree A u - 1 - A u v) : |(laplaceMinor A i v).det| ≤ remainderBound k t := by
    sorry
theorem square_branch (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (hA : Binary A) (ih : ∀ m < n+1, BoundAt m) (i j
    u v : Fin (n+1)) (hui : u ≠ i) (hvj : v ≠ j) (hi : rowDegree A i = 2) (hj : columnDegree A j = 2) (hij : A
    i j = 1) (hiv : A i v = 1) (huj : A u j = 1) (huv : A u v = 1) (k : ℕ) (he : edgeCount A ≤ ((n+1 : ℕ) : ℤ)
    + k) : |A.det| ≤ best k := by sorry
theorem middle_line (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (hA : Binary A) (ih : ∀ m < n+1, BoundAt m) (hd : ∀
    i, 2 ≤ rowDegree A i) (i j v : Fin (n+1)) (hvj : v ≠ j) (hi : rowDegree A i = 2) (hj : columnDegree A j =
    2) (hv : columnDegree A v = 2) (hij : A i j = 1) (hiv : A i v = 1) (k : ℕ) (he : edgeCount A ≤ ((n+1 : ℕ)
    : ℤ) + k) : |A.det| ≤ best k := by sorry
theorem adjacent_lines (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (hA : Binary A) (ih : ∀ m < n+1, BoundAt m) (hd
    : ∀ i, 2 ≤ rowDegree A i) (hc : ∀ j, 2 ≤ columnDegree A j) (i j v : Fin (n+1)) (hvj : v ≠ j) (hi :
    rowDegree A i = 2) (hj : columnDegree A j = 2) (hij : A i j = 1) (hiv : A i v = 1) (k : ℕ) (he : edgeCount
    A ≤ ((n+1 : ℕ) : ℤ) + k) : |A.det| ≤ best k := by sorry
theorem low_bound (ih : ∀ m < n, BoundAt m) (A : Matrix (Fin n) (Fin n) ℤ) (hA : Binary A) (hdet : A.det ≠ 0)
    (hd : ∀ i, 2 ≤ rowDegree A i) (hc : ∀ j, 2 ≤ columnDegree A j) (h : ∃ i, rowDegree A i = 2) (k : ℕ) (he :
    edgeCount A ≤ (n:ℤ) + k) : |A.det| ≤ best k := by sorry
end SparseDet
namespace SparseComponent -- SparseComponent.Partition
open Finset
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
noncomputable def components (A : ι → κ → ℤ) : Finset (Finset ι) := by
  classical
  exact univ.image (component A)
end SparseComponent
namespace SparseComponent -- SparseComponent.Cycles
open Finset
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [LinearOrder ι]
def chooseTwo (b : ℤ) : ℤ := b * (b - 1) / 2
def cycleWeight (A : ι → κ → ℤ) (i j : ι) : ℤ :=
  if i < j then chooseTwo (gram A i j) else 0
def cycleCount (A : ι → κ → ℤ) : ℤ := ∑ i, ∑ j, cycleWeight A i j
end SparseComponent
namespace SparseComponent -- SparseComponent.Plane
open Finset
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [LinearOrder ι]
def PlaneRows (A : ι → κ → ℤ) (r : ℤ) (C : Finset ι) : Prop :=
  (C.card : ℤ) = r ^ 2 - r + 1 ∧
    ∀ i ∈ C, ∀ j ∈ C, gram A i j = if i = j then r else 1
end SparseComponent
namespace SparseComponent -- SparseComponent.Spectrum
set_option backward.isDefEq.respectTransparency false
open Finset Matrix
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [LinearOrder ι]
def realMatrix (A : Matrix ι ι ℤ) : Matrix ι ι ℝ := Matrix.of (fun i j => (A i j : ℝ))
def realGram (A : Matrix ι ι ℤ) : Matrix ι ι ℝ := Matrix.of (fun i j => (gram A i j : ℝ))
theorem realGram_eq (A : Matrix ι ι ℤ) : realGram A = realMatrix A * (realMatrix A).transpose := by
  ext i j
  simp [realGram, realMatrix, gram, Matrix.mul_apply]
theorem realGram_posSemidef (A : Matrix ι ι ℤ) : (realGram A).PosSemidef := by
  rw [realGram_eq, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_self_mul_conjTranspose _
noncomputable def eigenvalues (A : Matrix ι ι ℤ) : ι → ℝ :=
  (realGram_posSemidef A).isHermitian.eigenvalues
end SparseComponent
namespace SparseComponent.TotalOnes -- SparseComponent.TotalOnes.MinimumDegree
open Finset Matrix Real
variable {ι : Type*} [Fintype ι] [LinearOrder ι]
theorem minimum_degree_log_bound (A : Matrix ι ι ℤ) (hA : Binary A) (hdet : A.det ≠ 0) (hd : ∀ i, 2 ≤
    rowDegree A i) (hc : ∀ j, 2 ≤ columnDegree A j) : log |(A.det:ℝ)| ≤ (Fintype.card ι:ℝ)*fanoRate +
    edgeSlope*((edgeCount A:ℝ)-3*(Fintype.card ι:ℝ)) := by sorry
end SparseComponent.TotalOnes
namespace SparseDet -- SparseDet.Dense
open Finset Matrix Real SparseComponent SparseComponent.TotalOnes
-- Name the four numeral instances explicitly to preserve their names across file boundaries.
theorem deficit._proof_1 : Nat.AtLeastTwo (4 + 1) := @Nat.instAtLeastTwoHAddOfNat 4 (@Nat.instNeZeroSucc 3)
theorem deficit._proof_2 : Nat.AtLeastTwo (1 + 1) := @Nat.instAtLeastTwoHAddOfNat 1 (@Nat.instNeZeroSucc 0)
theorem deficit._proof_3 : Nat.AtLeastTwo (2 + 1) := @Nat.instAtLeastTwoHAddOfNat 2 (@Nat.instNeZeroSucc 1)
theorem deficit._proof_4 : Nat.AtLeastTwo (20 + 1) := @Nat.instAtLeastTwoHAddOfNat 20 (@Nat.instNeZeroSucc 19)
-- (5 * log 2 - 3 * log 3) / 21
noncomputable def deficit : ℝ :=
  ((@OfNat.ofNat ℝ (nat_lit 5) (@instOfNatAtLeastTwo ℝ (nat_lit 5) Real.instNatCast deficit._proof_1)) *
    log (@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast deficit._proof_2)) -
   (@OfNat.ofNat ℝ (nat_lit 3) (@instOfNatAtLeastTwo ℝ (nat_lit 3) Real.instNatCast deficit._proof_3)) *
    log (@OfNat.ofNat ℝ (nat_lit 3) (@instOfNatAtLeastTwo ℝ (nat_lit 3) Real.instNatCast deficit._proof_3))) /
  (@OfNat.ofNat ℝ (nat_lit 21) (@instOfNatAtLeastTwo ℝ (nat_lit 21) Real.instNatCast deficit._proof_4))
theorem deficit_pos : 0 < deficit := by sorry
theorem dense_slope : edgeSlope ≤ log 2 / 3 - 5 * deficit := by sorry
theorem dense_log (n s : ℕ) : (n : ℝ) * fanoRate + edgeSlope * s ≤ ((2*n + s : ℕ) : ℝ) * log 2 / 3 - ((n + 5*s
    : ℕ) : ℝ) * deficit := by sorry
theorem dense_regular_round (k t : ℕ) (h0 : k % 3 = 0 ∨ (k % 3 = 2 ∧ 5 ≤ k ∧ 7 ≤ t) ∨ (k % 3 = 1 ∧ 10 ≤ k ∧ 14
    ≤ t)) : (k : ℝ) * log 2 / 3 - (t : ℝ) * deficit ≤ log (best k : ℝ) := by sorry
theorem log_successor_gap {x : ℝ} (hx : 0 < x) : log x + 1 / (x + 1) ≤ log (x + 1) := by sorry
theorem dense_exception_round (k t : ℕ) (h : (k = 7 ∧ t = 8) ∨ (k = 8 ∧ t = 4) ∨ (k = 10 ∧ t = 5) ∨ (k = 13 ∧
    t = 11)) : (k : ℝ) * log 2 / 3 - (t : ℝ) * deficit < log ((best k : ℝ) + 1) := by sorry
theorem dense_log_round (n s : ℕ) (hn : (n = 0 ∧ s = 0) ∨ 3 ≤ n) (exc : (n = 8 ∨ n = 11) → s ≠ 0) : (n : ℝ) *
    fanoRate + edgeSlope * s < log ((best (2*n+s) : ℝ) + 1) := by sorry
theorem dense_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : Binary A) (hdet : A.det ≠ 0) (hd : ∀ i, 3 ≤
    rowDegree A i) (hc : ∀ j, 3 ≤ columnDegree A j) (exc : (n = 8 ∨ n = 11) → edgeCount A ≠ 3 * (n:ℤ)) (k : ℕ)
    (he : edgeCount A ≤ (n:ℤ) + k) : |A.det| ≤ best k := by sorry
end SparseDet
namespace SparseDet -- SparseDet.Cubic
open Finset Matrix SparseComponent SparseComponent.TotalOnes Real
variable {n : ℕ}
theorem cubic_cap (A : Matrix (Fin n) (Fin n) ℤ) (hA : Binary A) (hd : ∀ i, rowDegree A i = 3) (hc : ∀ j,
    columnDegree A j = 3) (hn : n ≤ 11) (lin : ∀ i j, i ≠ j → gram A i j ≤ 1) (i : Fin n) (hi : eigenvalues A
    i ≠ 9) : eigenvalues A i ≤ 6 := by sorry
theorem small_log (x : ℝ) (hx : 0 < x) (h : x ≠ 9 → x ≤ 6) : log x ≤ log 2 + (x - 2) / 2 - 7 / 125 * (x - 2)^2
    + (if x = 9 then 2 * log 3 - log 2 - 189 / 250 else 0) := by sorry
theorem cubic_moments (A : Matrix (Fin n) (Fin n) ℤ) (hA : Binary A) (hd : ∀ i, rowDegree A i = 3) (hc : ∀ j,
    columnDegree A j = 3) : (∑ i, (eigenvalues A i - 2)) = n ∧ (∑ i, (eigenvalues A i - 2)^2) = 7 * (n : ℝ) +
    4 * (cycleCount A : ℝ) := by sorry
theorem cubic_logs (A : Matrix (Fin n) (Fin n) ℤ) (hne : A.det ≠ 0) : ∑ i, log (eigenvalues A i) = 2 * log
    |(A.det : ℝ)| := by sorry
theorem small_log_sum (x : Fin n → ℝ) (hn : n ≤ 11) (hx : ∀ i, 0 < x i) (h : ∀ i, x i ≠ 9 → x i ≤ 6) (hs : ∑
    i, (x i - 2) = n) (hsq : ∑ i, (x i - 2)^2 = 7 * (n : ℝ)) : ∑ i, log (x i) ≤ ((n : ℝ) - 1) * log 2 + 2 *
    log 3 + 27 * ((n : ℝ) - 7) / 250 := by sorry
theorem cubic_small_strict {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : Binary A) (hd : ∀ i, rowDegree A i =
    3) (hc : ∀ j, columnDegree A j = 3) (hn : n = 8 ∨ n = 11) (lin : ∀ i j, i ≠ j → gram A i j ≤ 1) : |A.det|
    < best (2*n) := by sorry
theorem cubic_small {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : Binary A) (hd : ∀ i, rowDegree A i = 3) (hc :
    ∀ j, columnDegree A j = 3) (hn : n = 8 ∨ n = 11) (lin : ∀ i j, i ≠ j → gram A i j ≤ 1) : |A.det| ≤ best
    (2*n) := by sorry
end SparseDet
namespace SparseDet -- SparseDet.Upper
open Finset Matrix SparseComponent SparseComponent.TotalOnes
variable {n : ℕ}
theorem peel_one (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (hA : Binary A) (ih : BoundAt n) (i : Fin (n+1)) (hi :
    rowDegree A i = 1) (k : ℕ) (he : edgeCount A ≤ ((n+1 : ℕ) : ℤ) + k) : |A.det| ≤ best k := by sorry
theorem cubic_overlap (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (hA : Binary A) (ih : BoundAt n) (hd : ∀ i,
    rowDegree A i = 3) (hc : ∀ j, columnDegree A j = 3) (i u : Fin (n+1)) (hne : i ≠ u) (hs : 2 ≤ gram A i u)
    (k : ℕ) (hk : 4 ≤ k) (he : edgeCount A ≤ ((n+1 : ℕ) : ℤ) + k) : |A.det| ≤ best k := by sorry
theorem all_three (A : Matrix (Fin n) (Fin n) ℤ) (hd : ∀ i, 3 ≤ rowDegree A i) (he : edgeCount A = 3 * (n:ℤ))
    : ∀ i, rowDegree A i = 3 := by sorry
theorem high_bound (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (hA : Binary A) (ih : BoundAt n) (hdet : A.det ≠ 0)
    (hd : ∀ i, 3 ≤ rowDegree A i) (hc : ∀ j, 3 ≤ columnDegree A j) (k : ℕ) (he : edgeCount A ≤ ((n+1 : ℕ) : ℤ)
    + k) : |A.det| ≤ best k := by sorry
theorem upper (n : ℕ) : BoundAt n := by sorry
end SparseDet
namespace SparseDet -- SparseDet.Maximum
open Finset Matrix SparseComponent SparseComponent.TotalOnes
variable {n k : ℕ}
theorem Realizes.padTo {d : ℤ} (h : Realizes n k d) {m : ℕ} (le : n ≤ m) : Realizes m k d := by sorry
theorem one_extra : Realizes 2 1 1 := by sorry
theorem two_extra : Realizes 3 2 1 := by sorry
theorem four_extra : Realizes 4 4 2 := by sorry
theorem attain_exact (h : k ≤ n) (h1 : k = 1 → 2 ≤ n) (h2 : k = 2 → 3 ≤ n) : Realizes n k (best k) := by sorry
theorem attain (h : k ≤ n) : ∃ A : Matrix (Fin n) (Fin n) ℤ, Binary A ∧ edgeCount A ≤ (n:ℤ) + k ∧ |A.det| =
    best k := by sorry
theorem exact_maximum (n k : ℕ) (h : k ≤ n) : IsGreatest {d : ℤ | ∃ A : Matrix (Fin n) (Fin n) ℤ, Binary A ∧
    edgeCount A ≤ (n:ℤ) + k ∧ |A.det| = d} (best k) := by sorry
theorem prescribed_maximum (n k : ℕ) (h : k ≤ n) (hn : 3 ≤ n) : IsGreatest {d : ℤ | Realizes n k d} (best k)
    := by sorry
theorem best_mul (k l : ℕ) : best k * best l ≤ best (k+l) := by sorry
end SparseDet
namespace SparseDet -- SparseDet.RigidBase
open Finset Matrix SparseComponent SparseComponent.TotalOnes
variable {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
def Efficient (k : ℕ) : Prop := k = 3 ∨ k = 5 ∨ k = 6 ∨ 8 ≤ k
def Joined {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ r c : Fin n → Prop, (∀ i j, A i j = 1 → (r i ↔ c j)) → ∀ i j, r i ↔ c j
structure Tight {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) : Prop where
  bin : Binary A
  cost : edgeCount A = (n : ℤ) + k
  eq : |A.det| = best k
  eff : Efficient k
theorem Tight.ne (t : Tight A k) : A.det ≠ 0 := by sorry
theorem Tight.tr (t : Tight A k) : Tight A.transpose k := by sorry
theorem Joined.tr (j : Joined A) : Joined A.transpose := by sorry
def HasTwo {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) : Prop :=
  ∃ j, A i j = 1 ∧ columnDegree A j = 2
def Center {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) : Prop :=
  rowDegree A i = 2 ∧ ∀ j, A i j = 1 → columnDegree A j = 2
end SparseDet
namespace SparseDet -- SparseDet.Strict
open Finset Matrix SparseComponent SparseComponent.TotalOnes
theorem best_strict {k : ℕ} (hk : Efficient k) : best (k-1) < best k := by sorry
theorem best_strict_four {k : ℕ} (hk : Efficient k) : remainderBound k 3 + remainderBound k 4 < best k := by
    sorry
theorem best_strict_six {k : ℕ} (hk : Efficient k) : remainderBound k 2 + remainderBound k 6 < best k := by
    sorry
theorem Tight.unit {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (t : Tight A k) (i j : Fin n) (hi : rowDegree A i
    = 1) (hij : A i j = 1) : columnDegree A j = 1 := by sorry
end SparseDet
namespace SparseDet -- SparseDet.Connectivity
open Finset Matrix SparseComponent SparseComponent.TotalOnes
theorem support_balance {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : Binary A) (hne : A.det ≠ 0) (r c : Fin n
    → ℕ) (h : ∀ i j, A i j = 1 → r i = c j) : ∑ i, r i = ∑ j, c j := by sorry
theorem joined_minor {n : ℕ} {A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ} (hA : Binary A) (h : Joined A) (i j u v :
    Fin (n+1)) (hui : u ≠ i) (hvj : v ≠ j) (hi : rowDegree A i = 2) (hj : columnDegree A j = 2) (hij : A i j =
    1) (hiv : A i v = 1) (huj : A u j = 1) (h1 : (laplaceMinor A i j).det ≠ 0) (h2 : (laplaceMinor A i v).det
    ≠ 0) : Joined (laplaceMinor A i j) := by sorry
theorem joined_min {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (t : Tight A k) (h : Joined A) (i : Fin n) : 2 ≤
    rowDegree A i := by sorry
end SparseDet
namespace SparseDet -- SparseDet.Split
open Finset Matrix SparseComponent SparseComponent.TotalOnes
theorem colour_card {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : Binary A) (hne : A.det ≠ 0) (r c : Fin n →
    Prop) [DecidablePred r] [DecidablePred c] (h : ∀ i j, A i j = 1 → (r i ↔ c j)) : Fintype.card {j // c j} =
    Fintype.card {i // r i} := by sorry
theorem split_support_blocks {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : Binary A) (hne : A.det ≠ 0) (h : ¬
    Joined A) : ∃ (a b : ℕ) (B : Matrix (Fin a) (Fin a) ℤ) (C : Matrix (Fin b) (Fin b) ℤ), 0 < a ∧ 0 < b ∧ n =
    a + b ∧ Binary B ∧ Binary C ∧ edgeCount A = edgeCount B + edgeCount C ∧ |A.det| = |B.det| * |C.det| ∧ ∃ e
    f : Fin a ⊕ Fin b ≃ Fin n, A.submatrix e f = fromBlocks B 0 0 C := by sorry
theorem split_support {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : Binary A) (hne : A.det ≠ 0) (h : ¬ Joined
    A) : ∃ (a b : ℕ) (B : Matrix (Fin a) (Fin a) ℤ) (C : Matrix (Fin b) (Fin b) ℤ), 0 < a ∧ 0 < b ∧ n = a + b
    ∧ Binary B ∧ Binary C ∧ edgeCount A = edgeCount B + edgeCount C ∧ |A.det| = |B.det| * |C.det| := by sorry
end SparseDet
namespace SparseDet -- SparseDet.Neighbor
open Finset Matrix SparseComponent SparseComponent.TotalOnes
variable {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
theorem efficient_cost (hA : Binary A) (hk : Efficient k) (he : edgeCount A ≤ (n : ℤ) + k) (heq : |A.det| =
    best k) : edgeCount A = (n : ℤ) + k := by sorry
theorem no_square_two (t : Tight A k) (i u j v : Fin n) (hui : u ≠ i) (hvj : v ≠ j) (hi : rowDegree A i = 2)
    (hij : A i j = 1) (hiv : A i v = 1) (huj : A u j = 1) (huv : A u v = 1) : False := by sorry
theorem rowDegree_minor {B : Matrix (Fin (n+1)) (Fin (n+1)) ℤ} (i j : Fin (n+1)) (a : Fin n) : rowDegree B
    (i.succAbove a) = B (i.succAbove a) j + rowDegree (laplaceMinor B i j) a := by sorry
theorem columnDegree_minor {B : Matrix (Fin (n+1)) (Fin (n+1)) ℤ} (i j : Fin (n+1)) (b : Fin n) : columnDegree
    B (j.succAbove b) = B i (j.succAbove b) + columnDegree (laplaceMinor B i j) b := by sorry
theorem two_neighbor (t : Tight A k) (i : Fin n) (hi : rowDegree A i = 2) : HasTwo A i := by sorry
end SparseDet
namespace SparseDet -- SparseDet.Cycle
open Finset Matrix SparseComponent SparseComponent.TotalOnes
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
theorem cycle_bound (hA : Binary A) (h : Joined A) (hd : ∀ i, rowDegree A i = 2) (hc : ∀ j, columnDegree A j =
    2) (q : Fin n) : |A.det| ≤ 2 := by sorry
theorem cycle_eq {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (t : Tight A k) (h : Joined A) (hd : ∀ i, rowDegree
    A i = 2) (hc : ∀ j, columnDegree A j = 2) : n = 3 ∧ k = 3 := by sorry
end SparseDet
namespace SparseDet -- SparseDet.Center
open Finset Matrix SparseComponent SparseComponent.TotalOnes
variable {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
theorem center_step (t : Tight A k) (hd : ∀ i, 2 ≤ rowDegree A i) (i j : Fin n) (hi : Center A i) (hij : A i j
    = 1) : Center A.transpose j := by sorry
theorem center_degrees (t : Tight A k) (h : Joined A) (hd : ∀ i, 2 ≤ rowDegree A i) (hc : ∀ j, 2 ≤
    columnDegree A j) (i : Fin n) (hi : Center A i) : (∀ u, rowDegree A u = 2) ∧ ∀ j, columnDegree A j = 2 :=
    by sorry
theorem center_eq (t : Tight A k) (h : Joined A) (hd : ∀ i, 2 ≤ rowDegree A i) (hc : ∀ j, 2 ≤ columnDegree A
    j) (i : Fin n) (hi : Center A i) : n = 3 ∧ k = 3 := by sorry
end SparseDet
namespace SparseDet -- SparseDet.DenseSpecial
open Finset Matrix SparseComponent SparseComponent.TotalOnes
variable {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
theorem exclude_overlap (t : Tight A k) (hc : ∀ j, 3 ≤ columnDegree A j) (hk : 2 * best (k-4) < best k) (i u :
    Fin n) (hi : rowDegree A i = 3) (hu : rowDegree A u = 3) (hne : i ≠ u) : gram A i u ≤ 1 := by sorry
theorem triples_bound (S : Finset (Fin n)) (hA : Binary A) (hS : ∀ i ∈ S, rowDegree A i = 3) (h : ∀ i ∈ S, ∀ u
    ∈ S, i ≠ u → gram A i u ≤ 1) : (S.card : ℤ) * (13 - S.card) ≤ 6 * n := by sorry
theorem no_tiny_eq {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (t : Tight A k) (hd : ∀ i, 3 ≤ rowDegree A i) (hc
    : ∀ j, 3 ≤ columnDegree A j) (h : (n=3 ∧ k=7) ∨ (n=4 ∧ k=8) ∨ (n=5 ∧ k=10) ∨ (n=6 ∧ k=13)) : False := by
    sorry
theorem no_cubic_eq {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (t : Tight A k) (hd : ∀ i, 3 ≤ rowDegree A i) (hc
    : ∀ j, 3 ≤ columnDegree A j) (h : (n=8 ∨ n=11) ∧ k=2*n) : False := by sorry
end SparseDet
namespace SparseComponent -- SparseComponent.GlobalExtraction
open Finset Matrix
variable {ι : Type*} [Fintype ι] [LinearOrder ι]
noncomputable def supportColumns (A : Matrix ι ι ℤ) (C : Finset ι) : Finset ι := by
  classical
  exact univ.filter (fun k => ∃ i ∈ C, A i k = 1)
end SparseComponent
namespace SparseComponent.TotalOnes -- SparseComponent.TotalOnes.FanoEquality
open Finset Matrix Real
variable {ι : Type*} [Fintype ι] [LinearOrder ι]
structure FanoBlockDecomposition (A : Matrix ι ι ℤ) : Prop where
  rows_cover : (components A).biUnion id = univ
  columns_cover : (components A).biUnion (supportColumns A) = univ
  rows_disjoint : (↑(components A) : Set (Finset ι)).PairwiseDisjoint id
  columns_disjoint :
    (↑(components A) : Set (Finset ι)).PairwiseDisjoint (supportColumns A)
  blocks : ∀ C ∈ components A,
    C.card = 7 ∧ (supportColumns A C).card = 7 ∧
    (∀ i ∈ C, ∀ j ∈ C,
      (∑ k ∈ supportColumns A C, A i k * A j k) =
        (if i = j then (2 : ℤ) else 0) + 1) ∧
    (∀ i ∈ C, ∀ k ∉ supportColumns A C, A i k = 0) ∧
    (∀ i ∉ C, ∀ k ∈ supportColumns A C, A i k = 0)
end SparseComponent.TotalOnes
namespace SparseComponent.TotalOnes -- SparseComponent.TotalOnes.TotalOnes
open Finset Matrix Real
theorem determinant_total_ones (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (hA : Binary A) : |(A.det:ℝ)| ≤ exp
    ((n:ℝ)*fanoRate+edgeSlope*((edgeCount A:ℝ)-3*(n:ℝ))) := by sorry
theorem determinant_total_ones_equality_iff (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (hA : Binary A) :
    |(A.det:ℝ)| = exp ((n:ℝ)*fanoRate+edgeSlope*((edgeCount A:ℝ)-3*(n:ℝ))) ↔ FanoBlockDecomposition A := by
    sorry
end SparseComponent.TotalOnes
namespace SparseDet -- SparseDet.DenseEq
open Finset Matrix Real SparseComponent SparseComponent.TotalOnes
theorem dense_required_loss {n k s : ℕ} (hn : 3 ≤ n) (hk : k = 2*n+s) (tiny : ¬ ((n = 3 ∧ k = 7) ∨ (n = 4 ∧ k
    = 8) ∨ (n = 5 ∧ k = 10) ∨ (n = 6 ∧ k = 13))) (cubic : ¬ ((n = 8 ∨ n = 11) ∧ k = 2*n)) : k % 3 = 0 ∨ (k % 3
    = 2 ∧ 5 ≤ k ∧ 7 ≤ n+5*s) ∨ (k % 3 = 1 ∧ 10 ≤ k ∧ 14 ≤ n+5*s) := by sorry
theorem dense_loss_exact {k l : ℕ} (hp : 0 < l) (h : k % 3 = 0 ∨ (k % 3 = 2 ∧ 5 ≤ k ∧ 7 ≤ l) ∨ (k % 3 = 1 ∧ 10
    ≤ k ∧ 14 ≤ l)) (he : log (best k : ℝ) ≤ (k : ℝ) * log 2 / 3 - (l : ℝ) * deficit) : l = 7 ∨ l = 14 := by
    sorry
theorem tight_dense_cost {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (t : Tight A k) (hd : ∀ i, 3 ≤ rowDegree A
    i) : 3 ≤ n ∧ 2*n ≤ k := by sorry
theorem dense_eq_main {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (t : Tight A k) (hd : ∀ i, 3 ≤ rowDegree A i)
    (tiny : ¬ ((n = 3 ∧ k = 7) ∨ (n = 4 ∧ k = 8) ∨ (n = 5 ∧ k = 10) ∨ (n = 6 ∧ k = 13))) (cubic : ¬ ((n = 8 ∨
    n = 11) ∧ k = 2*n)) : (n = 7 ∨ n = 14) ∧ FanoBlockDecomposition A := by sorry
theorem dense_eq {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (t : Tight A k) (hd : ∀ i, 3 ≤ rowDegree A i) (hc :
    ∀ j, 3 ≤ columnDegree A j) : (n = 7 ∨ n = 14) ∧ FanoBlockDecomposition A := by sorry
theorem dense_joined {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (t : Tight A k) (h : Joined A) (hd : ∀ i, 3 ≤
    rowDegree A i) (hc : ∀ j, 3 ≤ columnDegree A j) : n = 7 ∧ k = 14 ∧ PlaneRows A 3 univ := by sorry
end SparseDet
namespace SparseDet -- SparseDet.Rigidity
open Finset Matrix SparseComponent SparseComponent.TotalOnes
variable {n k : ℕ}
theorem after_pair {A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ} (t : Tight A k) (i j u : Fin (n+1)) (hui : u ≠ i)
    (hi : rowDegree A i = 2) (hij : A i j = 1) (huj : A u j = 1) (hu : rowDegree A u = 3) (tb : Tight
    (laplaceMinor A i j) (k-2)) (hb : Joined (laplaceMinor A i j)) : n = 3 ∧ k-2 = 3 := by sorry
theorem pair_sizes {A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ} (t : Tight A k) (h : Joined A) (i j u v : Fin (n+1))
    (hui : u ≠ i) (hvj : v ≠ j) (hi : rowDegree A i = 2) (hj : columnDegree A j = 2) (hij : A i j = 1) (hiv :
    A i v = 1) (huj : A u j = 1) (hu : 3 ≤ rowDegree A u) (hv : 3 ≤ columnDegree A v) : n+1 = 4 ∧ k = 5 := by
    sorry
theorem two_sizes {A : Matrix (Fin n) (Fin n) ℤ} (t : Tight A k) (h : Joined A) (i : Fin n) (hi : rowDegree A
    i = 2) : (n=3 ∧ k=3) ∨ (n=4 ∧ k=5) := by sorry
theorem joined_types {A : Matrix (Fin n) (Fin n) ℤ} (t : Tight A k) (h : Joined A) : (n=3 ∧ k=3) ∨ (n=4 ∧ k=5)
    ∨ (n=7 ∧ k=14) := by sorry
end SparseDet
namespace SparseDet -- SparseDet.Theta
open Finset Matrix SparseComponent SparseComponent.TotalOnes
theorem triangle_shape {A : Matrix (Fin 3) (Fin 3) ℤ} (t : Tight A 3) (h : Joined A) : (∀ i, rowDegree A i =
    2) ∧ (∀ j, columnDegree A j = 2) := by sorry
theorem theta_shape {A : Matrix (Fin 4) (Fin 4) ℤ} (t : Tight A 5) (h : Joined A) : ∃ i j, rowDegree A i = 3 ∧
    columnDegree A j = 3 ∧ A i j = 0 ∧ (∀ u, u ≠ i → rowDegree A u = 2 ∧ A u j = 1) ∧ (∀ v, v ≠ j →
    columnDegree A v = 2 ∧ A i v = 1) := by sorry
end SparseDet
namespace SparseDet -- SparseDet.Permute
open Finset Matrix SparseComponent SparseComponent.TotalOnes
theorem triangle_equiv {A : Matrix (Fin 3) (Fin 3) ℤ} (t : Tight A 3) (h : Joined A) : ∃ e f : Equiv.Perm (Fin
    3), A.submatrix e f = triangle := by sorry
theorem theta_equiv {A : Matrix (Fin 4) (Fin 4) ℤ} (t : Tight A 5) (h : Joined A) : ∃ e f : Equiv.Perm (Fin
    4), A.submatrix e f = theta := by sorry
end SparseDet
namespace SparseDet -- SparseDet.Fano
open Finset Matrix SparseComponent SparseComponent.TotalOnes
def fano : Matrix (Fin 7) (Fin 7) ℤ :=
  of fun i j => ![1,1,0,1,0,0,0] (j-i)
theorem fano_binary : Binary fano := by sorry
theorem fano_gram (i j : Fin 7) : gram fano i j = if i = j then 3 else 1 := by sorry
theorem plane_det (D : Matrix (Fin 7) (Fin 7) ℤ) (hgD : ∀ i j, gram D i j = if i = j then 3 else 1) : |D.det|
    = 24 := by sorry
theorem fano_det : |fano.det| = 24 := by sorry
theorem fano_realizes : Realizes 7 14 24 := by sorry
theorem construct_all (a b f n : ℕ) (h : 3*a + 4*b + 7*f ≤ n) : Realizes n (3*a + 5*b + 14*f) (2^a * 3^b *
    24^f) := by sorry
end SparseDet
namespace SparseDet -- SparseDet.Partition
open Finset Matrix SparseComponent SparseComponent.TotalOnes
variable {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
theorem tight_split {m l : ℕ} (t : Tight A k) (B : Matrix (Fin m) (Fin m) ℤ) (C : Matrix (Fin l) (Fin l) ℤ)
    (hn : n = m+l) (hb : Binary B) (hc : Binary C) (he : edgeCount A = edgeCount B + edgeCount C) (hd :
    |A.det| = |B.det| * |C.det|) : ∃ p q : ℕ, p+q = k ∧ best p * best q = best k ∧ (p = 0 ∧ edgeCount B = m ∧
    B.det ≠ 0 ∨ Tight B p) ∧ (q = 0 ∧ edgeCount C = l ∧ C.det ≠ 0 ∨ Tight C q) := by sorry
theorem units_at_zero (hA : Binary A) (hne : A.det ≠ 0) (he : edgeCount A = n) : ∀ i, rowDegree A i = 1 := by
    sorry
theorem seven_shape {A : Matrix (Fin 7) (Fin 7) ℤ} (t : Tight A 14) (h : Joined A) : PlaneRows A 3 univ := by
    sorry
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
theorem tight_partition (t : Tight A k) : ∃ a b f : ℕ, BlockCounts A a b f ∧ 3*a+4*b+7*f ≤ n ∧ 3*a+5*b+14*f =
    k ∧ 2^a*3^b*(24:ℤ)^f = best k := by sorry
theorem tight_counts (t : Tight A k) : ∃ a b f : ℕ, 3*a+4*b+7*f ≤ n ∧ 3*a+5*b+14*f = k ∧ 2^a*3^b*(24:ℤ)^f =
    best k := by sorry
end SparseDet
namespace SparseDet -- SparseDet.Products
open Matrix SparseComponent SparseComponent.TotalOnes
theorem product_iff (a b f : ℕ) : 2^a * 3^b * (24:ℤ)^f = best (3*a + 5*b + 14*f) ↔ b+f ≤ 2 := by sorry
end SparseDet
namespace SparseDet -- SparseDet.PartitionIff
open Finset Matrix SparseComponent SparseComponent.TotalOnes
variable {n k a b f : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
theorem abs_det_units (hb : Binary A) (hr : ∀ i, rowDegree A i = 1) (hc : ∀ j, columnDegree A j = 1) : |A.det|
    = 1 := by sorry
theorem reindexed_data {D : Matrix (Fin n) (Fin n) ℤ} (eqv : ∃ e f : Equiv.Perm (Fin n), A.submatrix e f = D)
    (hb : Binary D) : Binary A ∧ edgeCount A = edgeCount D ∧ |A.det| = |D.det| := by sorry
theorem BlockCounts.sound (h : BlockCounts A a b f) : Binary A ∧ 3*a+4*b+7*f ≤ n ∧ edgeCount A = (n : ℤ) +
    ↑(3*a+5*b+14*f) ∧ |A.det| = 2^a*3^b*(24:ℤ)^f := by sorry
theorem tight_iff_partition : Tight A k ↔ ∃ a b f : ℕ, BlockCounts A a b f ∧ 3*a+5*b+14*f=k ∧ 0 < k ∧ b+f ≤ 2
    := by sorry
end SparseDet
namespace SparseDet -- SparseDet.SquareFree
open Finset Matrix SparseComponent SparseComponent.TotalOnes
variable {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
def SquareFreeAtTwo (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ i u j v, u ≠ i → v ≠ j → rowDegree A i = 2 →
    A i j = 1 → A i v = 1 → A u j = 1 → A u v = 1 → False
theorem exclude_low_square (hbA : Binary A) (he : edgeCount A ≤ (n:ℤ) + k) (hd : best (k-2) < |A.det|) :
    SquareFreeAtTwo A := by sorry
theorem SquareFreeAtTwo.permute (h : SquareFreeAtTwo A) (e f : Equiv.Perm (Fin n)) : SquareFreeAtTwo
    (A.submatrix e f) := by sorry
end SparseDet
namespace SparseDet -- SparseDet.FiveForms
open Finset Matrix SparseComponent SparseComponent.TotalOnes
def starFive : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1,1,1,1,0; 1,0,0,0,1; 0,1,0,0,1; 0,0,1,0,1; 0,0,0,1,1]
def crossFive : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1,1,1,0,0; 1,0,0,1,1; 0,1,0,1,0; 0,1,0,0,1; 0,0,1,1,0]
def twinFive : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1,1,1,0,0; 1,1,0,1,0; 1,0,0,0,1; 0,1,0,0,1; 0,0,1,1,0]
theorem five_rows (A D : Matrix (Fin 5) (Fin 5) ℤ) (hne : A.det ≠ 0) (f : Equiv.Perm (Fin 5)) (h : ∀ i, ∃ u,
    (fun j => A i (f j)) = D u) : ∃ e g : Equiv.Perm (Fin 5), A.submatrix e g = D := by sorry
end SparseDet
namespace SparseDet -- SparseDet.FiveStar
open Finset Matrix SparseComponent SparseComponent.TotalOnes
theorem five_star (A : Matrix (Fin 5) (Fin 5) ℤ) (hb : Binary A) (hne : A.det ≠ 0) (hs : SquareFreeAtTwo A)
    (h0 : A 0 = ![1,1,1,1,0]) (hd : ∀ i, i ≠ 0 → rowDegree A i = 2) : ∃ e f : Equiv.Perm (Fin 5), A.submatrix
    e f = starFive := by sorry
theorem five_values : |starFive.det| = 4 ∧ |crossFive.det| = 4 ∧ |twinFive.det| = 4 := by sorry
end SparseDet
namespace SparseDet -- SparseDet.FiveData
open Matrix SparseComponent SparseComponent.TotalOnes
theorem starFive_data : Binary starFive ∧ edgeCount starFive = 12 ∧ (∀ i, 2 ≤ rowDegree starFive i) ∧ (∀ j, 2
    ≤ columnDegree starFive j) := by sorry
theorem crossFive_data : Binary crossFive ∧ edgeCount crossFive = 12 ∧ (∀ i, 2 ≤ rowDegree crossFive i) ∧ (∀
    j, 2 ≤ columnDegree crossFive j) := by sorry
theorem twinFive_data : Binary twinFive ∧ edgeCount twinFive = 12 ∧ (∀ i, 2 ≤ rowDegree twinFive i) ∧ (∀ j, 2
    ≤ columnDegree twinFive j) := by sorry
theorem five_distinct (e f : Equiv.Perm (Fin 5)) : starFive.submatrix e f ≠ crossFive ∧ starFive.submatrix e f
    ≠ twinFive ∧ crossFive.submatrix e f ≠ starFive ∧ crossFive.submatrix e f ≠ twinFive ∧ twinFive.submatrix
    e f ≠ starFive ∧ twinFive.submatrix e f ≠ crossFive := by sorry
end SparseDet
namespace SparseDet -- SparseDet.Threshold
open Finset Matrix SparseComponent SparseComponent.TotalOnes
def Attains (n k : ℕ) : Prop :=
  ∃ A : Matrix (Fin n) (Fin n) ℤ, Binary A ∧ edgeCount A ≤ (n:ℤ)+k ∧ |A.det| = best k
theorem attain_iff_blocks (n k : ℕ) (hk : Efficient k) : Attains n k ↔ ∃ a b f : ℕ, 3*a+4*b+7*f ≤ n ∧
    3*a+5*b+14*f = k ∧ b+f ≤ 2 := by sorry
def threes (k : ℕ) : ℕ := (2*k)%3
def threshold (k : ℕ) : ℕ :=
  if k ≤ 2 then 0 else if k = 4 then 3 else if k = 7 then 5 else
    k - threes k - 6 * min (threes k) ((k - 5 * threes k)/9)
theorem threshold_efficient (n k : ℕ) (hk : Efficient k) : Attains n k ↔ threshold k ≤ n := by sorry
theorem seven_realizes : Realizes 5 7 4 := by sorry
end SparseDet
namespace SparseDet -- SparseDet.Examples
open Matrix SparseComponent SparseComponent.TotalOnes
theorem rise_iff {k : ℕ} (hk : 0 < k) : best (k-1) < best k ↔ Efficient k := by sorry
theorem seven_gate : (5 : ℕ)^3 ≤ 2^7 ∧ 2^7 < (6 : ℕ)^3 ∧ best 7 = 4 := by sorry
theorem seven_signed : edgeCount starFive = 12 ∧ starFive.det = -4 := by sorry
theorem differences_table :
    let ks := List.range 17
    ks = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] ∧
    ks.map best = [1, 1, 1, 2, 2, 3, 4, 4, 6, 8, 9, 12, 16, 18, 24, 32, 36] ∧
    ks.map (fun k => best k - remainderBound k 3 - remainderBound k 3) =
      [1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] ∧
    ks.map (fun k => best k - remainderBound k 2 - remainderBound k 5) =
      [1, 1, 0, 1, 1, 0, 1, 0, 0, 2, 0, 0, 3, 0, 0, 5, 0] ∧
    ks.map (fun k => best k - remainderBound k 3 - remainderBound k 4) =
      [1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 2, 2, 1, 3, 4, 2] ∧
    ks.map (fun k => best k - remainderBound k 2 - remainderBound k 6) =
      [1, 1, 0, 1, 1, 1, 1, 0, 1, 2, 1, 1, 3, 2, 2, 6, 3] := by sorry
theorem orders_table :
    let ks := (List.range 16).map (fun i => i+3)
    ks = [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] ∧
    ks.map best = [2, 2, 3, 4, 4, 6, 8, 9, 12, 16, 18, 24, 32, 36, 48, 64] ∧
    ks.map threshold = [3, 3, 4, 6, 5, 7, 9, 8, 10, 12, 11, 7, 15, 14, 10, 18] := by sorry
end SparseDet
namespace SparseDet -- SparseDet.SmallOrder
open scoped ComplexOrder
open Finset Matrix Real SparseComponent
theorem sign_bound {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (B : Matrix ι ι ℝ) (h : ∀ i j, B i j ^
    2 = 1) : B.det ^ 2 ≤ (Fintype.card ι : ℝ) ^ Fintype.card ι := by sorry
theorem bordered_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : Binary A) : (2^n * A.det)^2 ≤ ((n :
    ℤ)+1)^(n+1) := by sorry
theorem small_order {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : Binary A) : (n ≤ 2 → |A.det| ≤ 1) ∧ (n ≤ 4 →
    |A.det| ≤ 3) := by sorry
end SparseDet
namespace SparseDet -- SparseDet.FiveSort
open Finset Matrix SparseComponent SparseComponent.TotalOnes
def FiveHead (B : Matrix (Fin 5) (Fin 5) ℤ) : Prop :=
  (B 0 = ![1,1,1,1,0] ∧ ∀ i, i ≠ 0 → rowDegree B i = 2) ∨
  (B 0 = ![1,1,1,0,0] ∧ B 1 = ![1,0,0,1,1] ∧
    ∀ i, i ≠ 0 → i ≠ 1 → rowDegree B i = 2) ∨
  (B 0 = ![1,1,1,0,0] ∧ B 1 = ![1,1,0,1,0] ∧
    ∀ i, i ≠ 0 → i ≠ 1 → rowDegree B i = 2)
theorem five_sort (A : Matrix (Fin 5) (Fin 5) ℤ) (hA : Binary A) (he : edgeCount A = 12) (hd : ∀ i, 2 ≤
    rowDegree A i) (hdet : A.det ≠ 0) : ∃ e f : Equiv.Perm (Fin 5), FiveHead (A.submatrix e f) := by sorry
end SparseDet
namespace SparseDet -- SparseDet.FiveCross
open Finset Matrix SparseComponent SparseComponent.TotalOnes
theorem five_cross (A : Matrix (Fin 5) (Fin 5) ℤ) (hb : Binary A) (hne : A.det ≠ 0) (hs : SquareFreeAtTwo A)
    (h0 : A 0 = ![1,1,1,0,0]) (h1 : A 1 = ![1,0,0,1,1]) (hd : ∀ i, i ≠ 0 → i ≠ 1 → rowDegree A i = 2) : ∃ e f
    : Equiv.Perm (Fin 5), A.submatrix e f = crossFive := by sorry
end SparseDet
namespace SparseDet -- SparseDet.FiveTwin
open Finset Matrix SparseComponent SparseComponent.TotalOnes
theorem five_twin (A : Matrix (Fin 5) (Fin 5) ℤ) (hb : Binary A) (hne : A.det ≠ 0) (hs : SquareFreeAtTwo A)
    (ht : SquareFreeAtTwo A.transpose) (hc : ∀ j, 2 ≤ columnDegree A j) (h0 : A 0 = ![1,1,1,0,0]) (h1 : A 1 =
    ![1,1,0,1,0]) (hd : ∀ i, i ≠ 0 → i ≠ 1 → rowDegree A i = 2) : ∃ e f : Equiv.Perm (Fin 5), A.submatrix e f
    = twinFive := by sorry
end SparseDet
namespace SparseDet -- SparseDet.Five
open Matrix SparseComponent SparseComponent.TotalOnes
def FiveShape (A : Matrix (Fin 5) (Fin 5) ℤ) : Prop :=
  ∃ e f : Equiv.Perm (Fin 5), A.submatrix e f = starFive ∨
    A.submatrix e f = crossFive ∨ A.submatrix e f = twinFive
theorem FiveShape.value {A : Matrix (Fin 5) (Fin 5) ℤ} (h : FiveShape A) : |A.det| = 4 := by sorry
theorem five_shape (A : Matrix (Fin 5) (Fin 5) ℤ) (hb : Binary A) (he : edgeCount A = 12) (hr : ∀ i, 2 ≤
    rowDegree A i) (hc : ∀ j, 2 ≤ columnDegree A j) (hd : |A.det| = 4) : FiveShape A := by sorry
end SparseDet
namespace SparseDet -- SparseDet.Bridge
open Finset Matrix SparseComponent SparseComponent.TotalOnes
def Bridge (A : Matrix (Fin 6) (Fin 6) ℤ) : Prop :=
  ∃ (e g : Fin 3 ⊕ Fin 3 ≃ Fin 6) (X Y : Matrix (Fin 3) (Fin 3) ℤ),
    A.submatrix e g = fromBlocks triangle X Y triangle ∧ (X = 0 ∨ Y = 0)
theorem Bridge.det {A : Matrix (Fin 6) (Fin 6) ℤ} (h : Bridge A) : |A.det| = 4 := by sorry
theorem size_three_block {D : Matrix (Fin 3) (Fin 3) ℤ} (t : Tight D 3) (hr : ∀ i, rowDegree D i = 2) : ∃ e g
    : Equiv.Perm (Fin 3), D.submatrix e g = triangle := by sorry
theorem twin_triangles {B : Matrix (Fin 6) (Fin 6) ℤ} (hb : Binary B) (he : edgeCount B = 12) (hd : |B.det| =
    4) (hr : ∀ u, rowDegree B u = 2) : ∃ e g : Fin 3 ⊕ Fin 3 ≃ Fin 6, B.submatrix e g = fromBlocks triangle 0
    0 triangle := by sorry
theorem bridge_of_erasure {A B : Matrix (Fin 6) (Fin 6) ℤ} (i j : Fin 6) (hij : A i j = 1) (hzero : B i j = 0)
    (hoff : ∀ u v, u ≠ i ∨ v ≠ j → A u v = B u v) (hb : Binary B) (he : edgeCount B = 12) (hd : |B.det| = 4)
    (hr : ∀ u, rowDegree B u = 2) (hs : SquareFreeAtTwo A) : Bridge A := by sorry
end SparseDet
namespace SparseDet -- SparseDet.BridgeCanonical
open Finset Matrix SparseComponent SparseComponent.TotalOnes
abbrev sixIndices : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
def bridgeCanonical : Matrix (Fin 6) (Fin 6) ℤ :=
  reindex sixIndices sixIndices (fromBlocks triangle (Matrix.single 0 0 1) 0 triangle)
theorem bridge_canonical_data : Binary bridgeCanonical ∧ edgeCount bridgeCanonical = 13 ∧
    |bridgeCanonical.det| = 4 := by sorry
theorem bridge_iff_canonical {A : Matrix (Fin 6) (Fin 6) ℤ} (hb : Binary A) (he : edgeCount A = 13) : Bridge A
    ↔ ∃ e g : Equiv.Perm (Fin 6), A.submatrix e g = bridgeCanonical := by sorry
end SparseDet
namespace SparseDet -- SparseDet.OddRow
open Finset Matrix SparseComponent SparseComponent.TotalOnes
variable {n : ℕ}
def eraseOne (A : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) : Matrix (Fin n) (Fin n) ℤ :=
  A.updateRow i (A i - Pi.single j 1)
theorem eraseOne_apply (A : Matrix (Fin n) (Fin n) ℤ) (i j u v : Fin n) : eraseOne A i j u v = A u v - (if u =
    i then (if v = j then 1 else 0) else 0) := by sorry
theorem eraseOne_binary (A : Matrix (Fin n) (Fin n) ℤ) (hA : Binary A) (i j : Fin n) (h : A i j = 1) : Binary
    (eraseOne A i j) := by sorry
theorem eraseOne_cost (A : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) : edgeCount (eraseOne A i j) = edgeCount A
    - 1 := by sorry
theorem eraseOne_det_sub (A : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) : (eraseOne A i j).det = A.det -
    A.adjugate j i := by sorry
theorem eraseOne_det (A : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) (h : A.adjugate j i = 0) : (eraseOne A i
    j).det = A.det := by sorry
theorem pair_sign (A : Matrix (Fin n) (Fin n) ℤ) (hA : Binary A) (i : Fin n) (hi : rowDegree A i = 2) (y : Fin
    n → ℤ) (hy : ∑ j, A i j * y j = 0) : ∑ j, A i j * (y j).sign = 0 := by sorry
theorem exceptional_row_zero (A : Matrix (Fin n) (Fin n) ℤ) (hA : Binary A) (r : Fin n) (ho : ∀ i, i ≠ r →
    rowDegree A i = 2) (hc : ∀ j, A r j = 1 → |(eraseOne A r j).det| ≤ |A.det|) (hdiv : ¬ rowDegree A r ∣
    A.det) : ∃ j, A r j = 1 ∧ A.adjugate j r = 0 := by sorry
theorem odd_row_erase {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : Binary A) (r : Fin n) (hr : rowDegree A r =
    3) (ho : ∀ i, i ≠ r → rowDegree A i = 2) (hd : |A.det| = 4) (hn : n ≤ 6) : ∃ j, A r j = 1 ∧ A.adjugate j r
    = 0 ∧ Binary (eraseOne A r j) ∧ edgeCount (eraseOne A r j) = edgeCount A - 1 ∧ (eraseOne A r j).det =
    A.det := by sorry
end SparseDet
namespace SparseDet -- SparseDet.RegularPlateau
open Finset Matrix SparseComponent SparseComponent.TotalOnes
theorem regular_four (A : Matrix (Fin 4) (Fin 4) ℤ) (hA : Binary A) (hd : ∀ i, rowDegree A i = 2) (hc : ∀ j,
    columnDegree A j = 2) : A.det = 0 := by sorry
theorem regular_minimum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : Binary A) (hpos : 0 < n) (hne : A.det ≠
    0) (hd : ∀ i, rowDegree A i = 2) : 3 ≤ n := by sorry
theorem regular_seven (A : Matrix (Fin 7) (Fin 7) ℤ) (hA : Binary A) (hd : ∀ i, rowDegree A i = 2) (hc : ∀ j,
    columnDegree A j = 2) : |A.det| ≠ 4 := by sorry
end SparseDet
namespace SparseDet -- SparseDet.Peel
open Finset Matrix SparseComponent SparseComponent.TotalOnes
variable {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {B : Matrix (Fin m) (Fin m) ℤ}
def Stopped {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i, rowDegree A i ≠ 1) ∧ (∀ j, columnDegree A j ≠ 1)
inductive Peels : {n m : ℕ} → Matrix (Fin n) (Fin n) ℤ → Matrix (Fin m) (Fin m) ℤ → Prop
  | stop {d : ℕ} {D : Matrix (Fin d) (Fin d) ℤ} (h : Stopped D) : Peels D D
  | step {d l : ℕ} {D : Matrix (Fin (d+1)) (Fin (d+1)) ℤ}
      {E : Matrix (Fin l) (Fin l) ℤ} (i j : Fin (d+1)) (hit : D i j = 1)
      (line : (∀ v, v ≠ j → D i v = 0) ∨ (∀ u, u ≠ i → D u j = 0))
      (rest : Peels (laplaceMinor D i j) E) : Peels D E
theorem peeling_exists (hb : Binary A) : ∃ m, ∃ B : Matrix (Fin m) (Fin m) ℤ, Peels A B := by sorry
theorem Peels.data (hp : Peels A B) (hb : Binary A) : Binary B ∧ Stopped B ∧ edgeCount B - m ≤ edgeCount A - n
    ∧ |B.det| = |A.det| := by sorry
end SparseDet
namespace SparseDet -- SparseDet.Plateau
open Finset Matrix SparseComponent SparseComponent.TotalOnes
variable {n m k : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {B : Matrix (Fin m) (Fin m) ℤ}
inductive PlateauEnd : {m : ℕ} → Matrix (Fin m) (Fin m) ℤ → ℕ → Prop
  | empty {A : Matrix (Fin 0) (Fin 0) ℤ} {k : ℕ} (h : k ≤ 2) : PlateauEnd A k
  | one {A : Matrix (Fin 3) (Fin 3) ℤ} (h : ∃ e f : Equiv.Perm (Fin 3),
      A.submatrix e f = triangle) : PlateauEnd A 4
  | two {A : Matrix (Fin 6) (Fin 6) ℤ} (h : ∃ e f : Fin 3 ⊕ Fin 3 ≃ Fin 6,
      A.submatrix e f = fromBlocks triangle 0 0 triangle) : PlateauEnd A 7
  | extra {A : Matrix (Fin 6) (Fin 6) ℤ} (h : ∃ e f : Equiv.Perm (Fin 6),
      A.submatrix e f = bridgeCanonical) : PlateauEnd A 7
  | small {A : Matrix (Fin 5) (Fin 5) ℤ} (h : FiveShape A) : PlateauEnd A 7
theorem PlateauEnd.value (h : PlateauEnd A k) : |A.det| = best k := by sorry
theorem plateau_iff (hb : Binary A) (he : edgeCount A ≤ (n:ℤ)+k) (hk : ¬ Efficient k) (hp : Peels A B) :
    |A.det| = best k ↔ PlateauEnd B k := by sorry
end SparseDet
namespace SparseDet -- SparseDet.GapBorder
open Finset Matrix SparseComponent SparseComponent.TotalOnes
def Clears {ι : Type} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℤ) : Prop :=
  ∃ X : Matrix ι ι ℤ, B * X = (6:ℤ) • (1 : Matrix ι ι ℤ)
theorem clear_reverse {ι : Type} [Fintype ι] [DecidableEq ι] (B X : Matrix ι ι ℤ) (h : B * X = (6 : ℤ) • (1 :
    Matrix ι ι ℤ)) : X * B = (6 : ℤ) • (1 : Matrix ι ι ℤ) := by sorry
theorem clear_transpose {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (h : Clears A.transpose) : Clears A := by sorry
theorem clear_lift {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (i j : Fin (n+1)) (h : Clears (laplaceMinor
    A i j)) (d : ℤ) (c : Fin (n+1) → ℤ) : ∃ z : Fin (n+1) → ℤ, z j = 6 * d ∧ ∀ u, u ≠ i → (A *ᵥ z) u = 6 * c u
    := by sorry
theorem clear_border {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (i j : Fin (n+1)) (h : Clears
    (laplaceMinor A i j)) : (laplaceMinor A i j).det ∣ 6 * A.det := by sorry
theorem clear_unit {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (i j : Fin (n+1)) (hij : A i j = 1) (hz : ∀
    v, v ≠ j → A i v = 0) (h : Clears (laplaceMinor A i j)) : Clears A := by sorry
end SparseDet
namespace SparseDet -- SparseDet.GapBlocks
open Finset Matrix SparseComponent SparseComponent.TotalOnes
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
theorem clears_of_abs_det_dvd {B : Matrix ι ι ℤ} (hd : |B.det| ∣ (6 : ℤ)) : Clears B := by sorry
theorem Clears.submatrix {B : Matrix ι ι ℤ} (h : Clears B) (e g : κ ≃ ι) : Clears (B.submatrix e g) := by
    sorry
theorem Clears.direct_sum {B : Matrix ι ι ℤ} {C : Matrix κ κ ℤ} (hb : Clears B) (hc : Clears C) : Clears
    (fromBlocks B 0 0 C) := by sorry
theorem BlockCounts.clears {n a b f : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (h : BlockCounts A a b f) : Clears A
    := by sorry
end SparseDet
namespace SparseDet -- SparseDet.GapArithmetic
theorem gap_step (k : ℕ) (hk : 24 ≤ k) : 192 * best (k-1) ≤ 191 * best k := by sorry
theorem gap_quantum {k t : ℕ} {d : ℤ} (hk : 24 ≤ k) (ht : t=2 ∨ t=3 ∨ t=5) (hlt : d < best k) (hdiv : best
    (k-t) ∣ 6*d) : 192*d ≤ 191*best k := by sorry
end SparseDet
namespace SparseDet -- SparseDet.GapBranch
open Finset Matrix SparseComponent SparseComponent.TotalOnes
def GapAt (n : ℕ) : Prop :=
  ∀ (A : Matrix (Fin n) (Fin n) ℤ), Binary A →
    ∀ k : ℕ, edgeCount A ≤ (n:ℤ)+k → |A.det| < best k → 192*|A.det| ≤ 191*best k
theorem gap_branch {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (hA : Binary A) (ih : ∀ m < n+1, GapAt m) (i
    j : Fin (n+1)) (k t : ℕ) (hk : 24 ≤ k) (ht : t=2 ∨ t=3 ∨ t=5) (hlt : |A.det| < best k) (he : edgeCount
    (laplaceMinor A i j) ≤ (n:ℤ)+↑(k-t)) : 192*|A.det| ≤ 191*best k ∨ 192*|(laplaceMinor A i j).det| ≤
    191*best (k-t) := by sorry
theorem gap_forced {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (hA : Binary A) (ih : ∀ m < n+1, GapAt m) (i
    j u v : Fin (n+1)) (hui : u ≠ i) (hvj : v ≠ j) (hi : rowDegree A i = 2) (hj : columnDegree A j = 2) (hij :
    A i j = 1) (hiv : A i v = 1) (huj : A u j = 1) (k t : ℕ) (he : edgeCount A ≤ ((n+1 : ℕ) : ℤ) + k) (ht : (t
    : ℤ) ≤ columnDegree A v + rowDegree A u - 1 - A u v) (hk : 24 ≤ k) (ht' : t=2 ∨ t=3 ∨ t=5) (hlt : |A.det|
    < best k) : 192*|A.det| ≤ 191*best k ∨ 192*|(laplaceMinor A i v).det| ≤ 191*best (k-t) := by sorry
end SparseDet
namespace SparseDet -- SparseDet.GapLow
open Finset Matrix SparseComponent SparseComponent.TotalOnes
variable {n : ℕ}
theorem gap_low (ih : ∀ m < n, GapAt m) (A : Matrix (Fin n) (Fin n) ℤ) (hA : Binary A) (hdet : A.det ≠ 0) (hd
    : ∀ i, 2 ≤ rowDegree A i) (hc : ∀ j, 2 ≤ columnDegree A j) (h : ∃ i, rowDegree A i = 2) (k : ℕ) (he :
    edgeCount A ≤ (n:ℤ) + k) (hk : 24 ≤ k) (hlt : |A.det| < best k) : 192*|A.det| ≤ 191*best k := by sorry
end SparseDet
namespace SparseDet -- SparseDet.GapDense
open Finset Matrix Real SparseComponent SparseComponent.TotalOnes
theorem cubic_divides {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hn : 0 < n) (hr : ∀ i, rowDegree A i = 3) : (3 :
    ℤ) ∣ |A.det| := by sorry
theorem gap_dense {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hb : Binary A) (hne : A.det ≠ 0) (hr : ∀ i, 3 ≤
    rowDegree A i) (hc : ∀ j, 3 ≤ columnDegree A j) (he : edgeCount A = (n : ℤ) + k) (hk : 24 ≤ k) (hlt :
    |A.det| < best k) : 192 * |A.det| ≤ 191 * best k := by sorry
end SparseDet
namespace SparseDet -- SparseDet.Gap
open Matrix SparseComponent SparseComponent.TotalOnes
theorem gap_at (n : ℕ) : GapAt n := by sorry
theorem uniform_gap {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hb : Binary A) (he : edgeCount A ≤ (n:ℤ) + k) :
    |A.det| = best k ∨ 192*|A.det| ≤ 191*best k := by sorry
end SparseDet
namespace SparseDet -- SparseDet
open Finset Matrix SparseComponent SparseComponent.TotalOnes
theorem envelope (k : ℕ) : IsGreatest {d : ℤ | ∃ a b : ℕ, 3*a + 5*b ≤ k ∧ d = 2^a * 3^b} (best k) := by sorry
theorem equality_iff {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hk : Efficient k) : (Binary A ∧ edgeCount A ≤
    (n:ℤ) + k ∧ |A.det| = best k) ↔ ∃ a b f : ℕ, BlockCounts A a b f ∧ 3*a + 5*b + 14*f = k ∧ b+f ≤ 2 := by
    sorry
theorem first_order (n k : ℕ) : Attains n k ↔ threshold k ≤ n := by sorry
def ExtremalSupport {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) : Prop :=
  (Efficient k ∧ ∃ a b f : ℕ, BlockCounts A a b f ∧ 3*a + 5*b + 14*f = k ∧ b+f ≤ 2) ∨
  (¬ Efficient k ∧ ∃ m, ∃ B : Matrix (Fin m) (Fin m) ℤ, Peels A B ∧ PlateauEnd B k)
theorem support_iff {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hb : Binary A) (he : edgeCount A ≤ (n:ℤ)+k) :
    |A.det| = best k ↔ ExtremalSupport A k := by sorry
theorem near_iff {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hb : Binary A) (he : edgeCount A ≤ (n:ℤ)+k) :
    191*best k < 192*|A.det| ↔ ExtremalSupport A k := by sorry
theorem below_threshold {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hb : Binary A) (he : edgeCount A ≤ (n:ℤ)+k)
    (hn : n < threshold k) : 192*|A.det| ≤ 191*best k := by sorry
theorem full_two (A : Matrix (Fin 2) (Fin 2) ℤ) (hb : Binary A) (he : edgeCount A = 4) : A.det = 0 := by sorry
def prescribedThreshold (k : ℕ) : ℕ :=
  if k = 1 then 2 else if k = 2 then 3 else if k = 4 then 4 else threshold k
theorem prescribed_first (n k : ℕ) : Realizes n k (best k) ↔ prescribedThreshold k ≤ n := by sorry
theorem prescribed_below {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hb : Binary A) (he : edgeCount A = (n:ℤ)+k)
    (hn : n < prescribedThreshold k) : 192*|A.det| ≤ 191*best k := by sorry
theorem signed_witness {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℤ) (hb : Binary A) : ∃ D : Matrix (Fin
    n) (Fin n) ℤ, Binary D ∧ edgeCount D = edgeCount A ∧ D.det = |A.det| := by sorry
theorem twice_order (n : ℕ) (hn : 2 ≤ n) : IsGreatest {d : ℤ | ∃ A : Matrix (Fin n) (Fin n) ℤ, Binary A ∧
    edgeCount A = 2 * (n:ℤ) ∧ A.det = d} (if n=2 then 0 else best n) := by sorry
end SparseDet
