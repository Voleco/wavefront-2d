/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Valuation.HarmonicCocycle
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2D Dual-Register Clifford State Machine (`DualRegisterMachine`)

File path: `ConstructiveContinuum/Horizon/DualRegisterMachine.lean`

This module constructs the general, wavepacket-agnostic **2D Dual-Register Clifford Machine**
strictly within computable integer and rational arithmetic (zero `Real`, zero `Float`,
zero `noncomputable`):

1. **Clifford Kernel Decomposition & Single-Step Curl (`stepAntisym`)**:
   Splits any pair of 1D integer wavepackets `(u, v)` into its commutative part
   `commKernel u v = {u, v}` and skew-symmetric bivector `anticommKernel u v = [u, v]`, and
   evolves bivectors by the single-step asynchronous operator `𝒯₋ = 𝒯_x - 𝒯_w`, proving exact
   symmetry, diagonal Narayana-type trace `-2 K(x, x - 1)`, zero total mass, and zero first
   row-weighted moment.
2. **Dual-Register Observables & Difference-Quotient Duality**:
   Extracts the additive register `(gammaCharge A, addSlot P)` and multiplicative cut-flux
   register `(cutFlux E_n, cayleyTailF F_k, cayleyShiftS S_{k+1}, primeExp ν_p)` over any finite
   horizon `[lo, hi]`, proving universal off-diagonal difference-quotient duality and
   **Homogeneity Conservation** `∑_{n=lo+1}^{hi} E_n(W) = A(W)` whenever `totalMass = 0`.
3. **Cayley Summation by Parts & Universal Half-Step Conservation**:
   Proves the exact discrete Abel summation identity aligning `∑ E_n g(n) - ∑ D_x g(x)` with
   local Cayley steps `g(k + 1) - g(k)` weighted by `S_{k+1}`, and proves that every
   `stepAntisym K` state satisfies `∑_{k=lo}^{hi} S_{k+1} = (1 / 2) A(W)`.
4. **Multiplicative Half-Horizon Denominator Lock & Intrinsic Winding**:
   Proves that on any window `[lo, hi]` of width `M = hi - lo`, the denominators of `cutFlux`
   and `primeExp` divide `lcm(1, ..., M)` (hence on `[N, 2N]`, primes `p > N` never divide
   multiplicative denominators), alongside
   lossless Euclidean winding `intrinsicWinding : ℚ → ℤ × ℚ`.
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Horizon

open Valuation

/-! ### 1. Constructive Integer Interval Sums & Triangular Fubini Identities -/

/-- Constructive integer sum of `f k` over `k ∈ [a, b)` (`k = a, a + 1, ..., b - 1`). -/
def intIntervalSum (f : ℕ → ℤ) (a b : ℕ) : ℤ :=
  (Finset.range (b - a)).sum fun j => f (a + j)

@[simp]
theorem intIntervalSum_self (f : ℕ → ℤ) (a : ℕ) : intIntervalSum f a a = 0 := by
  simp [intIntervalSum]

theorem intIntervalSum_eq_zero_of_le {a b : ℕ} (h : b ≤ a) (f : ℕ → ℤ) :
    intIntervalSum f a b = 0 := by
  unfold intIntervalSum
  rw [Nat.sub_eq_zero_of_le h, Finset.sum_range_zero]

theorem intIntervalSum_congr_local {a b : ℕ} {f g : ℕ → ℤ}
    (h : ∀ k, a ≤ k → k < b → f k = g k) :
    intIntervalSum f a b = intIntervalSum g a b := by
  unfold intIntervalSum
  apply Finset.sum_congr rfl
  intro j hj
  have hlt := Finset.mem_range.mp hj
  exact h (a + j) (by omega) (by omega)

theorem intIntervalSum_succ_right {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℤ) :
    intIntervalSum f a (b + 1) = intIntervalSum f a b + f b := by
  have hsub : b + 1 - a = (b - a) + 1 := by omega
  unfold intIntervalSum
  rw [hsub, Finset.sum_range_succ]
  have hidx : a + (b - a) = b := by omega
  rw [hidx]

theorem intIntervalSum_succ_left {a b : ℕ} (hab : a < b) (f : ℕ → ℤ) :
    intIntervalSum f a b = f a + intIntervalSum f (a + 1) b := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hab
  rw [hd]
  clear hab hd
  induction d with
  | zero =>
    rw [Nat.add_zero, intIntervalSum_succ_right (Nat.le_refl a), intIntervalSum_self,
        intIntervalSum_self, zero_add, add_zero]
  | succ m ih =>
    have hassoc : a + (m + 1) + 1 = (a + m + 1) + 1 := by omega
    rw [hassoc]
    rw [intIntervalSum_succ_right (a := a) (b := a + m + 1) (by omega)]
    rw [intIntervalSum_succ_right (a := a + 1) (b := a + m + 1) (by omega)]
    rw [ih, add_assoc]

theorem intIntervalSum_shift_one (f : ℕ → ℤ) (a b : ℕ) :
    intIntervalSum (fun k => f (k + 1)) a b = intIntervalSum f (a + 1) (b + 1) := by
  unfold intIntervalSum
  have hsub : (b + 1) - (a + 1) = b - a := by omega
  rw [hsub]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only
  rw [Nat.add_right_comm]

theorem intIntervalSum_add_distrib (a b : ℕ) (f g : ℕ → ℤ) :
    intIntervalSum (fun k => f k + g k) a b =
      intIntervalSum f a b + intIntervalSum g a b := by
  unfold intIntervalSum
  exact Finset.sum_add_distrib

theorem intIntervalSum_sub_eq (a b : ℕ) (f g : ℕ → ℤ) :
    intIntervalSum (fun k => f k - g k) a b =
      intIntervalSum f a b - intIntervalSum g a b := by
  unfold intIntervalSum
  exact Finset.sum_sub_distrib _ _

theorem intIntervalSum_comm (H : ℕ → ℕ → ℤ) (a b c d : ℕ) :
    intIntervalSum (fun x => intIntervalSum (fun w => H x w) c d) a b =
      intIntervalSum (fun w => intIntervalSum (fun x => H x w) a b) c d := by
  unfold intIntervalSum
  exact Finset.sum_comm

theorem intIntervalSum_eq_zero {a b : ℕ} {f : ℕ → ℤ}
    (h : ∀ k, a ≤ k → k < b → f k = 0) : intIntervalSum f a b = 0 := by
  unfold intIntervalSum
  apply Finset.sum_eq_zero
  intro j hj
  have hlt := Finset.mem_range.mp hj
  exact h (a + j) (by omega) (by omega)

/-- Exact cast alignment between `intIntervalSum` and `Valuation.intervalSum`. -/
theorem cast_intIntervalSum (f : ℕ → ℤ) (a b : ℕ) :
    ((intIntervalSum f a b : ℤ) : ℚ) = intervalSum (fun k => (f k : ℚ)) a b := by
  unfold intIntervalSum intervalSum
  generalize b - a = m
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Int.cast_add, ih]

theorem intervalSum_eq_zero {a b : ℕ} {f : ℕ → ℚ}
    (h : ∀ k, a ≤ k → k < b → f k = 0) : intervalSum f a b = 0 := by
  unfold intervalSum
  apply Finset.sum_eq_zero
  intro j hj
  have hlt := Finset.mem_range.mp hj
  exact h (a + j) (by omega) (by omega)

theorem intervalSum_congr_local {a b : ℕ} {f g : ℕ → ℚ}
    (h : ∀ k, a ≤ k → k < b → f k = g k) :
    intervalSum f a b = intervalSum g a b := by
  unfold intervalSum
  apply Finset.sum_congr rfl
  intro j hj
  have hlt := Finset.mem_range.mp hj
  exact h (a + j) (by omega) (by omega)

theorem intervalSum_comm (H : ℕ → ℕ → ℚ) (a b c d : ℕ) :
    intervalSum (fun x => intervalSum (fun w => H x w) c d) a b =
      intervalSum (fun w => intervalSum (fun x => H x w) a b) c d := by
  unfold intervalSum
  exact Finset.sum_comm

/-- Symmetric square sum splits into diagonal plus twice the strict lower/upper triangle. -/
theorem intervalSum_sq_symm {a b : ℕ} (hab : a ≤ b) {F : ℕ → ℕ → ℚ}
    (hSym : ∀ x w, F x w = F w x) :
    intervalSum (fun x => intervalSum (fun w => F x w) a b) a b =
      intervalSum (fun x => F x x) a b +
        2 * intervalSum (fun x => intervalSum (fun w => F x w) a x) a b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero =>
    simp [intervalSum_self]
  | succ m ih =>
    have hstep : a + (m + 1) = (a + m) + 1 := by omega
    rw [hstep]
    conv_lhs =>
      rw [intervalSum_succ_right (b := a + m) (by omega)
        (fun x => intervalSum (fun w => F x w) a (a + m + 1))]
    conv_rhs =>
      rw [intervalSum_succ_right (b := a + m) (by omega) (fun x => F x x)]
      rw [intervalSum_succ_right (b := a + m) (by omega)
        (fun x => intervalSum (fun w => F x w) a x)]
    have hsplit_head :
        intervalSum (fun x => intervalSum (fun w => F x w) a (a + m + 1)) a (a + m) =
          intervalSum (fun x => intervalSum (fun w => F x w) a (a + m)) a (a + m) +
            intervalSum (fun x => F x (a + m)) a (a + m) := by
      rw [← intervalSum_add_distrib]
      apply intervalSum_congr_local
      intro x _ _
      exact intervalSum_succ_right (by omega) (fun w => F x w)
    have hsplit_last :
        intervalSum (fun w => F (a + m) w) a (a + m + 1) =
          intervalSum (fun w => F (a + m) w) a (a + m) + F (a + m) (a + m) :=
      intervalSum_succ_right (by omega) (fun w => F (a + m) w)
    have hsym_col :
        intervalSum (fun x => F x (a + m)) a (a + m) =
          intervalSum (fun w => F (a + m) w) a (a + m) := by
      apply intervalSum_congr_local
      intro x _ _
      exact hSym x (a + m)
    rw [hsplit_head, hsplit_last, hsym_col, ih]
    ring


/-- Strict triangular Fubini swap: `a ≤ w < n ≤ M`. -/
theorem intervalSum_tri_swap {a M : ℕ} (haM : a ≤ M) (H : ℕ → ℕ → ℚ) :
    intervalSum (fun n => intervalSum (fun w => H w n) a n) (a + 1) (M + 1) =
      intervalSum (fun w => intervalSum (fun n => H w n) (w + 1) (M + 1)) a M := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le haM
  clear haM
  induction d with
  | zero =>
    simp [intervalSum_self]
  | succ m ih =>
    have h1 : a + (m + 1) + 1 = (a + m + 1) + 1 := by omega
    have h2 : a + (m + 1) = (a + m) + 1 := by omega
    rw [h1, h2]
    conv_lhs =>
      rw [intervalSum_succ_right (b := a + m + 1) (by omega)
        (fun n => intervalSum (fun w => H w n) a n)]
    rw [ih]
    conv_rhs =>
      rw [intervalSum_succ_right (b := a + m) (by omega)
        (fun w => intervalSum (fun n => H w n) (w + 1) (a + m + 1 + 1))]
    have hpeel :
        intervalSum (fun w => H w (a + m + 1)) a (a + m + 1) =
          intervalSum (fun w => H w (a + m + 1)) a (a + m) + H (a + m) (a + m + 1) :=
      intervalSum_succ_right (by omega) _
    have hmerge :
        intervalSum (fun w => intervalSum (fun n => H w n) (w + 1) (a + m + 1)) a (a + m) +
            intervalSum (fun w => H w (a + m + 1)) a (a + m) =
          intervalSum (fun w => intervalSum (fun n => H w n) (w + 1) (a + m + 1 + 1))
            a (a + m) := by
      rw [← intervalSum_add_distrib]
      apply intervalSum_congr_local
      intro w _ hw_lt
      exact (intervalSum_succ_right (by omega) (fun n => H w n)).symm
    have hsingle :
        intervalSum (fun n => H (a + m) n) (a + m + 1) (a + m + 1 + 1) =
          H (a + m) (a + m + 1) := by
      rw [intervalSum_succ_right (Nat.le_refl _), intervalSum_self, zero_add]
    rw [hpeel, ← add_assoc, hmerge, hsingle]

/-- Inclusive triangular Fubini swap: `c ≤ n ≤ x < d`. -/
theorem intervalSum_tri_swap_le {c d : ℕ} (hcd : c ≤ d) (K : ℕ → ℕ → ℚ) :
    intervalSum (fun n => intervalSum (fun x => K n x) n d) c d =
      intervalSum (fun x => intervalSum (fun n => K n x) c (x + 1)) c d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hcd
  clear hcd
  induction m with
  | zero =>
    simp [intervalSum_self]
  | succ k ih =>
    have hstep : c + (k + 1) = (c + k) + 1 := by omega
    rw [hstep]
    conv_lhs =>
      rw [intervalSum_succ_right (b := c + k) (by omega)
        (fun n => intervalSum (fun x => K n x) n (c + k + 1))]
    conv_rhs =>
      rw [intervalSum_succ_right (b := c + k) (by omega)
        (fun x => intervalSum (fun n => K n x) c (x + 1))]
    have hdiag :
        intervalSum (fun x => K (c + k) x) (c + k) (c + k + 1) = K (c + k) (c + k) := by
      rw [intervalSum_succ_right (Nat.le_refl _), intervalSum_self, zero_add]
    have hhead :
        intervalSum (fun n => intervalSum (fun x => K n x) n (c + k + 1)) c (c + k) =
          intervalSum (fun n => intervalSum (fun x => K n x) n (c + k)) c (c + k) +
            intervalSum (fun n => K n (c + k)) c (c + k) := by
      rw [← intervalSum_add_distrib]
      apply intervalSum_congr_local
      intro n _ hn_lt
      exact intervalSum_succ_right (by omega) (fun x => K n x)
    have hlast :
        intervalSum (fun n => K n (c + k)) c (c + k + 1) =
          intervalSum (fun n => K n (c + k)) c (c + k) + K (c + k) (c + k) :=
      intervalSum_succ_right (by omega) _
    rw [hdiag, hhead, ih, hlast, add_assoc]

/-- **Cut-Flux Fubini Identity**:
Reorders `∑_{n=lo+1}^{hi} h(n) ∑_{w=lo}^{n-1} ∑_{x=n}^{hi} G(x, w)` into the upper-triangular sum
`∑_{x=lo}^{hi} ∑_{w=lo}^{x-1} G(x, w) (∑_{n=w+1}^{x} h(n))`. -/
theorem intervalSum_cut_fubini {lo hi : ℕ} (hlo : lo ≤ hi) (G : ℕ → ℕ → ℚ) (h : ℕ → ℚ) :
    intervalSum
        (fun n => h n * intervalSum (fun w => intervalSum (fun x => G x w) n (hi + 1)) lo n)
        (lo + 1) (hi + 1) =
      intervalSum
        (fun x => intervalSum (fun w => G x w * intervalSum h (w + 1) (x + 1)) lo x)
        lo (hi + 1) := by
  have hpush :
      intervalSum
          (fun n => h n * intervalSum (fun w => intervalSum (fun x => G x w) n (hi + 1)) lo n)
          (lo + 1) (hi + 1) =
        intervalSum
          (fun n => intervalSum (fun w => h n * intervalSum (fun x => G x w) n (hi + 1)) lo n)
          (lo + 1) (hi + 1) := by
    apply intervalSum_congr_local
    intro n _ _
    rw [intervalSum_mul_const]
  rw [hpush, intervalSum_tri_swap hlo]
  have hinner :
      intervalSum
          (fun w =>
            intervalSum (fun n => h n * intervalSum (fun x => G x w) n (hi + 1)) (w + 1) (hi + 1))
          lo hi =
        intervalSum
          (fun w =>
            intervalSum (fun x => G x w * intervalSum h (w + 1) (x + 1)) (w + 1) (hi + 1))
          lo hi := by
    apply intervalSum_congr_local
    intro w _ hw_lt
    have hpush2 :
        intervalSum (fun n => h n * intervalSum (fun x => G x w) n (hi + 1)) (w + 1) (hi + 1) =
          intervalSum (fun n => intervalSum (fun x => h n * G x w) n (hi + 1))
            (w + 1) (hi + 1) := by
      apply intervalSum_congr_local
      intro n _ _
      rw [intervalSum_mul_const]
    rw [hpush2, intervalSum_tri_swap_le (by omega)]
    apply intervalSum_congr_local
    intro x _ _
    have hcomm :
        intervalSum (fun n => h n * G x w) (w + 1) (x + 1) =
          intervalSum (fun n => G x w * h n) (w + 1) (x + 1) := by
      apply intervalSum_congr_local
      intro n _ _
      ring
    rw [hcomm, intervalSum_mul_const]
  rw [hinner, ← intervalSum_tri_swap hlo]
  rw [intervalSum_succ_left (by omega : lo < hi + 1), intervalSum_self, zero_add]

/-! ### 2. 2D Integer Kernels, Clifford Splitting, and Single-Step Antisymmetric Evolution -/

/-- A 2D discrete integer-valued tensor/kernel `W(x, w)` on `ℕ × ℕ`. -/
abbrev Kernel2D : Type := ℕ → ℕ → ℤ

/-- Symmetry `W(x, w) = W(w, x)` (commutative Clifford sector). -/
def IsSymmetric (W : Kernel2D) : Prop :=
  ∀ x w : ℕ, W x w = W w x

/-- Skew-symmetry `K(x, w) = -K(w, x)` (bivector / `J` Clifford sector). -/
def IsSkewSymmetric (K : Kernel2D) : Prop :=
  ∀ x w : ℕ, K x w = -K w x

/-- Support confinement inside the closed square `[lo, hi] × [lo, hi]`. -/
def SupportedOn (W : Kernel2D) (lo hi : ℕ) : Prop :=
  ∀ x w : ℕ, (x < lo ∨ hi < x ∨ w < lo ∨ hi < w) → W x w = 0

/-- Commutative symmetrized product `{u, v}(x, w) = u(x) v(w) + u(w) v(x)`. -/
def commKernel (u v : ℕ → ℤ) : Kernel2D :=
  fun x w => u x * v w + u w * v x

/-- Skew-symmetric bivector `[u, v](x, w) = u(x) v(w) - u(w) v(x)`. -/
def anticommKernel (u v : ℕ → ℤ) : Kernel2D :=
  fun x w => u x * v w - u w * v x

/-- **Single-Step Asynchronous Antisymmetric Operator** `𝒯₋ = 𝒯_x - 𝒯_w`:
evolves `(x', w') ↦ +(x' + 1, w') - (x', w' + 1)`. -/
def stepAntisym (K : Kernel2D) : Kernel2D :=
  fun x w => (if 0 < x then K (x - 1) w else 0) - (if 0 < w then K x (w - 1) else 0)

theorem isSymmetric_commKernel (u v : ℕ → ℤ) : IsSymmetric (commKernel u v) := by
  intro x w
  unfold commKernel
  ring

theorem isSkewSymmetric_anticommKernel (u v : ℕ → ℤ) :
    IsSkewSymmetric (anticommKernel u v) := by
  intro x w
  unfold anticommKernel
  ring

@[simp]
theorem anticommKernel_diag (u v : ℕ → ℤ) (x : ℕ) :
    anticommKernel u v x x = 0 := by
  unfold anticommKernel
  ring

theorem skewSymmetric_diag_eq_zero {K : Kernel2D} (hSkew : IsSkewSymmetric K) (x : ℕ) :
    K x x = 0 := by
  have h := hSkew x x
  omega

/-- Applying `stepAntisym` (`𝒯₋`) to a skew-symmetric bivector produces a **symmetric** tensor. -/
theorem isSymmetric_stepAntisym {K : Kernel2D} (hSkew : IsSkewSymmetric K) :
    IsSymmetric (stepAntisym K) := by
  intro x w
  unfold stepAntisym
  have h1 : (if 0 < w then K (w - 1) x else 0) = -(if 0 < w then K x (w - 1) else 0) := by
    split
    · rw [hSkew (w - 1) x]
    · simp
  have h2 : (if 0 < x then K w (x - 1) else 0) = -(if 0 < x then K (x - 1) w else 0) := by
    split
    · rw [hSkew w (x - 1)]
    · simp
  omega

/-- Support propagation: if `K` is supported on `[lo, hi]`, `stepAntisym K` is supported on
`[lo, hi + 1]`. -/
theorem supportedOn_stepAntisym {K : Kernel2D} {lo hi : ℕ}
    (hSupp : SupportedOn K lo hi) : SupportedOn (stepAntisym K) lo (hi + 1) := by
  intro x w hout
  unfold stepAntisym
  have h1 : (if 0 < x then K (x - 1) w else 0) = 0 := by
    split
    · next hx =>
      apply hSupp (x - 1) w
      rcases hout with hxlo | hxhi | hwlo | hwhi
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (Or.inl hwlo))
      · exact Or.inr (Or.inr (Or.inr (by omega)))
    · rfl
  have h2 : (if 0 < w then K x (w - 1) else 0) = 0 := by
    split
    · next hw =>
      apply hSupp x (w - 1)
      rcases hout with hxlo | hxhi | hwlo | hwhi
      · exact Or.inl hxlo
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · exact Or.inr (Or.inr (Or.inr (by omega)))
    · rfl
  omega

/-- Diagonal entries of `stepAntisym K` for skew-symmetric `K` equal `-2 K(x, x - 1)`. -/
theorem stepAntisym_diag_pos {K : Kernel2D} (hSkew : IsSkewSymmetric K)
    {x : ℕ} (hx : 0 < x) :
    stepAntisym K x x = -2 * K x (x - 1) := by
  unfold stepAntisym
  simp only [hx, ↓reduceIte]
  have h := hSkew (x - 1) x
  omega

theorem stepAntisym_diag_at_lo {K : Kernel2D} {lo hi : ℕ}
    (hSupp : SupportedOn K lo hi) :
    stepAntisym K lo lo = 0 := by
  unfold stepAntisym
  split
  · next hlo =>
    have h1 : K (lo - 1) lo = 0 := hSupp (lo - 1) lo (Or.inl (by omega))
    have h2 : K lo (lo - 1) = 0 := hSupp lo (lo - 1) (Or.inr (Or.inr (Or.inl (by omega))))
    omega
  · rfl

private theorem intIntervalSum_peel_hi {lo hi : ℕ} {f : ℕ → ℤ}
    (hf : ∀ u, (u < lo ∨ hi < u) → f u = 0) :
    intIntervalSum f lo (hi + 2) = intIntervalSum f lo (hi + 1) := by
  by_cases h : lo ≤ hi + 1
  · rw [intIntervalSum_succ_right h, hf (hi + 1) (Or.inr (by omega)), add_zero]
  · rw [intIntervalSum_eq_zero_of_le (by omega), intIntervalSum_eq_zero_of_le (by omega)]

private theorem intIntervalSum_shift_pred {lo hi : ℕ} {f : ℕ → ℤ} (g : ℕ → ℤ)
    (hf : ∀ u, (u < lo ∨ hi < u) → f u = 0) :
    intIntervalSum (fun x => g x * (if 0 < x then f (x - 1) else 0)) lo (hi + 2) =
      intIntervalSum (fun u => g (u + 1) * f u) lo (hi + 1) := by
  by_cases h : lo < hi + 2
  · rw [intIntervalSum_succ_left h]
    have hhead : g lo * (if 0 < lo then f (lo - 1) else 0) = 0 := by
      split
      · next hpos => rw [hf (lo - 1) (Or.inl (by omega)), mul_zero]
      · rw [mul_zero]
    rw [hhead, zero_add, ← intIntervalSum_shift_one]
    unfold intIntervalSum
    apply Finset.sum_congr rfl
    intro j _
    have hpos : 0 < lo + j + 1 := by omega
    have hsub : lo + j + 1 - 1 = lo + j := by omega
    simp only [hpos, ↓reduceIte, hsub]
  · rw [intIntervalSum_eq_zero_of_le (by omega), intIntervalSum_eq_zero_of_le (by omega)]

/-- Master weighted row-sum identity for `stepAntisym K`:
`∑_{x=lo}^{hi+1} g(x) ∑_{w=lo}^{hi+1} (𝒯₋ K)(x, w) =`
`∑_{u=lo}^{hi} (g(u+1) - g(u)) ∑_{v=lo}^{hi} K(u, v)`. -/
theorem weightedRowSum_stepAntisym {K : Kernel2D} {lo hi : ℕ}
    (hSupp : SupportedOn K lo hi) (g : ℕ → ℤ) :
    intIntervalSum
        (fun x => g x * intIntervalSum (fun w => stepAntisym K x w) lo (hi + 2))
        lo (hi + 2) =
      intIntervalSum
        (fun u => (g (u + 1) - g u) * intIntervalSum (fun v => K u v) lo (hi + 1))
        lo (hi + 1) := by
  let R : ℕ → ℤ := fun u => intIntervalSum (fun v => K u v) lo (hi + 1)
  have hR_out : ∀ u, (u < lo ∨ hi < u) → R u = 0 := by
    intro u hu
    apply intIntervalSum_eq_zero
    intro v _ _
    rcases hu with hulo | huhi
    · exact hSupp u v (Or.inl hulo)
    · exact hSupp u v (Or.inr (Or.inl huhi))
  have hinner : ∀ x : ℕ,
      intIntervalSum (fun w => stepAntisym K x w) lo (hi + 2) =
        (if 0 < x then R (x - 1) else 0) - R x := by
    intro x
    unfold stepAntisym
    rw [intIntervalSum_sub_eq]
    have hp1 :
        intIntervalSum (fun w => if 0 < x then K (x - 1) w else 0) lo (hi + 2) =
          if 0 < x then R (x - 1) else 0 := by
      split
      · next hx =>
        exact intIntervalSum_peel_hi fun w hw => by
          rcases hw with hwlo | hwhi
          · exact hSupp (x - 1) w (Or.inr (Or.inr (Or.inl hwlo)))
          · exact hSupp (x - 1) w (Or.inr (Or.inr (Or.inr hwhi)))
      · exact intIntervalSum_eq_zero fun _ _ _ => rfl
    have hp2 :
        intIntervalSum (fun w => if 0 < w then K x (w - 1) else 0) lo (hi + 2) = R x := by
      have h1 := intIntervalSum_shift_pred (f := fun v => K x v) (fun _ => 1) fun v hv => by
        rcases hv with hvlo | hvhi
        · exact hSupp x v (Or.inr (Or.inr (Or.inl hvlo)))
        · exact hSupp x v (Or.inr (Or.inr (Or.inr hvhi)))
      have hone :
          intIntervalSum (fun w => (1 : ℤ) * (if 0 < w then K x (w - 1) else 0)) lo (hi + 2) =
            intIntervalSum (fun w => if 0 < w then K x (w - 1) else 0) lo (hi + 2) := by
        unfold intIntervalSum
        apply Finset.sum_congr rfl
        intro j _; simp
      have hone_r :
          intIntervalSum (fun u => (1 : ℤ) * K x u) lo (hi + 1) = R x := by
        unfold R intIntervalSum
        apply Finset.sum_congr rfl
        intro j _; simp
      rw [← hone, h1, hone_r]
    rw [hp1, hp2]
  have hsplit :
      intIntervalSum
          (fun x => g x * intIntervalSum (fun w => stepAntisym K x w) lo (hi + 2))
          lo (hi + 2) =
        intIntervalSum (fun x => g x * (if 0 < x then R (x - 1) else 0)) lo (hi + 2) -
          intIntervalSum (fun x => g x * R x) lo (hi + 2) := by
    rw [← intIntervalSum_sub_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    rw [hinner]
    ring
  have hpeel_gR :
      intIntervalSum (fun x => g x * R x) lo (hi + 2) =
        intIntervalSum (fun x => g x * R x) lo (hi + 1) :=
    intIntervalSum_peel_hi fun u hu => by rw [hR_out u hu, mul_zero]
  rw [hsplit, intIntervalSum_shift_pred g hR_out, hpeel_gR, ← intIntervalSum_sub_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp [R]
  ring

theorem skewSymmetric_doubleSum_eq_zero {K : Kernel2D} (hSkew : IsSkewSymmetric K)
    (a b : ℕ) :
    intIntervalSum (fun u => intIntervalSum (fun v => K u v) a b) a b = 0 := by
  let S := intIntervalSum (fun u => intIntervalSum (fun v => K u v) a b) a b
  have hswap : S = intIntervalSum (fun u => intIntervalSum (fun v => K v u) a b) a b :=
    intIntervalSum_comm K a b a b
  have h2S : S + S = 0 := by
    calc
      S + S = intIntervalSum (fun u => intIntervalSum (fun v => K u v) a b) a b +
                intIntervalSum (fun u => intIntervalSum (fun v => K v u) a b) a b := by
            rw [← hswap]
      _ = intIntervalSum
            (fun u => intIntervalSum (fun v => K u v + K v u) a b) a b := by
            rw [← intIntervalSum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            exact (intIntervalSum_add_distrib a b
              (fun v => K (a + j) v) (fun v => K v (a + j))).symm
      _ = 0 := by
            apply intIntervalSum_eq_zero
            intro u _ _
            apply intIntervalSum_eq_zero
            intro v _ _
            have h := hSkew v u
            omega
  omega

/-! ### 3. Dual-Register Readout State Machine & Homogeneity Conservation -/

/-- Diagonal charge `D_diag(x) = W(x, x) ∈ ℤ`. -/
def diagCharge (W : Kernel2D) (x : ℕ) : ℤ := W x x

/-- Total 2D mass `∑_{x=lo}^{hi} ∑_{w=lo}^{hi} W(x, w) ∈ ℤ`. -/
def totalMass (W : Kernel2D) (lo hi : ℕ) : ℤ :=
  intIntervalSum (fun x => intIntervalSum (fun w => W x w) lo (hi + 1)) lo (hi + 1)

/-- Total diagonal `γ`-charge `A = ∑_{x=lo}^{hi} D_diag(x) ∈ ℤ`. -/
def gammaCharge (W : Kernel2D) (lo hi : ℕ) : ℤ :=
  intIntervalSum (diagCharge W) lo (hi + 1)

/-- Isolated additive rational slot `P = ∑_{x=lo}^{hi} D_diag(x) H_x ∈ ℚ`. -/
def addSlot (W : Kernel2D) (lo hi : ℕ) : ℚ :=
  intervalSum (fun x => (diagCharge W x : ℚ) * harmonicH x) lo (hi + 1)

/-- Cut-flux observable `E_cut(n) = ∑_{w=lo}^{n-1} ∑_{x=n}^{hi} (-2 W(x, w)) / (x - w) ∈ ℚ`
for `lo + 1 ≤ n ≤ hi` (`0` outside). -/
def cutFlux (W : Kernel2D) (lo hi n : ℕ) : ℚ :=
  if lo < n ∧ n ≤ hi then
    intervalSum
      (fun w =>
        intervalSum (fun x => (-2 * (W x w : ℚ)) / (((x - w : ℕ) : ℚ))) n (hi + 1))
      lo n
  else
    0

/-- Suffix Cayley exponent `F_cayley(k) = ∑_{n=k+1}^{hi} E_cut(n) ∈ ℚ`. -/
def cayleyTailF (W : Kernel2D) (lo hi k : ℕ) : ℚ :=
  intervalSum (cutFlux W lo hi) (k + 1) (hi + 1)

/-- Diagonal-aligned suffix Cayley exponent `S_cayley(m) = ∑_{n=m}^{hi} (E_cut(n) - D_diag(n))`. -/
def cayleyShiftS (W : Kernel2D) (lo hi m : ℕ) : ℚ :=
  intervalSum (fun n => cutFlux W lo hi n - (diagCharge W n : ℚ)) m (hi + 1)

/-- Intrinsic rational prime exponent `ν_p = ∑_{n=lo+1}^{hi} v_p(n) E_cut(n) ∈ ℚ`. -/
def primeExp (W : Kernel2D) (lo hi : ℕ) (p : Primes) : ℚ :=
  intervalSum (fun n => (ofPosNat n p : ℚ) * cutFlux W lo hi n) (lo + 1) (hi + 1)

/-- Computable summary record of the isolated additive and multiplicative registers. -/
structure DualRegSummary where
  /-- Window lower bound `lo`. -/
  lo : ℕ
  /-- Window upper bound `hi`. -/
  hi : ℕ
  /-- Total `γ`-charge `A ∈ ℤ`. -/
  chargeA : ℤ
  /-- Additive rational value `P ∈ ℚ`. -/
  slotP : ℚ
  deriving DecidableEq, Repr

/-- Extract the computable additive pair `(A, P)` on `[lo, hi]`. -/
def evalDualRegSummary (W : Kernel2D) (lo hi : ℕ) : DualRegSummary :=
  { lo := lo, hi := hi, chargeA := gammaCharge W lo hi, slotP := addSlot W lo hi }

/-- **Zero Total Mass Conservation of `stepAntisym`**:
For *any* kernel `K` supported on `[lo, hi]`, `totalMass (stepAntisym K) lo (hi + 1) = 0`. -/
theorem totalMass_stepAntisym_eq_zero {K : Kernel2D} {lo hi : ℕ}
    (hSupp : SupportedOn K lo hi) :
    totalMass (stepAntisym K) lo (hi + 1) = 0 := by
  have h := weightedRowSum_stepAntisym hSupp (fun _ => 1)
  have h1 :
      intIntervalSum
          (fun x => (1 : ℤ) * intIntervalSum (fun w => stepAntisym K x w) lo (hi + 2))
          lo (hi + 2) = totalMass (stepAntisym K) lo (hi + 1) := by
    unfold totalMass intIntervalSum
    apply Finset.sum_congr rfl
    intro j _; simp
  have h0 :
      intIntervalSum
          (fun u => ((1 : ℤ) - 1) * intIntervalSum (fun v => K u v) lo (hi + 1))
          lo (hi + 1) = 0 := by
    apply intIntervalSum_eq_zero
    intro _ _ _; simp
  rw [h1, h0] at h
  exact h

/-- **First Row-Weighted Moment Cancellation of `stepAntisym`**:
For skew-symmetric `K` supported on `[lo, hi]`,
`∑_{x=lo}^{hi+1} x ∑_{w=lo}^{hi+1} (𝒯₋ K)(x, w) = 0`. -/
theorem rowWeightedSum_stepAntisym_eq_zero {K : Kernel2D} {lo hi : ℕ}
    (hSupp : SupportedOn K lo hi) (hSkew : IsSkewSymmetric K) :
    intIntervalSum
        (fun x => (x : ℤ) * intIntervalSum (fun w => stepAntisym K x w) lo (hi + 2))
        lo (hi + 2) = 0 := by
  have h := weightedRowSum_stepAntisym hSupp (fun x => (x : ℤ))
  have hrhs :
      intIntervalSum
          (fun u => (((u + 1 : ℕ) : ℤ) - (u : ℤ)) *
            intIntervalSum (fun v => K u v) lo (hi + 1))
          lo (hi + 1) =
        intIntervalSum (fun u => intIntervalSum (fun v => K u v) lo (hi + 1)) lo (hi + 1) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    have hdiff : (((lo + j + 1 : ℕ) : ℤ) - ((lo + j : ℕ) : ℤ)) = 1 := by omega
    rw [hdiff, one_mul]
  rw [hrhs, skewSymmetric_doubleSum_eq_zero hSkew] at h
  exact h

/-- **Universal Off-Diagonal Difference-Quotient Duality**:
For any symmetric kernel `W` on `[lo, hi]` (`lo ≤ hi`) and any potential `Φ : ℕ → ℚ`,
summing `W(x, w) * (Φ(x) - Φ(w)) / (x - w)` over `x ≠ w` equals
`- ∑_{n=lo+1}^{hi} E_cut(n) * (Φ(n) - Φ(n - 1))`. -/
theorem offDiag_diffQuot_eq_neg_cutFlux_sum {W : Kernel2D} {lo hi : ℕ}
    (hSym : IsSymmetric W) (hlo : lo ≤ hi) (Φ : ℕ → ℚ) :
    intervalSum
        (fun x =>
          intervalSum
            (fun w =>
              if x = w then 0
              else (W x w : ℚ) * (Φ x - Φ w) / ((x : ℚ) - (w : ℚ)))
            lo (hi + 1))
        lo (hi + 1) =
      -intervalSum (fun n => (Φ n - Φ (n - 1)) * cutFlux W lo hi n) (lo + 1) (hi + 1) := by
  let F : ℕ → ℕ → ℚ := fun x w =>
    if x = w then 0 else (W x w : ℚ) * (Φ x - Φ w) / ((x : ℚ) - (w : ℚ))
  have hFSym : ∀ x w, F x w = F w x := by
    intro x w
    dsimp [F]
    by_cases hxw : x = w
    · subst hxw; simp
    · have hwx : w ≠ x := Ne.symm hxw
      have hne : (x : ℚ) - (w : ℚ) ≠ 0 := by
        intro h0
        have heq : (x : ℚ) = (w : ℚ) := sub_eq_zero.mp h0
        exact hxw (Nat.cast_injective heq)
      have hne' : (w : ℚ) - (x : ℚ) ≠ 0 := by
        intro h0
        have heq : (w : ℚ) = (x : ℚ) := sub_eq_zero.mp h0
        exact hwx (Nat.cast_injective heq)
      simp only [hxw, hwx, ↓reduceIte, hSym x w]
      field_simp [hne, hne']
      ring
  have hsq := intervalSum_sq_symm (by omega : lo ≤ hi + 1) hFSym
  have hdiag0 : intervalSum (fun x => F x x) lo (hi + 1) = 0 := by
    apply intervalSum_eq_zero
    intro x _ _; simp [F]
  let G : ℕ → ℕ → ℚ := fun x w => (-2 * (W x w : ℚ)) / (((x - w : ℕ) : ℚ))
  let h : ℕ → ℚ := fun n => Φ n - Φ (n - 1)
  have hfub := intervalSum_cut_fubini hlo G h
  have hlhs_cut :
      intervalSum
          (fun n => h n * intervalSum (fun w => intervalSum (fun x => G x w) n (hi + 1)) lo n)
          (lo + 1) (hi + 1) =
        intervalSum (fun n => (Φ n - Φ (n - 1)) * cutFlux W lo hi n) (lo + 1) (hi + 1) := by
    apply intervalSum_congr_local
    intro n hn1 hn2
    have hcond : lo < n ∧ n ≤ hi := by omega
    simp only [cutFlux, hcond, and_self, ↓reduceIte, G, h]
  have hrhs_cut :
      intervalSum
          (fun x => intervalSum (fun w => G x w * intervalSum h (w + 1) (x + 1)) lo x)
          lo (hi + 1) =
        -2 * intervalSum (fun x => intervalSum (fun w => F x w) lo x) lo (hi + 1) := by
    rw [← intervalSum_mul_const]
    apply intervalSum_congr_local
    intro x _ _
    rw [← intervalSum_mul_const]
    apply intervalSum_congr_local
    intro w _ hwx
    have htele : intervalSum h (w + 1) (x + 1) = Φ x - Φ w := by
      have hsh :
          intervalSum h (w + 1) (x + 1) =
            intervalSum (fun k => (-Φ k) - (-Φ (k + 1))) w x := by
        rw [← intervalSum_shift_one (fun n => Φ n - Φ (n - 1)) w x]
        apply intervalSum_congr_local
        intro k _ _
        dsimp [h]
        ring
      rw [hsh, intervalSum_sub_telescope (le_of_lt hwx) (fun k => -Φ k)]
      ring
    have hne_nat : x ≠ w := by omega
    have hcast_sub : (((x - w : ℕ) : ℚ)) = (x : ℚ) - (w : ℚ) := by
      have hadd : (w : ℚ) + (((x - w : ℕ) : ℚ)) = (x : ℚ) := by
        exact_mod_cast Nat.add_sub_of_le (le_of_lt hwx)
      linarith
    have hsub_ne : (x : ℚ) - (w : ℚ) ≠ 0 := by
      rw [← hcast_sub]
      exact Nat.cast_ne_zero.mpr (by omega)
    dsimp [G, F]
    simp only [hne_nat, ↓reduceIte]
    rw [htele, hcast_sub]
    field_simp [hsub_ne]
  rw [hlhs_cut, hrhs_cut] at hfub
  linarith [hsq, hdiag0, hfub]

/-- **Master Cut-Sum Identity**:
For every symmetric kernel `W` and `lo ≤ hi`,
`∑_{n=lo+1}^{hi} E_cut(n) = A(W) - totalMass(W)`. -/
theorem sum_cutFlux_eq_gammaCharge_sub_totalMass {W : Kernel2D} {lo hi : ℕ}
    (hSym : IsSymmetric W) (hlo : lo ≤ hi) :
    intervalSum (cutFlux W lo hi) (lo + 1) (hi + 1) =
      (gammaCharge W lo hi : ℚ) - (totalMass W lo hi : ℚ) := by
  let G : ℕ → ℕ → ℚ := fun x w => (-2 * (W x w : ℚ)) / (((x - w : ℕ) : ℚ))
  have hfub := intervalSum_cut_fubini hlo G (fun _ => 1)
  have hlhs :
      intervalSum
          (fun n => (1 : ℚ) * intervalSum (fun w => intervalSum (fun x => G x w) n (hi + 1)) lo n)
          (lo + 1) (hi + 1) =
        intervalSum (cutFlux W lo hi) (lo + 1) (hi + 1) := by
    apply intervalSum_congr_local
    intro n hn1 hn2
    have hcond : lo < n ∧ n ≤ hi := by omega
    simp only [one_mul, cutFlux, hcond, and_self, ↓reduceIte, G]
  have hrhs :
      intervalSum
          (fun x => intervalSum (fun w => G x w * intervalSum (fun _ => 1) (w + 1) (x + 1)) lo x)
          lo (hi + 1) =
        -2 * intervalSum (fun x => intervalSum (fun w => (W x w : ℚ)) lo x) lo (hi + 1) := by
    rw [← intervalSum_mul_const]
    apply intervalSum_congr_local
    intro x _ _
    rw [← intervalSum_mul_const]
    apply intervalSum_congr_local
    intro w _ hwx
    rw [intervalSum_const (by omega : w + 1 ≤ x + 1) 1]
    have hsub_eq : (x + 1) - (w + 1) = x - w := by omega
    have hsub0 : (((x - w : ℕ) : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hsub_eq]
    dsimp [G]
    field_simp [hsub0]
  have hsq := intervalSum_sq_symm (by omega : lo ≤ hi + 1)
    (F := fun x w => (W x w : ℚ)) (fun x w => by rw [hSym x w])
  have hmass_q :
      (totalMass W lo hi : ℚ) =
        intervalSum (fun x => intervalSum (fun w => (W x w : ℚ)) lo (hi + 1)) lo (hi + 1) := by
    unfold totalMass
    rw [cast_intIntervalSum]
    apply intervalSum_congr_local
    intro x _ _
    exact cast_intIntervalSum (fun w => W x w) lo (hi + 1)
  have hcharge_q :
      (gammaCharge W lo hi : ℚ) =
        intervalSum (fun x => (W x x : ℚ)) lo (hi + 1) :=
    cast_intIntervalSum (diagCharge W) lo (hi + 1)
  rw [hlhs, hrhs] at hfub
  linarith [hfub, hsq, hmass_q, hcharge_q]

/-- **Homogeneity Conservation Theorem**:
Whenever `W` is symmetric and `totalMass W lo hi = 0`, the sum of cut fluxes equals the
diagonal `γ`-charge identically: `∑_{n=lo+1}^{hi} E_cut(n) = A(W)`. -/
theorem homogeneity_conservation {W : Kernel2D} {lo hi : ℕ}
    (hSym : IsSymmetric W) (hlo : lo ≤ hi) (hMass : totalMass W lo hi = 0) :
    intervalSum (cutFlux W lo hi) (lo + 1) (hi + 1) = (gammaCharge W lo hi : ℚ) := by
  rw [sum_cutFlux_eq_gammaCharge_sub_totalMass hSym hlo, hMass]
  simp

/-! ### 4. Cayley-Step Summation by Parts & Universal Half-Step Conservation -/

/-- General finite Abel summation by parts with suffix sums `S(m) = ∑_{n=m}^{hi} c(n)`. -/
theorem suffix_summation_by_parts {lo hi : ℕ} (hlo : lo ≤ hi) (c g : ℕ → ℚ) :
    intervalSum (fun n => c n * g n) (lo + 1) (hi + 1) =
      intervalSum c (lo + 1) (hi + 1) * g lo +
        intervalSum (fun k => intervalSum c (k + 1) (hi + 1) * (g (k + 1) - g k)) lo hi := by
  let S : ℕ → ℚ := fun m => intervalSum c m (hi + 1)
  have hpoint :
      intervalSum (fun k => S (k + 1) * (g (k + 1) - g k)) lo hi =
        intervalSum (fun k => c (k + 1) * g (k + 1)) lo hi -
          intervalSum (fun k => S (k + 1) * g k - S (k + 2) * g (k + 1)) lo hi := by
    rw [← intervalSum_sub_eq]
    apply intervalSum_congr_local
    intro k _ hk_lt
    have hS : S (k + 1) = c (k + 1) + S (k + 2) :=
      intervalSum_succ_left (by omega : k + 1 < hi + 1) c
    rw [hS]
    ring
  have hshift :
      intervalSum (fun k => c (k + 1) * g (k + 1)) lo hi =
        intervalSum (fun n => c n * g n) (lo + 1) (hi + 1) :=
    intervalSum_shift_one (fun n => c n * g n) lo hi
  have htele :
      intervalSum (fun k => S (k + 1) * g k - S (k + 2) * g (k + 1)) lo hi =
        S (lo + 1) * g lo := by
    rw [intervalSum_sub_telescope hlo (fun k => S (k + 1) * g k)]
    have hShi : S (hi + 1) = 0 := intervalSum_self c (hi + 1)
    rw [hShi]
    ring
  dsimp [S] at hpoint htele
  linarith [hpoint, hshift, htele]

/-- **Cayley Tail Summation by Parts**:
`∑_{n=lo+1}^{hi} E_cut(n) g(n) = `
`F_cayley(lo) g(lo) + ∑_{k=lo}^{hi-1} F_cayley(k) (g(k+1) - g(k))`. -/
theorem cayleyTail_summation_by_parts (W : Kernel2D) {lo hi : ℕ}
    (hlo : lo ≤ hi) (g : ℕ → ℚ) :
    intervalSum (fun n => cutFlux W lo hi n * g n) (lo + 1) (hi + 1) =
      cayleyTailF W lo hi lo * g lo +
        intervalSum (fun k => cayleyTailF W lo hi k * (g (k + 1) - g k)) lo hi :=
  suffix_summation_by_parts hlo (cutFlux W lo hi) g

/-- **Diagonal-Aligned Cayley Summation by Parts**:
For any symmetric kernel `W` with `totalMass W lo hi = 0` and any `g : ℕ → ℚ`,
`∑_{n=lo+1}^{hi} E_cut(n) g(n) - ∑_{x=lo}^{hi} D_diag(x) g(x)`
`  = ∑_{k=lo}^{hi-1} S_cayley(k + 1) (g(k + 1) - g(k))`. -/
theorem cayleyShift_summation_by_parts {W : Kernel2D} {lo hi : ℕ}
    (hSym : IsSymmetric W) (hlo : lo ≤ hi) (hMass : totalMass W lo hi = 0) (g : ℕ → ℚ) :
    intervalSum (fun n => cutFlux W lo hi n * g n) (lo + 1) (hi + 1) -
        intervalSum (fun x => (diagCharge W x : ℚ) * g x) lo (hi + 1) =
      intervalSum (fun k => cayleyShiftS W lo hi (k + 1) * (g (k + 1) - g k)) lo hi := by
  let c : ℕ → ℚ := fun n => cutFlux W lo hi n - (diagCharge W n : ℚ)
  have hab := suffix_summation_by_parts hlo c g
  have hlhs_split :
      intervalSum (fun n => c n * g n) (lo + 1) (hi + 1) =
        intervalSum (fun n => cutFlux W lo hi n * g n) (lo + 1) (hi + 1) -
          intervalSum (fun n => (diagCharge W n : ℚ) * g n) (lo + 1) (hi + 1) := by
    rw [← intervalSum_sub_eq]
    apply intervalSum_congr_local
    intro n _ _
    dsimp [c]; ring
  have hS_lo : cayleyShiftS W lo hi (lo + 1) = (diagCharge W lo : ℚ) := by
    unfold cayleyShiftS
    rw [intervalSum_sub_eq, homogeneity_conservation hSym hlo hMass]
    have hA :
        (gammaCharge W lo hi : ℚ) =
          (diagCharge W lo : ℚ) +
            intervalSum (fun n => (diagCharge W n : ℚ)) (lo + 1) (hi + 1) := by
      unfold gammaCharge
      rw [cast_intIntervalSum, intervalSum_succ_left (by omega : lo < hi + 1)]
    linarith [hA]
  have hdiag_peel :
      intervalSum (fun x => (diagCharge W x : ℚ) * g x) lo (hi + 1) =
        (diagCharge W lo : ℚ) * g lo +
          intervalSum (fun n => (diagCharge W n : ℚ) * g n) (lo + 1) (hi + 1) :=
    intervalSum_succ_left (by omega : lo < hi + 1) _
  change intervalSum (fun n => c n * g n) (lo + 1) (hi + 1) =
    cayleyShiftS W lo hi (lo + 1) * g lo +
      intervalSum (fun k => cayleyShiftS W lo hi (k + 1) * (g (k + 1) - g k)) lo hi at hab
  rw [hS_lo] at hab
  linarith [hab, hlhs_split, hdiag_peel]

private theorem intervalSum_arith_prog {w x : ℕ} (hwx : w ≤ x) :
    intervalSum (fun n => (n : ℚ)) (w + 1) (x + 1) =
      (((x - w : ℕ) : ℚ)) * ((x : ℚ) + (w : ℚ) + 1) / 2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hwx
  clear hwx
  induction d with
  | zero =>
    simp [intervalSum_self]
  | succ m ih =>
    have hstep : w + (m + 1) + 1 = (w + m + 1) + 1 := by omega
    have hsub1 : w + m - w = m := by omega
    have hsub2 : w + (m + 1) - w = m + 1 := by omega
    rw [hstep, intervalSum_succ_right (by omega), ih, hsub1, hsub2]
    push_cast
    ring

/-- **Exact First-Moment Formula for `∑ S_cayley`**:
For any symmetric kernel `W` on `[lo, hi]` with `totalMass W lo hi = 0`,
`∑_{k=lo}^{hi-1} S_cayley(k + 1) = (1/2) A(W) - ∑_{x=lo}^{hi} x ∑_{w=lo}^{hi} W(x, w)`. -/
theorem sum_cayleyShiftS_eq_half_charge_sub_rowMoment {W : Kernel2D} {lo hi : ℕ}
    (hSym : IsSymmetric W) (hlo : lo ≤ hi) (hMass : totalMass W lo hi = 0) :
    intervalSum (fun k => cayleyShiftS W lo hi (k + 1)) lo hi =
      (1 / 2 : ℚ) * (gammaCharge W lo hi : ℚ) -
        intervalSum
          (fun x => (x : ℚ) * intervalSum (fun w => (W x w : ℚ)) lo (hi + 1))
          lo (hi + 1) := by
  have hab := cayleyShift_summation_by_parts hSym hlo hMass (fun n => (n : ℚ))
  have hrhs_one :
      intervalSum
          (fun k => cayleyShiftS W lo hi (k + 1) * ((((k + 1 : ℕ) : ℚ)) - (k : ℚ))) lo hi =
        intervalSum (fun k => cayleyShiftS W lo hi (k + 1)) lo hi := by
    apply intervalSum_congr_local
    intro k _ _
    push_cast; ring
  let G : ℕ → ℕ → ℚ := fun x w => (-2 * (W x w : ℚ)) / (((x - w : ℕ) : ℚ))
  have hfub := intervalSum_cut_fubini hlo G (fun n => (n : ℚ))
  have hlhs_fub :
      intervalSum
          (fun n => (n : ℚ) * intervalSum (fun w => intervalSum (fun x => G x w) n (hi + 1)) lo n)
          (lo + 1) (hi + 1) =
        intervalSum (fun n => cutFlux W lo hi n * (n : ℚ)) (lo + 1) (hi + 1) := by
    apply intervalSum_congr_local
    intro n hn1 hn2
    have hcond : lo < n ∧ n ≤ hi := by omega
    simp only [cutFlux, hcond, and_self, ↓reduceIte, G]
    ring
  let F : ℕ → ℕ → ℚ := fun x w => (W x w : ℚ) * ((x : ℚ) + (w : ℚ) + 1)
  have hrhs_fub :
      intervalSum
          (fun x =>
            intervalSum (fun w => G x w * intervalSum (fun n => (n : ℚ)) (w + 1) (x + 1)) lo x)
          lo (hi + 1) =
        -intervalSum (fun x => intervalSum (fun w => F x w) lo x) lo (hi + 1) := by
    have hneg :
        -intervalSum (fun x => intervalSum (fun w => F x w) lo x) lo (hi + 1) =
          (-1 : ℚ) * intervalSum (fun x => intervalSum (fun w => F x w) lo x) lo (hi + 1) := by
      ring
    rw [hneg, ← intervalSum_mul_const]
    apply intervalSum_congr_local
    intro x _ _
    rw [← intervalSum_mul_const]
    apply intervalSum_congr_local
    intro w _ hwx
    rw [intervalSum_arith_prog (le_of_lt hwx)]
    have hsub0 : (((x - w : ℕ) : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp [G, F]
    field_simp [hsub0]
  have hFSym : ∀ x w, F x w = F w x := by
    intro x w; dsimp [F]; rw [hSym x w]; ring
  have hsq := intervalSum_sq_symm (by omega : lo ≤ hi + 1) hFSym
  have hF_diag :
      intervalSum (fun x => F x x) lo (hi + 1) =
        2 * intervalSum (fun x => (diagCharge W x : ℚ) * (x : ℚ)) lo (hi + 1) +
          (gammaCharge W lo hi : ℚ) := by
    unfold gammaCharge
    rw [cast_intIntervalSum, ← intervalSum_mul_const, ← intervalSum_add_distrib]
    apply intervalSum_congr_local
    intro x _ _
    dsimp [F, diagCharge]; ring
  have hF_full :
      intervalSum (fun x => intervalSum (fun w => F x w) lo (hi + 1)) lo (hi + 1) =
        2 * intervalSum
            (fun x => (x : ℚ) * intervalSum (fun w => (W x w : ℚ)) lo (hi + 1))
            lo (hi + 1) +
          (totalMass W lo hi : ℚ) := by
    have hsplit_F :
        intervalSum (fun x => intervalSum (fun w => F x w) lo (hi + 1)) lo (hi + 1) =
          intervalSum
              (fun x => (x : ℚ) * intervalSum (fun w => (W x w : ℚ)) lo (hi + 1))
              lo (hi + 1) +
            (intervalSum
                (fun x => intervalSum (fun w => (w : ℚ) * (W x w : ℚ)) lo (hi + 1))
                lo (hi + 1) +
              intervalSum
                (fun x => intervalSum (fun w => (W x w : ℚ)) lo (hi + 1))
                lo (hi + 1)) := by
      rw [← intervalSum_add_distrib, ← intervalSum_add_distrib]
      apply intervalSum_congr_local
      intro x _ _
      rw [← intervalSum_mul_const, ← intervalSum_add_distrib, ← intervalSum_add_distrib]
      apply intervalSum_congr_local
      intro w _ _
      dsimp [F]; ring
    have hw_eq_x :
        intervalSum
            (fun x => intervalSum (fun w => (w : ℚ) * (W x w : ℚ)) lo (hi + 1))
            lo (hi + 1) =
          intervalSum
            (fun x => (x : ℚ) * intervalSum (fun w => (W x w : ℚ)) lo (hi + 1))
            lo (hi + 1) := by
      rw [intervalSum_comm]
      apply intervalSum_congr_local
      intro w _ _
      rw [← intervalSum_mul_const]
      apply intervalSum_congr_local
      intro x _ _
      rw [hSym x w]
    have hmass_q :
        (totalMass W lo hi : ℚ) =
          intervalSum (fun x => intervalSum (fun w => (W x w : ℚ)) lo (hi + 1)) lo (hi + 1) := by
      unfold totalMass
      rw [cast_intIntervalSum]
      apply intervalSum_congr_local
      intro x _ _
      exact cast_intIntervalSum (fun w => W x w) lo (hi + 1)
    rw [hsplit_F, hw_eq_x, ← hmass_q]
    ring
  rw [hlhs_fub, hrhs_fub] at hfub
  rw [hrhs_one] at hab
  rw [hMass, Int.cast_zero] at hF_full
  linarith [hab, hfub, hsq, hF_diag, hF_full]

/-- **Universal Half-Step Conservation Law for `𝒯₋` States**:
For *every* skew-symmetric bivector `K` supported on `[lo, hi]`, the evolved state
`W = stepAntisym K` on `[lo, hi + 1]` satisfies
`∑_{k=lo}^{hi} S_cayley(k + 1) = (1/2) A(W)`. -/
theorem sum_cayleyShiftS_stepAntisym {K : Kernel2D} {lo hi : ℕ}
    (hSupp : SupportedOn K lo hi) (hSkew : IsSkewSymmetric K) :
    intervalSum (fun k => cayleyShiftS (stepAntisym K) lo (hi + 1) (k + 1)) lo (hi + 1) =
      (1 / 2 : ℚ) * (gammaCharge (stepAntisym K) lo (hi + 1) : ℚ) := by
  by_cases hlo : lo ≤ hi + 1
  · have hSym := isSymmetric_stepAntisym hSkew
    have hMass := totalMass_stepAntisym_eq_zero hSupp
    rw [sum_cayleyShiftS_eq_half_charge_sub_rowMoment hSym hlo hMass]
    have hRow0 := rowWeightedSum_stepAntisym_eq_zero hSupp hSkew
    have hRow_q :
        intervalSum
            (fun x => (x : ℚ) * intervalSum (fun w => (stepAntisym K x w : ℚ)) lo (hi + 2))
            lo (hi + 2) = 0 := by
      have hcast := cast_intIntervalSum
        (fun x => (x : ℤ) * intIntervalSum (fun w => stepAntisym K x w) lo (hi + 2)) lo (hi + 2)
      rw [hRow0, Int.cast_zero] at hcast
      rw [hcast]
      apply intervalSum_congr_local
      intro x _ _
      rw [Int.cast_mul, Int.cast_natCast, cast_intIntervalSum]
    change (1 / 2 : ℚ) * (gammaCharge (stepAntisym K) lo (hi + 1) : ℚ) -
      intervalSum
        (fun x => (x : ℚ) * intervalSum (fun w => (stepAntisym K x w : ℚ)) lo (hi + 2))
        lo (hi + 2) = (1 / 2 : ℚ) * (gammaCharge (stepAntisym K) lo (hi + 1) : ℚ)
    rw [hRow_q, sub_zero]
  · have h1 :
        intervalSum (fun k => cayleyShiftS (stepAntisym K) lo (hi + 1) (k + 1)) lo (hi + 1) =
          0 := by
      unfold intervalSum
      rw [Nat.sub_eq_zero_of_le (by omega), Finset.sum_range_zero]
    have h2 : gammaCharge (stepAntisym K) lo (hi + 1) = 0 :=
      intIntervalSum_eq_zero_of_le (by omega) _
    rw [h1, h2]
    simp

/-! ### 5. Half-Horizon Multiplicative Denominator Lock & Intrinsic Winding -/

/-- Constructive least common multiple `L_M = lcm(1, 2, ..., M)` (`L_0 = 1`). -/
def lcmUpto : ℕ → ℕ
  | 0 => 1
  | k + 1 => Nat.lcm (lcmUpto k) (k + 1)

theorem dvd_lcmUpto {d M : ℕ} (hd1 : 1 ≤ d) (hdM : d ≤ M) : d ∣ lcmUpto M := by
  induction M with
  | zero => omega
  | succ k ih =>
    unfold lcmUpto
    by_cases hdk : d = k + 1
    · subst hdk; exact Nat.dvd_lcm_right _ _
    · exact dvd_trans (ih (by omega)) (Nat.dvd_lcm_left _ _)

theorem lcmUpto_pos (M : ℕ) : 0 < lcmUpto M := by
  induction M with
  | zero => decide
  | succ k ih =>
    unfold lcmUpto
    have hdvd : Nat.lcm (lcmUpto k) (k + 1) ∣ lcmUpto k * (k + 1) :=
      Nat.lcm_dvd (dvd_mul_right (lcmUpto k) (k + 1)) (dvd_mul_left (k + 1) (lcmUpto k))
    have hprod_pos : 0 < lcmUpto k * (k + 1) := Nat.mul_pos ih (by omega)
    rcases Nat.eq_zero_or_pos (Nat.lcm (lcmUpto k) (k + 1)) with h0 | hpos
    · rw [h0] at hdvd
      have hle := Nat.le_of_dvd hprod_pos hdvd
      omega
    · exact hpos

/-- No prime `p > M` divides `lcmUpto M`. -/
theorem not_prime_dvd_lcmUpto_of_gt {p : Primes} {M : ℕ} (hgt : M < p.val) :
    ¬ (p.val ∣ lcmUpto M) := by
  induction M with
  | zero =>
    intro h1
    have hle := Nat.le_of_dvd Nat.one_pos h1
    have hp2 := p.prop.two_le
    omega
  | succ k ih =>
    intro hdvd
    unfold lcmUpto at hdvd
    have hlcm_dvd : Nat.lcm (lcmUpto k) (k + 1) ∣ lcmUpto k * (k + 1) :=
      Nat.lcm_dvd (dvd_mul_right (lcmUpto k) (k + 1)) (dvd_mul_left (k + 1) (lcmUpto k))
    have hmul_dvd : p.val ∣ lcmUpto k * (k + 1) := dvd_trans hdvd hlcm_dvd
    rcases p.prop.dvd_mul.mp hmul_dvd with hleft | hright
    · exact ih (by omega) hleft
    · have hle := Nat.le_of_dvd (by omega) hright
      omega

/-- Core denominator divisibility lemma: if `(L : ℚ) * q = (z : ℚ)`, then `q.den ∣ L`. -/
theorem den_dvd_of_mul_eq_int {L : ℕ} {q : ℚ} {z : ℤ}
    (h : (L : ℚ) * q = (z : ℚ)) : q.den ∣ L := by
  have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hq_mul : q * (q.den : ℚ) = (q.num : ℚ) := by
    calc
      q * (q.den : ℚ) = ((q.num : ℚ) / (q.den : ℚ)) * (q.den : ℚ) := by
        rw [Rat.num_div_den q]
      _ = (q.num : ℚ) := div_mul_cancel₀ _ hden0
  have hcast : (((L : ℤ) * q.num : ℤ) : ℚ) = ((z * (q.den : ℤ) : ℤ) : ℚ) := by
    push_cast
    calc
      (L : ℚ) * (q.num : ℚ) = (L : ℚ) * (q * (q.den : ℚ)) := by rw [hq_mul]
      _ = ((L : ℚ) * q) * (q.den : ℚ) := by ring
      _ = (z : ℚ) * (q.den : ℚ) := by rw [h]
  have hint : (L : ℤ) * q.num = z * (q.den : ℤ) := by exact_mod_cast hcast
  have habs : ((L : ℤ) * q.num).natAbs = (z * (q.den : ℤ)).natAbs :=
    congrArg Int.natAbs hint
  rw [Int.natAbs_mul, Int.natAbs_mul] at habs
  change L * q.num.natAbs = z.natAbs * q.den at habs
  have hdvd : q.den ∣ L * q.num.natAbs := ⟨z.natAbs, habs.trans (Nat.mul_comm _ _)⟩
  exact q.reduced.symm.dvd_of_dvd_mul_right hdvd

/-- Exact integer numerator of `lcmUpto (hi - lo) * cutFlux W lo hi n`. -/
def cutFluxScaled (W : Kernel2D) (lo hi n : ℕ) : ℤ :=
  let L := lcmUpto (hi - lo)
  if lo < n ∧ n ≤ hi then
    intIntervalSum
      (fun w =>
        intIntervalSum (fun x => -2 * W x w * ((L / (x - w) : ℕ) : ℤ)) n (hi + 1))
      lo n
  else
    0

theorem mul_lcmUpto_cutFlux (W : Kernel2D) (lo hi n : ℕ) :
    ((lcmUpto (hi - lo) : ℕ) : ℚ) * cutFlux W lo hi n =
      (cutFluxScaled W lo hi n : ℚ) := by
  let L := lcmUpto (hi - lo)
  by_cases hcond : lo < n ∧ n ≤ hi
  · unfold cutFlux cutFluxScaled
    simp only [hcond, and_self, ↓reduceIte]
    rw [cast_intIntervalSum, ← intervalSum_mul_const]
    apply intervalSum_congr_local
    intro w hw1 hw2
    rw [cast_intIntervalSum, ← intervalSum_mul_const]
    apply intervalSum_congr_local
    intro x hx1 hx2
    have hd1 : 1 ≤ x - w := by omega
    have hdM : x - w ≤ hi - lo := by omega
    have hdvd : x - w ∣ L := dvd_lcmUpto hd1 hdM
    have hmul_nat : (x - w) * (L / (x - w)) = L := Nat.mul_div_cancel' hdvd
    have hL_q : (L : ℚ) = (((x - w : ℕ) : ℚ)) * (((L / (x - w) : ℕ) : ℚ)) := by
      exact_mod_cast hmul_nat.symm
    have hsub0 : (((x - w : ℕ) : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    change (L : ℚ) * ((-2 * (W x w : ℚ)) / (((x - w : ℕ) : ℚ))) =
      ((-2 * W x w * ((L / (x - w) : ℕ) : ℤ) : ℤ) : ℚ)
    generalize L / (x - w) = q at hL_q ⊢
    rw [hL_q]
    push_cast
    field_simp [hsub0]
  · unfold cutFlux cutFluxScaled
    simp only [hcond, ↓reduceIte, mul_zero, Int.cast_zero]

/-- **Multiplicative Cut-Flux Denominator Lock**:
Every `cutFlux W lo hi n` has denominator dividing `lcmUpto (hi - lo)`. -/
theorem cutFlux_den_dvd_lcmUpto (W : Kernel2D) (lo hi n : ℕ) :
    (cutFlux W lo hi n).den ∣ lcmUpto (hi - lo) :=
  den_dvd_of_mul_eq_int (mul_lcmUpto_cutFlux W lo hi n)

/-- **Multiplicative Prime-Exponent Denominator Lock (`Q_mult ∣ L_{hi - lo}`)**:
For every prime `p`, `(primeExp W lo hi p).den ∣ lcmUpto (hi - lo)`. -/
theorem primeExp_den_dvd_lcmUpto (W : Kernel2D) (lo hi : ℕ) (p : Primes) :
    (primeExp W lo hi p).den ∣ lcmUpto (hi - lo) := by
  let z : ℤ :=
    intIntervalSum (fun n => ofPosNat n p * cutFluxScaled W lo hi n) (lo + 1) (hi + 1)
  have hmul : ((lcmUpto (hi - lo) : ℕ) : ℚ) * primeExp W lo hi p = (z : ℚ) := by
    unfold primeExp
    dsimp [z]
    rw [cast_intIntervalSum, ← intervalSum_mul_const]
    apply intervalSum_congr_local
    intro n _ _
    have hcut := mul_lcmUpto_cutFlux W lo hi n
    push_cast
    calc
      ((lcmUpto (hi - lo) : ℕ) : ℚ) * ((ofPosNat n p : ℚ) * cutFlux W lo hi n) =
          (ofPosNat n p : ℚ) * (((lcmUpto (hi - lo) : ℕ) : ℚ) * cutFlux W lo hi n) := by ring
      _ = (ofPosNat n p : ℚ) * (cutFluxScaled W lo hi n : ℚ) := by rw [hcut]
  exact den_dvd_of_mul_eq_int hmul

/-- Octave-window `[N, 2N]` specialization: `(primeExp W N (2 * N) p).den ∣ lcmUpto N`. -/
theorem primeExp_octave_den_dvd (W : Kernel2D) (N : ℕ) (p : Primes) :
    (primeExp W N (2 * N) p).den ∣ lcmUpto N := by
  have hsub : 2 * N - N = N := by omega
  simpa [hsub] using primeExp_den_dvd_lcmUpto W N (2 * N) p

/-- **Upper-Octave Prime Exclusion from Multiplicative Denominators**:
On any `[N, 2N]` window, no prime `p > N` (in particular no prime in `(N, 2N]`) ever divides
`(primeExp W N (2 * N) q).den`. -/
theorem not_prime_dvd_primeExp_den_of_gt (W : Kernel2D) {N : ℕ} {p : Primes}
    (hgt : N < p.val) (q : Primes) :
    ¬ (p.val ∣ (primeExp W N (2 * N) q).den) := fun hdvd =>
  not_prime_dvd_lcmUpto_of_gt hgt (dvd_trans hdvd (primeExp_octave_den_dvd W N q))

/-- Constructive Euclidean quotient of `z : ℤ` by `d : ℕ` (`0` if `d = 0`). -/
def intEdivNat (z : ℤ) (d : ℕ) : ℤ :=
  if d = 0 then 0
  else match z with
    | Int.ofNat m => ((m / d : ℕ) : ℤ)
    | Int.negSucc m => -(((m / d : ℕ) : ℤ) + 1)

/-- Constructive Euclidean remainder of `z : ℤ` modulo `d : ℕ` in `[0, d)`. -/
def intEmodNat (z : ℤ) (d : ℕ) : ℕ :=
  if d = 0 then 0
  else match z with
    | Int.ofNat m => m % d
    | Int.negSucc m => d - 1 - m % d

theorem intEdivNat_spec {d : ℕ} (hd : 0 < d) (z : ℤ) :
    z = (d : ℤ) * intEdivNat z d + (intEmodNat z d : ℤ) ∧ intEmodNat z d < d := by
  have hd0 : d ≠ 0 := Nat.ne_of_gt hd
  cases z with
  | ofNat m =>
    simp only [intEdivNat, intEmodNat, hd0, ↓reduceIte]
    have hdiv : d * (m / d) + m % d = m := Nat.div_add_mod m d
    have hlt : m % d < d := Nat.mod_lt m hd
    refine ⟨?_, hlt⟩
    have hcast : ((d * (m / d) + m % d : ℕ) : ℤ) = (m : ℤ) := congrArg Nat.cast hdiv
    push_cast at hcast
    exact hcast.symm
  | negSucc m =>
    simp only [intEdivNat, intEmodNat, hd0, ↓reduceIte]
    have hdiv : d * (m / d) + m % d = m := Nat.div_add_mod m d
    have hlt : m % d < d := Nat.mod_lt m hd
    refine ⟨?_, by omega⟩
    rw [Int.negSucc_eq]
    have hdiv_z : (d : ℤ) * ((m / d : ℕ) : ℤ) + ((m % d : ℕ) : ℤ) = (m : ℤ) := by
      exact_mod_cast hdiv
    have hrem_nat : (d - 1 - m % d) + (m % d + 1) = d := by omega
    have hrem_z : ((d - 1 - m % d : ℕ) : ℤ) + (((m % d : ℕ) : ℤ) + 1) = (d : ℤ) := by
      exact_mod_cast hrem_nat
    have hexp :
        (d : ℤ) * (-(((m / d : ℕ) : ℤ) + 1)) =
          -((d : ℤ) * ((m / d : ℕ) : ℤ)) - (d : ℤ) := by
      ring
    rw [hexp]
    linarith [hdiv_z, hrem_z]

/-- **Holographic Intrinsic Winding Decomposition (`intrinsicWinding`)**:
Splits any rational exponent `q ∈ ℚ` losslessly into `(w, r) ∈ ℤ × ℚ` with `q = w + r`
and `0 ≤ r < 1`. -/
def intrinsicWinding (q : ℚ) : ℤ × ℚ :=
  let w := intEdivNat q.num q.den
  (w, q - (w : ℚ))

theorem intrinsicWinding_spec (q : ℚ) :
    ((intrinsicWinding q).1 : ℚ) + (intrinsicWinding q).2 = q ∧
      0 ≤ (intrinsicWinding q).2 ∧
      (intrinsicWinding q).2 < 1 := by
  have hd : 0 < q.den := Nat.pos_of_ne_zero q.den_nz
  have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  obtain ⟨heq, hlt⟩ := intEdivNat_spec hd q.num
  let rem := intEmodNat q.num q.den
  have hrem_eq : (intrinsicWinding q).2 = (rem : ℚ) / (q.den : ℚ) := by
    have hnum_q : (q.num : ℚ) = (q.den : ℚ) * (intEdivNat q.num q.den : ℚ) + (rem : ℚ) := by
      dsimp [rem]; exact_mod_cast heq
    calc
      (intrinsicWinding q).2 = q - (intEdivNat q.num q.den : ℚ) := rfl
      _ = (q.num : ℚ) / (q.den : ℚ) - (intEdivNat q.num q.den : ℚ) := by
        rw [Rat.num_div_den q]
      _ = ((q.den : ℚ) * (intEdivNat q.num q.den : ℚ) + (rem : ℚ)) / (q.den : ℚ) -
            (intEdivNat q.num q.den : ℚ) := by
        rw [hnum_q]
      _ = ((q.den : ℚ) * (intEdivNat q.num q.den : ℚ)) / (q.den : ℚ) +
            (rem : ℚ) / (q.den : ℚ) - (intEdivNat q.num q.den : ℚ) := by
        rw [add_div]
      _ = (intEdivNat q.num q.den : ℚ) + (rem : ℚ) / (q.den : ℚ) -
            (intEdivNat q.num q.den : ℚ) := by
        rw [mul_div_cancel_left₀ _ hden0]
      _ = (rem : ℚ) / (q.den : ℚ) := by ring
  refine ⟨by unfold intrinsicWinding; dsimp; ring, ?_, ?_⟩
  · rw [hrem_eq]
    positivity
  · rw [hrem_eq]
    have hgap_pos : (0 : ℚ) < (((q.den - rem : ℕ) : ℚ)) / (q.den : ℚ) := by
      have hsub_pos : 0 < q.den - rem := by omega
      have hnum_pos : (0 : ℚ) < (((q.den - rem : ℕ) : ℚ)) := Nat.cast_pos.mpr hsub_pos
      positivity
    have hsum1 : (rem : ℚ) / (q.den : ℚ) + (((q.den - rem : ℕ) : ℚ)) / (q.den : ℚ) = 1 := by
      have hnat : rem + (q.den - rem) = q.den := by omega
      have hq : (rem : ℚ) + (((q.den - rem : ℕ) : ℚ)) = (q.den : ℚ) := by
        exact_mod_cast hnat
      field_simp [hden0]
      exact hq
    linarith [hgap_pos, hsum1]

/-- Zero-winding criterion: whenever `0 ≤ q < 1`, the true integer winding count vanishes
identically `(intrinsicWinding q).1 = 0`. -/
theorem intrinsicWinding_fst_eq_zero {q : ℚ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (intrinsicWinding q).1 = 0 ∧ (intrinsicWinding q).2 = q := by
  obtain ⟨hsum, hr0, hr1⟩ := intrinsicWinding_spec q
  let w := (intrinsicWinding q).1
  have hw_eq : (w : ℚ) = q - (intrinsicWinding q).2 := by
    dsimp [w]; linarith [hsum]
  have hlo : ((-1 : ℤ) : ℚ) < (w : ℚ) := by
    push_cast; linarith [hw_eq, hq0, hr1]
  have hhi : (w : ℚ) < ((1 : ℤ) : ℚ) := by
    push_cast; linarith [hw_eq, hq1, hr0]
  have hlo_z : (-1 : ℤ) < w := by exact_mod_cast hlo
  have hhi_z : w < 1 := by exact_mod_cast hhi
  have hw0 : w = 0 := by omega
  refine ⟨hw0, ?_⟩
  have hw0_q : ((intrinsicWinding q).1 : ℚ) = 0 := by
    change (w : ℚ) = 0; rw [hw0]; rfl
  linarith [hsum, hw0_q]

end Horizon

end ConstructiveContinuum
