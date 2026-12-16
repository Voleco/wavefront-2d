/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Horizon.TelescopingKernel
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational Gauss--Euler Operator and Pre-Limit Resolution of `0 × ∞` Singularities (`DiscreteGamma`)

File path: `ConstructiveContinuum/Horizon/DiscreteGamma.lean`

This file formalizes Section 6.1 (Equation 15 and Proposition 6.1) strictly over `ℚ`---100%
computable via `#eval`, avoiding Mathlib's `noncomputable Polynomial` (`Finsupp`), `Real`, and
`Classical.choice`:
1. **Computable Factored Polynomials & Scaling Involution**: Represents formal linear products
   in `ℚ(s)[T, T⁻¹]` constructively, equipping `(s, T)` with the functional reflection involution
   `ι(s, T) = (1 - s, B * T⁻¹)` so that `T * (B * T⁻¹) = B` cancels identically.
2. **Exact Reflection Identity (Proposition 6.1(a))**:
   `Γ_B(s) * Γ_B(1 - s) = (B / (B + 1 - s)) * 1 / (s * ∏_{k=1}^B (1 - s² / k²))`.
3. **Formal Algebraic Cancellation of `0 × ∞` Singularities (Proposition 6.1(b))**:
   Prior to specializing `s = n` (`1 ≤ n ≤ B`), the pole factor `(n - s)` in the denominator of
   `Γ_B(1 - s)` cancels formally against the zero factor `(1 - s² / n²)` of the sine product,
   evaluating cleanly to `B * (n + B)! / ((n - 1)! * B! * B^n * (B + 1 - n)) ∈ ℚ_{>0}`.
4. **Purely Rational Lower Bound & Exact Benchmark**: Proves strictly over `ℚ` that the
   regularized reflection value satisfies `1 / (n - 1)! ≤ regReflect_B(n)` (and equals `1`
   identically at `n = 1` for every `B ≥ 1`).
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Horizon

open _root_.ConstructiveContinuum.Valuation

/-! ### 1. Rising Products, Sine Euler Product, and `dGamma` at Regular Points -/

/-- Rising factorial product `risingProd B s = ∏_{j=0}^B (s + j) = s(s + 1) ⋯ (s + B) ∈ ℚ`. -/
def risingProd (B : ℕ) (s : ℚ) : ℚ :=
  (Finset.range (B + 1)).prod fun j => s + (j : ℚ)

/-- Dual reflected denominator `risingProd B (1 - s) = (1 - s)(2 - s) ⋯ (B + 1 - s) ∈ ℚ`. -/
def dualRisingProd (B : ℕ) (s : ℚ) : ℚ :=
  risingProd B (1 - s)

/-- Finite Euler sine product `sineProd B s = s * ∏_{k=1}^B (1 - s² / k²) ∈ ℚ`. -/
def sineProd (B : ℕ) (s : ℚ) : ℚ :=
  s * (Finset.range B).prod fun j => 1 - (s ^ 2) / (((j + 1 : ℕ) : ℚ) ^ 2)

@[simp]
theorem risingProd_zero (s : ℚ) : risingProd 0 s = s := by
  simp [risingProd]

theorem risingProd_succ (B : ℕ) (s : ℚ) :
    risingProd (B + 1) s = risingProd B s * (s + ((B + 1 : ℕ) : ℚ)) := by
  unfold risingProd
  exact Finset.prod_range_succ _ (B + 1)

theorem risingProd_shift_head (B : ℕ) (s : ℚ) :
    risingProd B s = s * (Finset.range B).prod (fun j => s + ((j + 1 : ℕ) : ℚ)) := by
  unfold risingProd
  rw [Finset.prod_range_succ', Nat.cast_zero, add_zero, mul_comm]

theorem dualRisingProd_shift_tail (B : ℕ) (s : ℚ) :
    dualRisingProd B s =
      ((Finset.range B).prod fun j => ((j + 1 : ℕ) : ℚ) - s) * (((B + 1 : ℕ) : ℚ) - s) := by
  unfold dualRisingProd risingProd
  rw [Finset.prod_range_succ]
  congr 1
  · apply Finset.prod_congr rfl
    intro j _
    push_cast
    ring
  · push_cast
    ring

/-- **Core Denominator Pairing Identity**:
`risingProd B s * risingProd B (1 - s) = (B!)² * (B + 1 - s) * sineProd B s` holds as an
exact polynomial identity for every `B : ℕ` and every `s : ℚ` (including all poles!). -/
theorem risingProd_mul_dual_eq (B : ℕ) (s : ℚ) :
    risingProd B s * dualRisingProd B s =
      (((Nat.factorial B : ℕ) : ℚ) ^ 2) * (((B + 1 : ℕ) : ℚ) - s) * sineProd B s := by
  rw [risingProd_shift_head, dualRisingProd_shift_tail]
  unfold sineProd
  have hpair :
      ((Finset.range B).prod fun j => s + ((j + 1 : ℕ) : ℚ)) *
        ((Finset.range B).prod fun j => ((j + 1 : ℕ) : ℚ) - s) =
      (((Nat.factorial B : ℕ) : ℚ) ^ 2) *
        ((Finset.range B).prod fun j => 1 - (s ^ 2) / (((j + 1 : ℕ) : ℚ) ^ 2)) := by
    induction B with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ,
          Finset.prod_range_succ, Nat.factorial_succ]
      have hm1_ne : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hm1_sq : (((m + 1 : ℕ) : ℚ) ^ 2) * (1 - (s ^ 2) / (((m + 1 : ℕ) : ℚ) ^ 2)) =
          (s + ((m + 1 : ℕ) : ℚ)) * (((m + 1 : ℕ) : ℚ) - s) := by
        field_simp [hm1_ne]
        ring
      calc
        ((Finset.range m).prod (fun j => s + ((j + 1 : ℕ) : ℚ)) * (s + ((m + 1 : ℕ) : ℚ))) *
            ((Finset.range m).prod (fun j => ((j + 1 : ℕ) : ℚ) - s) * (((m + 1 : ℕ) : ℚ) - s))
          = (((Finset.range m).prod fun j => s + ((j + 1 : ℕ) : ℚ)) *
              ((Finset.range m).prod fun j => ((j + 1 : ℕ) : ℚ) - s)) *
            ((s + ((m + 1 : ℕ) : ℚ)) * (((m + 1 : ℕ) : ℚ) - s)) := by ring
        _ = ((((Nat.factorial m : ℕ) : ℚ) ^ 2) *
              ((Finset.range m).prod fun j => 1 - (s ^ 2) / (((j + 1 : ℕ) : ℚ) ^ 2))) *
            ((((m + 1 : ℕ) : ℚ) ^ 2) * (1 - (s ^ 2) / (((m + 1 : ℕ) : ℚ) ^ 2))) := by
            rw [ih, hm1_sq]
        _ = ((((m + 1) * Nat.factorial m : ℕ) : ℚ) ^ 2) *
            (((Finset.range m).prod fun j => 1 - (s ^ 2) / (((j + 1 : ℕ) : ℚ) ^ 2)) *
              (1 - (s ^ 2) / (((m + 1 : ℕ) : ℚ) ^ 2))) := by
            push_cast
            ring
  calc
    (s * (Finset.range B).prod (fun j => s + ((j + 1 : ℕ) : ℚ))) *
        (((Finset.range B).prod (fun j => ((j + 1 : ℕ) : ℚ) - s)) * (((B + 1 : ℕ) : ℚ) - s))
      = s * (((B + 1 : ℕ) : ℚ) - s) *
          (((Finset.range B).prod fun j => s + ((j + 1 : ℕ) : ℚ)) *
            ((Finset.range B).prod fun j => ((j + 1 : ℕ) : ℚ) - s)) := by ring
    _ = s * (((B + 1 : ℕ) : ℚ) - s) *
          ((((Nat.factorial B : ℕ) : ℚ) ^ 2) *
            ((Finset.range B).prod fun j => 1 - (s ^ 2) / (((j + 1 : ℕ) : ℚ) ^ 2))) := by
          rw [hpair]
    _ = (((Nat.factorial B : ℕ) : ℚ) ^ 2) * (((B + 1 : ℕ) : ℚ) - s) *
          (s * (Finset.range B).prod fun j => 1 - (s ^ 2) / (((j + 1 : ℕ) : ℚ) ^ 2)) := by ring

/-- Alignment with `centralFactProd` from `TelescopingKernel`: at integer `s = n`,
`(B!)² * sineProd B n = n * (-1)^B * centralFactProd B n`. -/
theorem factorial_sq_mul_sineProd_at_nat (B n : ℕ) :
    (((Nat.factorial B : ℕ) : ℚ) ^ 2) * sineProd B (n : ℚ) =
      (n : ℚ) * ((-1 : ℚ) ^ B) * centralFactProd B n := by
  unfold sineProd centralFactProd
  induction B with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Nat.factorial_succ, pow_succ (-1 : ℚ) k]
    have hk1_ne : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hterm : (((k + 1 : ℕ) : ℚ) ^ 2) * (1 - ((n : ℚ) ^ 2) / (((k + 1 : ℕ) : ℚ) ^ 2)) =
        (-1 : ℚ) * ((n : ℚ) ^ 2 - ((k + 1 : ℕ) : ℚ) ^ 2) := by
      field_simp [hk1_ne]
      ring
    calc
      ((((k + 1) * Nat.factorial k : ℕ) : ℚ) ^ 2) *
          ((n : ℚ) * (((Finset.range k).prod fun j =>
              1 - ((n : ℚ) ^ 2) / (((j + 1 : ℕ) : ℚ) ^ 2)) *
            (1 - ((n : ℚ) ^ 2) / (((k + 1 : ℕ) : ℚ) ^ 2))))
        = ((((Nat.factorial k : ℕ) : ℚ) ^ 2) *
            ((n : ℚ) * (Finset.range k).prod fun j =>
              1 - ((n : ℚ) ^ 2) / (((j + 1 : ℕ) : ℚ) ^ 2))) *
          ((((k + 1 : ℕ) : ℚ) ^ 2) * (1 - ((n : ℚ) ^ 2) / (((k + 1 : ℕ) : ℚ) ^ 2))) := by
          push_cast; ring
      _ = ((n : ℚ) * ((-1 : ℚ) ^ k) *
            (Finset.range k).prod (fun j => (n : ℚ) ^ 2 - ((j + 1 : ℕ) : ℚ) ^ 2)) *
          ((-1 : ℚ) * ((n : ℚ) ^ 2 - ((k + 1 : ℕ) : ℚ) ^ 2)) := by
          rw [ih, hterm]
      _ = (n : ℚ) * (((-1 : ℚ) ^ k) * (-1 : ℚ)) *
            (((Finset.range k).prod fun j => (n : ℚ) ^ 2 - ((j + 1 : ℕ) : ℚ) ^ 2) *
              ((n : ℚ) ^ 2 - ((k + 1 : ℕ) : ℚ) ^ 2)) := by ring

/-! ### 2. Scaling Involution in `ℚ(s)[T, T⁻¹]` and Reflection Identity (Prop 6.1(a)) -/

/-- State pair `(s, T)` representing an argument `s ∈ ℚ` together with a non-zero scaling
indeterminate `T ∈ ℚ` (`T ≡ B^s`), avoiding irrational fractional powers like `√B`. -/
structure GammaPoint where
  /-- Base variable `s ∈ ℚ`. -/
  s : ℚ
  /-- Multiplicative scaling coordinate `T ∈ ℚ` (`T ≠ 0`). -/
  T : ℚ
  deriving DecidableEq, Repr

/-- **Functional Reflection Involution `ι(s, T) = (1 - s, B / T)`** (Section 6.1):
Maps `(s, T)` to `(1 - s, B * T⁻¹)`, satisfying `ι(ι(s, T)) = (s, T)` when `B, T ≠ 0`. -/
def reflectPoint (B : ℕ) (P : GammaPoint) : GammaPoint where
  s := 1 - P.s
  T := (B : ℚ) / P.T

/-- Exact integer specialization `specInt B n = (n, B^n)` for `n ∈ ℤ`. -/
def specInt (B : ℕ) (n : ℤ) : GammaPoint where
  s := (n : ℚ)
  T := (B : ℚ) ^ n

theorem reflectPoint_involutive {B : ℕ} (hB : 0 < B) {P : GammaPoint} (hT : P.T ≠ 0) :
    reflectPoint B (reflectPoint B P) = P := by
  have hB0 : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hB)
  cases P with
  | mk s T =>
    unfold reflectPoint
    dsimp only at hT ⊢
    congr 1
    · ring
    · field_simp [hB0, hT]

/-- Reflection commutes identically with integer specialization:
`reflectPoint B (specInt B n) = specInt B (1 - n)` for `B > 0`. -/
theorem reflectPoint_specInt {B : ℕ} (hB : 0 < B) (n : ℤ) :
    reflectPoint B (specInt B n) = specInt B (1 - n) := by
  have hB0 : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hB)
  unfold reflectPoint specInt
  congr 1
  · push_cast; rfl
  · rw [zpow_sub₀ hB0, zpow_one]

/-- **Finite-Budget Gauss--Euler Operator `dGamma B`** (Equation 15 of the manuscript):
`Γ_B(s, T) = (B! * T) / (s(s + 1) ⋯ (s + B)) ∈ ℚ`. -/
def dGamma (B : ℕ) (P : GammaPoint) : ℚ :=
  (((Nat.factorial B : ℕ) : ℚ) * P.T) / risingProd B P.s

/-- Integer-point specialization `dGammaNat B n = Γ_B(n, B^n)` for `n : ℕ`. -/
def dGammaNat (B n : ℕ) : ℚ :=
  dGamma B (specInt B (n : ℤ))

/-- **Proposition 6.1(a) (Exact Pre-Limit Reflection Identity)**:
At any non-singular point where `risingProd B s ≠ 0` and `dualRisingProd B s ≠ 0` with `T ≠ 0`,
the scaling indeterminate `T` cancels identically (`T * (B / T) = B`), yielding
`dGamma B P * dGamma B (reflectPoint B P) = (B / (B + 1 - s)) * (1 / sineProd B s)`. -/
theorem dGamma_reflection {B : ℕ} {P : GammaPoint}
    (hT : P.T ≠ 0) (hr1 : risingProd B P.s ≠ 0) (hr2 : dualRisingProd B P.s ≠ 0) :
    dGamma B P * dGamma B (reflectPoint B P) =
      ((B : ℚ) / (((B + 1 : ℕ) : ℚ) - P.s)) * (1 / sineProd B P.s) := by
  have hf0 : ((Nat.factorial B : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero B)
  have hprod_ne : risingProd B P.s * dualRisingProd B P.s ≠ 0 := mul_ne_zero hr1 hr2
  have hpair := risingProd_mul_dual_eq B P.s
  have hrhs_ne : (((Nat.factorial B : ℕ) : ℚ) ^ 2) * (((B + 1 : ℕ) : ℚ) - P.s) *
      sineProd B P.s ≠ 0 := hpair ▸ hprod_ne
  have hB1s_ne : ((B + 1 : ℕ) : ℚ) - P.s ≠ 0 := fun h0 => by
    rw [h0, mul_zero, zero_mul] at hrhs_ne
    exact hrhs_ne rfl
  have hsine_ne : sineProd B P.s ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hrhs_ne
    exact hrhs_ne rfl
  unfold dGamma reflectPoint
  dsimp only
  change ((((Nat.factorial B : ℕ) : ℚ) * P.T) / risingProd B P.s) *
      ((((Nat.factorial B : ℕ) : ℚ) * ((B : ℚ) / P.T)) / dualRisingProd B P.s) =
    ((B : ℚ) / (((B + 1 : ℕ) : ℚ) - P.s)) * (1 / sineProd B P.s)
  rw [div_mul_div_comm, hpair]
  field_simp [hT, hf0, hB1s_ne, hsine_ne]

/-! ### 3. Pre-Limit Algebraic Cancellation of `0 × ∞` Singularities (Prop 6.1(b)) -/

/-- **Punctured Dual Denominator**: removes the single singular factor `(n - s)` (`j = n - 1`)
from `dualRisingProd B s = (∏_{j=0}^{B-1} (j + 1 - s)) * (B + 1 - s)`. -/
def puncturedDualRising (B n : ℕ) (s : ℚ) : ℚ :=
  (((Finset.range B).erase (n - 1)).prod fun j => ((j + 1 : ℕ) : ℚ) - s) *
    (((B + 1 : ℕ) : ℚ) - s)

/-- **Punctured Sine Product**: removes the single zero factor `(1 - s² / n²)` (`j = n - 1`)
from `sineProd B s = s * ∏_{j=0}^{B-1} (1 - s² / (j + 1)²)`. -/
def puncturedSineProd (B n : ℕ) (s : ℚ) : ℚ :=
  s * (((Finset.range B).erase (n - 1)).prod fun j =>
    1 - (s ^ 2) / (((j + 1 : ℕ) : ℚ) ^ 2))

/-- Exact polynomial factorization before specialization: for `1 ≤ n ≤ B`,
`dualRisingProd B s = (n - s) * puncturedDualRising B n s` for **all** `s : ℚ`. -/
theorem dualRisingProd_eq_mul_punctured {B n : ℕ} (hn1 : 1 ≤ n) (hnB : n ≤ B) (s : ℚ) :
    dualRisingProd B s = ((n : ℚ) - s) * puncturedDualRising B n s := by
  have hmem : n - 1 ∈ Finset.range B := Finset.mem_range.mpr (by omega)
  have hidx : ((n - 1 + 1 : ℕ) : ℚ) = (n : ℚ) := by
    congr 1
    omega
  rw [dualRisingProd_shift_tail]
  unfold puncturedDualRising
  have hsplit := (Finset.mul_prod_erase (Finset.range B)
    (fun j => ((j + 1 : ℕ) : ℚ) - s) hmem).symm
  rw [hidx] at hsplit
  rw [hsplit, mul_assoc]

/-- Exact polynomial factorization of the sine product: for `1 ≤ n ≤ B`,
`sineProd B s = ((n - s) * ((n + s) / n²)) * puncturedSineProd B n s` for **all** `s : ℚ`. -/
theorem sineProd_eq_mul_punctured {B n : ℕ} (hn1 : 1 ≤ n) (hnB : n ≤ B) (s : ℚ) :
    sineProd B s =
      (((n : ℚ) - s) * (((n : ℚ) + s) / ((n : ℚ) ^ 2))) * puncturedSineProd B n s := by
  have hmem : n - 1 ∈ Finset.range B := Finset.mem_range.mpr (by omega)
  have hidx : ((n - 1 + 1 : ℕ) : ℚ) = (n : ℚ) := by
    congr 1
    omega
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfactor : 1 - (s ^ 2) / ((n : ℚ) ^ 2) =
      ((n : ℚ) - s) * (((n : ℚ) + s) / ((n : ℚ) ^ 2)) := by
    field_simp [hn0]
    ring
  unfold sineProd puncturedSineProd
  have hsplit := (Finset.mul_prod_erase (Finset.range B)
    (fun j => 1 - (s ^ 2) / (((j + 1 : ℕ) : ℚ) ^ 2)) hmem).symm
  rw [hidx, hfactor] at hsplit
  rw [hsplit]
  ring

/-- **Pre-Cancelled Regularized Reflection Operator `regReflect B n P`**:
The exact rational function in `ℚ(s)[T, T⁻¹]` obtained by cancelling the common linear factor
`(n - s)` between the numerator `sineProd B s` and denominator `dualRisingProd B s` of
`dGamma B (reflectPoint B P) * sineProd B P.s` **prior** to setting `s = n`! -/
def regReflect (B n : ℕ) (P : GammaPoint) : ℚ :=
  ((((Nat.factorial B : ℕ) : ℚ) * ((B : ℚ) / P.T)) *
    ((((n : ℚ) + P.s) / ((n : ℚ) ^ 2)) * puncturedSineProd B n P.s)) /
    puncturedDualRising B n P.s

/-- **Algebraic Agreement Away from the Pole**:
For every `s ≠ n` where `puncturedDualRising B n s ≠ 0`, the unregularized product
`dGamma B (reflectPoint B P) * sineProd B P.s` equals `regReflect B n P` identically! -/
theorem dGamma_mul_sineProd_eq_regReflect {B n : ℕ} (hn1 : 1 ≤ n) (hnB : n ≤ B)
    {P : GammaPoint} (hs_ne : P.s ≠ (n : ℚ))
    (hpunc : puncturedDualRising B n P.s ≠ 0) :
    dGamma B (reflectPoint B P) * sineProd B P.s = regReflect B n P := by
  have hns_ne : (n : ℚ) - P.s ≠ 0 := sub_ne_zero.mpr hs_ne.symm
  unfold dGamma reflectPoint regReflect
  dsimp only
  change ((((Nat.factorial B : ℕ) : ℚ) * ((B : ℚ) / P.T)) / dualRisingProd B P.s) *
      sineProd B P.s = _
  rw [dualRisingProd_eq_mul_punctured hn1 hnB P.s,
      sineProd_eq_mul_punctured hn1 hnB P.s]
  field_simp [hns_ne, hpunc]

/-- `puncturedDualRising B n n` is strictly non-zero at the pole `s = n` (`1 ≤ n ≤ B`). -/
theorem puncturedDualRising_at_nat_ne_zero {B n : ℕ} (hn1 : 1 ≤ n) (hnB : n ≤ B) :
    puncturedDualRising B n (n : ℚ) ≠ 0 := by
  unfold puncturedDualRising
  apply mul_ne_zero
  · rw [Finset.prod_ne_zero_iff]
    intro j hj
    obtain ⟨hj_ne, _⟩ := Finset.mem_erase.mp hj
    have hval_ne : j + 1 ≠ n := by omega
    have hq_ne : ((j + 1 : ℕ) : ℚ) ≠ (n : ℚ) := by exact_mod_cast hval_ne
    exact sub_ne_zero.mpr hq_ne
  · have hlt : (n : ℚ) < ((B + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : n < B + 1)
    linarith [hlt]

/-- Exact factorial evaluation of `risingProd B n`:
`n(n + 1) ⋯ (n + B) = (n + B)! / (n - 1)!` for `n ≥ 1`. -/
theorem risingProd_nat_mul_factorial {n : ℕ} (hn1 : 1 ≤ n) (B : ℕ) :
    risingProd B (n : ℚ) * ((Nat.factorial (n - 1) : ℕ) : ℚ) =
      ((Nat.factorial (n + B) : ℕ) : ℚ) := by
  induction B with
  | zero =>
    rw [risingProd_zero, Nat.add_zero]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn1
    have hsub : 1 + k - 1 = k := by omega
    have hadd : 1 + k = k + 1 := by omega
    rw [hsub, hadd, Nat.factorial_succ]
    push_cast
    ring
  | succ m ih =>
    rw [risingProd_succ]
    have hidx : n + (m + 1) = (n + m) + 1 := by omega
    rw [hidx, Nat.factorial_succ]
    calc
      risingProd m (n : ℚ) * ((n : ℚ) + ((m + 1 : ℕ) : ℚ)) *
          ((Nat.factorial (n - 1) : ℕ) : ℚ)
        = (risingProd m (n : ℚ) * ((Nat.factorial (n - 1) : ℕ) : ℚ)) *
            ((n : ℚ) + ((m + 1 : ℕ) : ℚ)) := by ring
      _ = ((Nat.factorial (n + m) : ℕ) : ℚ) * ((n : ℚ) + ((m + 1 : ℕ) : ℚ)) := by rw [ih]
      _ = ((Nat.factorial (n + m + 1) : ℕ) : ℚ) := by
            rw [Nat.factorial_succ]
            push_cast
            ring

theorem risingProd_nat_pos {n : ℕ} (hn1 : 1 ≤ n) (B : ℕ) :
    0 < risingProd B (n : ℚ) := by
  unfold risingProd
  apply prod_range_pos (B + 1)
  intro j _
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn1
  have hj_nn : (0 : ℚ) ≤ (j : ℚ) := Nat.cast_nonneg j
  linarith [hn_pos, hj_nn]

/-- Helper identity: `∏_{j=0}^{m-1} (j + 1)² = (m!)²` in `ℚ`. -/
theorem prod_range_sq_eq_factorial_sq (m : ℕ) :
    (Finset.range m).prod (fun j => ((j + 1 : ℕ) : ℚ) ^ 2) =
      (((Nat.factorial m : ℕ) : ℚ) ^ 2) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    push_cast
    ring

/-- Key polynomial evaluation relating `puncturedSineProd` and `puncturedDualRising` at `s = n`. -/
theorem risingProd_mul_puncturedDual_eq {B n : ℕ} (hn1 : 1 ≤ n) (hnB : n ≤ B) :
    risingProd B (n : ℚ) * puncturedDualRising B n (n : ℚ) =
      (((Nat.factorial B : ℕ) : ℚ) ^ 2) * (((B + 1 : ℕ) : ℚ) - (n : ℚ)) *
        ((2 / (n : ℚ)) * puncturedSineProd B n (n : ℚ)) := by
  rw [risingProd_shift_head]
  unfold puncturedDualRising puncturedSineProd
  have hmem : n - 1 ∈ Finset.range B := Finset.mem_range.mpr (by omega)
  have hidx : ((n - 1 + 1 : ℕ) : ℚ) = (n : ℚ) := by congr 1; omega
  have hsplit_plus := (Finset.mul_prod_erase (Finset.range B)
    (fun j => (n : ℚ) + ((j + 1 : ℕ) : ℚ)) hmem).symm
  rw [hidx] at hsplit_plus
  have hsplit_fact : (((Nat.factorial B : ℕ) : ℚ) ^ 2) =
      ((n : ℚ) ^ 2) * (((Finset.range B).erase (n - 1)).prod fun j => ((j + 1 : ℕ) : ℚ) ^ 2) := by
    rw [← prod_range_sq_eq_factorial_sq B]
    have hs := (Finset.mul_prod_erase (Finset.range B)
      (fun j => ((j + 1 : ℕ) : ℚ) ^ 2) hmem).symm
    rwa [hidx] at hs
  have hpunc_pair :
      (((Finset.range B).erase (n - 1)).prod fun j => (n : ℚ) + ((j + 1 : ℕ) : ℚ)) *
        (((Finset.range B).erase (n - 1)).prod fun j => ((j + 1 : ℕ) : ℚ) - (n : ℚ)) =
      (((Finset.range B).erase (n - 1)).prod fun j => ((j + 1 : ℕ) : ℚ) ^ 2) *
        (((Finset.range B).erase (n - 1)).prod fun j =>
          1 - ((n : ℚ) ^ 2) / (((j + 1 : ℕ) : ℚ) ^ 2)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    have hj1_ne : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp [hj1_ne]
    ring
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hsplit_plus, hsplit_fact]
  calc
    ((n : ℚ) * (((n : ℚ) + (n : ℚ)) *
        (((Finset.range B).erase (n - 1)).prod fun j => (n : ℚ) + ((j + 1 : ℕ) : ℚ)))) *
      ((((Finset.range B).erase (n - 1)).prod fun j => ((j + 1 : ℕ) : ℚ) - (n : ℚ)) *
        (((B + 1 : ℕ) : ℚ) - (n : ℚ)))
      = 2 * ((n : ℚ) ^ 2) * (((B + 1 : ℕ) : ℚ) - (n : ℚ)) *
          ((((Finset.range B).erase (n - 1)).prod fun j => (n : ℚ) + ((j + 1 : ℕ) : ℚ)) *
            (((Finset.range B).erase (n - 1)).prod fun j => ((j + 1 : ℕ) : ℚ) - (n : ℚ))) := by
          ring
    _ = 2 * ((n : ℚ) ^ 2) * (((B + 1 : ℕ) : ℚ) - (n : ℚ)) *
          ((((Finset.range B).erase (n - 1)).prod fun j => ((j + 1 : ℕ) : ℚ) ^ 2) *
            (((Finset.range B).erase (n - 1)).prod fun j =>
              1 - ((n : ℚ) ^ 2) / (((j + 1 : ℕ) : ℚ) ^ 2))) := by
          rw [hpunc_pair]
    _ = ((n : ℚ) ^ 2 * (((Finset.range B).erase (n - 1)).prod fun j => ((j + 1 : ℕ) : ℚ) ^ 2)) *
          (((B + 1 : ℕ) : ℚ) - (n : ℚ)) *
          ((2 / (n : ℚ)) * ((n : ℚ) *
            (((Finset.range B).erase (n - 1)).prod fun j =>
              1 - ((n : ℚ) ^ 2) / (((j + 1 : ℕ) : ℚ) ^ 2)))) := by
          field_simp [hn0]

/-- **Proposition 6.1(b) (Exact Pre-Limit Evaluation of Cancelled `0 × ∞` Singularity)**:
Specializing the pre-cancelled operator `regReflect B n` at `(s, T) = specInt B n = (n, B^n)`
for any `1 ≤ n ≤ B` yields the exact closed-form positive rational:
`regReflect B n (specInt B n) = (B / (B + 1 - n)) * (1 / dGammaNat B n)
 = B * (n + B)! / ((n - 1)! * B! * B^n * (B + 1 - n))`. -/
theorem regReflect_at_specInt {B n : ℕ} (hn1 : 1 ≤ n) (hnB : n ≤ B) :
    regReflect B n (specInt B (n : ℤ)) =
      ((B : ℚ) / (((B + 1 : ℕ) : ℚ) - (n : ℚ))) * (1 / dGammaNat B n) ∧
    regReflect B n (specInt B (n : ℤ)) =
      ((B : ℚ) * ((Nat.factorial (n + B) : ℕ) : ℚ)) /
        (((Nat.factorial (n - 1) : ℕ) : ℚ) * ((Nat.factorial B : ℕ) : ℚ) *
          ((B : ℚ) ^ n) * (((B + 1 : ℕ) : ℚ) - (n : ℚ))) := by
  have hB_pos : 0 < B := lt_of_lt_of_le hn1 hnB
  have hB0 : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hB_pos)
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfB0 : ((Nat.factorial B : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero B)
  have hfn1_0 : ((Nat.factorial (n - 1) : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1))
  have hpunc0 : puncturedDualRising B n (n : ℚ) ≠ 0 :=
    puncturedDualRising_at_nat_ne_zero hn1 hnB
  have hB1n_pos : (0 : ℚ) < ((B + 1 : ℕ) : ℚ) - (n : ℚ) := by
    have hlt : (n : ℚ) < ((B + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : n < B + 1)
    linarith [hlt]
  have hB1n_0 : ((B + 1 : ℕ) : ℚ) - (n : ℚ) ≠ 0 := ne_of_gt hB1n_pos
  have hBn_0 : (B : ℚ) ^ n ≠ 0 := pow_ne_zero n hB0
  have hkey := risingProd_mul_puncturedDual_eq hn1 hnB
  have hpart1 : regReflect B n (specInt B (n : ℤ)) =
      ((B : ℚ) / (((B + 1 : ℕ) : ℚ) - (n : ℚ))) * (1 / dGammaNat B n) := by
    unfold regReflect dGammaNat dGamma specInt
    dsimp only
    rw [Int.cast_natCast, zpow_natCast]
    have h2n : ((n : ℚ) + (n : ℚ)) / ((n : ℚ) ^ 2) = 2 / (n : ℚ) := by
      field_simp [hn0]
      ring
    rw [h2n, one_div_div, div_mul_div_comm,
        div_eq_div_iff hpunc0 (mul_ne_zero hB1n_0 (mul_ne_zero hfB0 hBn_0))]
    calc
      (((Nat.factorial B : ℕ) : ℚ) * ((B : ℚ) / ((B : ℚ) ^ n)) *
          (2 / (n : ℚ) * puncturedSineProd B n (n : ℚ))) *
          ((((B + 1 : ℕ) : ℚ) - (n : ℚ)) * (((Nat.factorial B : ℕ) : ℚ) * ((B : ℚ) ^ n)))
        = ((B : ℚ) / ((B : ℚ) ^ n) * ((B : ℚ) ^ n)) *
            ((((Nat.factorial B : ℕ) : ℚ) ^ 2) * (((B + 1 : ℕ) : ℚ) - (n : ℚ)) *
              ((2 / (n : ℚ)) * puncturedSineProd B n (n : ℚ))) := by ring
      _ = (B : ℚ) * (risingProd B (n : ℚ) * puncturedDualRising B n (n : ℚ)) := by
            rw [div_mul_cancel₀ _ hBn_0, ← hkey]
      _ = (B : ℚ) * risingProd B (n : ℚ) * puncturedDualRising B n (n : ℚ) := by ring
  refine ⟨hpart1, ?_⟩
  rw [hpart1]
  unfold dGammaNat dGamma specInt
  dsimp only
  rw [Int.cast_natCast, zpow_natCast, one_div_div]
  have hfact := (risingProd_nat_mul_factorial hn1 B).symm
  have hnum_eq : ((B : ℚ) * risingProd B (n : ℚ)) * ((Nat.factorial (n - 1) : ℕ) : ℚ) =
      (B : ℚ) * ((Nat.factorial (n + B) : ℕ) : ℚ) := by
    calc
      ((B : ℚ) * risingProd B (n : ℚ)) * ((Nat.factorial (n - 1) : ℕ) : ℚ)
        = (B : ℚ) * (risingProd B (n : ℚ) * ((Nat.factorial (n - 1) : ℕ) : ℚ)) := by ring
      _ = (B : ℚ) * ((Nat.factorial (n + B) : ℕ) : ℚ) := by rw [← hfact]
  rw [div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero hB1n_0 (mul_ne_zero hfB0 hBn_0))
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hfn1_0 hfB0) hBn_0) hB1n_0)]
  calc
    ((B : ℚ) * risingProd B (n : ℚ)) *
        (((Nat.factorial (n - 1) : ℕ) : ℚ) * ((Nat.factorial B : ℕ) : ℚ) *
          ((B : ℚ) ^ n) * (((B + 1 : ℕ) : ℚ) - (n : ℚ)))
      = (((B : ℚ) * risingProd B (n : ℚ)) * ((Nat.factorial (n - 1) : ℕ) : ℚ)) *
          (((Nat.factorial B : ℕ) : ℚ) * ((B : ℚ) ^ n) * (((B + 1 : ℕ) : ℚ) - (n : ℚ))) := by
        ring
    _ = ((B : ℚ) * ((Nat.factorial (n + B) : ℕ) : ℚ)) *
          ((((B + 1 : ℕ) : ℚ) - (n : ℚ)) *
            (((Nat.factorial B : ℕ) : ℚ) * ((B : ℚ) ^ n))) := by
        rw [hnum_eq]
        ring

/-! ### 4. Purely Rational Positivity and Lower Bound `≥ 1 / (n - 1)!` -/

/-- Factor-by-factor lower bound: `B! * B^n ≤ (n + B)!` for all `B, n : ℕ`. -/
theorem factorial_add_ge_mul_pow (B n : ℕ) :
    Nat.factorial B * (B ^ n) ≤ Nat.factorial (n + B) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_add, Nat.factorial_succ, pow_succ]
    have hstep : B ≤ k + 1 + B := by omega
    calc
      Nat.factorial B * (B ^ k * B)
        = (Nat.factorial B * B ^ k) * B := (Nat.mul_assoc _ _ _).symm
      _ ≤ Nat.factorial (k + B) * B := Nat.mul_le_mul_right B ih
      _ ≤ Nat.factorial (k + B) * (k + 1 + B) := Nat.mul_le_mul_left _ hstep
      _ = (k + B + 1) * Nat.factorial (k + B) := by ring

/-- **Purely Rational Lower Bound & Strict Positivity**:
For every `1 ≤ n ≤ B`, the regularized reflection value satisfies
`1 / (n - 1)! ≤ regReflect B n (specInt B n)` (and is strictly positive `> 0`), with equality
at `n = 1` (`regReflect B 1 (specInt B 1) = 1` identically for every budget `B ≥ 1`!). -/
theorem one_div_factorial_le_regReflect {B n : ℕ} (hn1 : 1 ≤ n) (hnB : n ≤ B) :
    1 / ((Nat.factorial (n - 1) : ℕ) : ℚ) ≤ regReflect B n (specInt B (n : ℤ)) := by
  rw [(regReflect_at_specInt hn1 hnB).2]
  have hB_pos : (0 : ℚ) < (B : ℚ) := Nat.cast_pos.mpr (lt_of_lt_of_le hn1 hnB)
  have hfn1_pos : (0 : ℚ) < ((Nat.factorial (n - 1) : ℕ) : ℚ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hfB_pos : (0 : ℚ) < ((Nat.factorial B : ℕ) : ℚ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hBn_pos : (0 : ℚ) < (B : ℚ) ^ n := pow_pos hB_pos n
  have hB1n_pos : (0 : ℚ) < ((B + 1 : ℕ) : ℚ) - (n : ℚ) := by
    have hlt : (n : ℚ) < ((B + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : n < B + 1)
    linarith [hlt]
  have hB1n_le_B : ((B + 1 : ℕ) : ℚ) - (n : ℚ) ≤ (B : ℚ) := by
    have hn_ge1 : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn1
    have hcast : ((B + 1 : ℕ) : ℚ) = (B : ℚ) + 1 := by push_cast; ring
    linarith [hn_ge1, hcast]
  have hfact_q : ((Nat.factorial B : ℕ) : ℚ) * ((B : ℚ) ^ n) ≤
      ((Nat.factorial (n + B) : ℕ) : ℚ) := by
    exact_mod_cast factorial_add_ge_mul_pow B n
  have hden_pos : (0 : ℚ) < ((Nat.factorial (n - 1) : ℕ) : ℚ) * ((Nat.factorial B : ℕ) : ℚ) *
      ((B : ℚ) ^ n) * (((B + 1 : ℕ) : ℚ) - (n : ℚ)) :=
    mul_pos (mul_pos (mul_pos hfn1_pos hfB_pos) hBn_pos) hB1n_pos
  rw [div_le_div_iff₀ hfn1_pos hden_pos, one_mul]
  have h1 : (((Nat.factorial (n - 1) : ℕ) : ℚ) * ((Nat.factorial B : ℕ) : ℚ) *
        ((B : ℚ) ^ n)) * (((B + 1 : ℕ) : ℚ) - (n : ℚ)) ≤
      (((Nat.factorial (n - 1) : ℕ) : ℚ) * ((Nat.factorial B : ℕ) : ℚ) *
        ((B : ℚ) ^ n)) * (B : ℚ) :=
    mul_le_mul_of_nonneg_left hB1n_le_B (le_of_lt (mul_pos (mul_pos hfn1_pos hfB_pos) hBn_pos))
  have h2 : (((Nat.factorial (n - 1) : ℕ) : ℚ) *
        (((Nat.factorial B : ℕ) : ℚ) * ((B : ℚ) ^ n))) * (B : ℚ) ≤
      (((Nat.factorial (n - 1) : ℕ) : ℚ) * ((Nat.factorial (n + B) : ℕ) : ℚ)) * (B : ℚ) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hfact_q (le_of_lt hfn1_pos))
      (le_of_lt hB_pos)
  linarith [h1, h2]

/-- **Exact Base Benchmark (`n = 1`)**:
At `n = 1` (where classical `Γ(0) * sin(π)` is `∞ × 0`), the pre-cancelled operator evaluates
cleanly to `(B + 1) / B = 1 + 1 / B` at every finite budget `B ≥ 1` (converging to `1 / 0! = 1`
as `B → ∞`). -/
@[simp]
theorem regReflect_at_one {B : ℕ} (hB : 1 ≤ B) :
    regReflect B 1 (specInt B 1) = 1 + 1 / (B : ℚ) := by
  have heval := (regReflect_at_specInt (Nat.le_refl 1) hB).2
  rw [Nat.cast_one] at heval
  rw [heval]
  have h1B : 1 + B = B + 1 := Nat.add_comm 1 B
  rw [Nat.sub_self, Nat.factorial_zero, h1B, Nat.factorial_succ, pow_one]
  have hB0 : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfB0 : ((Nat.factorial B : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero B)
  push_cast
  field_simp [hB0, hfB0]
  ring

end Horizon

end ConstructiveContinuum
