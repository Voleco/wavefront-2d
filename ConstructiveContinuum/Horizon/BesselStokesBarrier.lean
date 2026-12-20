/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Valuation.HarmonicCocycle
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `𝔾_a` Stokes Gauge Automorphism of the `(n!)⁻²` Bessel System (`BesselStokesBarrier`)

File path: `ConstructiveContinuum/Horizon/BesselStokesBarrier.lean`

This module formalizes No-Go Theorem III (the Bessel--Stokes barrier) strictly within computable
rational arithmetic (zero `Real`, zero `ln`, zero `noncomputable`):

1. **Formal Logarithmic Bessel System (`besselCoeffI`, `besselCoeffK`)**:
   Constructs `a_n = 1 / (n!)²` and `b_n(γ₀) = (H_n - γ₀) / (n!)²`, proving the exact modified
   Bessel recurrences `(n + 1)² a_{n+1} = a_n` and `(n + 1)² b_{n+1} - b_n = (n + 1) a_{n+1}`.
2. **All-Order Nonlinear Wronskian Identity (`wronskianSeries_bessel`)**:
   Using the Euler derivation `θ_x(n) = 2n` on Cauchy convolutions, proves without calculus that
   the normalized Wronskian `x W_{2x}(I_0(2x), K_0(2x))` equals `-1 / 2` at `m = 0` and `0` for
   all `m ≥ 1`, and is strictly invariant under `b ↦ b - c a`.
3. **`𝔾_a` Stokes Gauge Automorphism & Companion-Elimination Self-Cancellation**:
   Proves that the coupled shear `(γ₀ ↦ γ₀ + c, K_0 ↦ K_0 - c I_0)` is an exact `𝔾_a`
   automorphism of the coefficient ODE, the 2nd-order step-`B` difference equation, the `B = 0`
   initial condition, and the nonlinear Wronskian. Consequently, the Casorati determinant and
   *any* observable that eliminates `K_0`'s homogeneous `I_0`-mode (or eliminates the logarithmic
   parameter `L_x`) is identically constant in `γ₀`.
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Horizon

open Valuation

/-! ### 1. Constructive `(n!)⁻²` Bessel Coefficients & Differential Recurrences -/

private theorem intervalSum_congr_loc {a b : ℕ} {f g : ℕ → ℚ}
    (h : ∀ k, a ≤ k → k < b → f k = g k) :
    intervalSum f a b = intervalSum g a b := by
  unfold intervalSum
  apply Finset.sum_congr rfl
  intro j hj
  have hlt := Finset.mem_range.mp hj
  exact h (a + j) (by omega) (by omega)

private theorem intervalSum_zero_rev (f : ℕ → ℚ) (m : ℕ) :
    intervalSum (fun j => f (m - j)) 0 (m + 1) = intervalSum f 0 (m + 1) := by
  induction m with
  | zero =>
    simp [intervalSum]
  | succ d ih =>
    rw [intervalSum_succ_left (Nat.zero_lt_succ (d + 1)),
        ← intervalSum_shift_one (fun j => f (d + 1 - j)) 0 (d + 1),
        intervalSum_succ_right (Nat.zero_le (d + 1))]
    have hbody :
        intervalSum (fun k => f (d + 1 - (k + 1))) 0 (d + 1) =
          intervalSum (fun k => f (d - k)) 0 (d + 1) := by
      apply intervalSum_congr_loc
      intro k _ _
      congr 1
      omega
    rw [Nat.sub_zero, hbody, ih, add_comm]

/-- Self-contained constructive factorial `n!` (`0! = 1`, `(n + 1)! = (n + 1) * n!`). -/
def factNat : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1) * factNat n

@[simp]
theorem factNat_zero : factNat 0 = 1 := rfl

theorem factNat_succ (n : ℕ) : factNat (n + 1) = (n + 1) * factNat n := rfl

theorem factNat_pos (n : ℕ) : 0 < factNat n := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [factNat_succ]
    exact Nat.mul_pos (by omega) ih

/-- Homogeneous modified Bessel coefficient `a_n = 1 / (n!)²` of `I_0(2x) = ∑ a_n x^{2n}`. -/
def besselCoeffI (n : ℕ) : ℚ :=
  1 / (((factNat n : ℕ) : ℚ) ^ 2)

/-- Companion logarithmic Bessel coefficient `b_n(γ₀) = (H_n - γ₀) / (n!)²` of
`K_0(2x) = I_0(2x)(-ln x) + ∑ b_n(γ₀) x^{2n}`. -/
def besselCoeffK (γ₀ : ℚ) (n : ℕ) : ℚ :=
  (harmonicH n - γ₀) * besselCoeffI n

@[simp]
theorem besselCoeffI_zero : besselCoeffI 0 = 1 := by
  unfold besselCoeffI
  norm_num

@[simp]
theorem besselCoeffK_zero (γ₀ : ℚ) : besselCoeffK γ₀ 0 = -γ₀ := by
  unfold besselCoeffK
  rw [harmonicH_zero, besselCoeffI_zero]
  ring

/-- Homogeneous modified Bessel series predicate `(n + 1)² a_{n+1} = a_n` (`(θ_x² - 4x²) f = 0`). -/
def IsBesselHomogeneous (a : ℕ → ℚ) : Prop :=
  ∀ n : ℕ, (((n + 1 : ℕ) : ℚ) ^ 2) * a (n + 1) = a n

/-- Inhomogeneous companion Bessel series predicate `(n + 1)² b_{n+1} - b_n = (n + 1) a_{n+1}`
(`(θ_x² - 4x²) g = 2 θ_x f` from the Jordan-block collision at `s = 0`). -/
def IsBesselCompanion (a b : ℕ → ℚ) : Prop :=
  ∀ n : ℕ, (((n + 1 : ℕ) : ℚ) ^ 2) * b (n + 1) - b n = ((n + 1 : ℕ) : ℚ) * a (n + 1)

/-- Exact homogeneous Bessel recurrence for `besselCoeffI`. -/
theorem isBesselHomogeneous_besselCoeffI : IsBesselHomogeneous besselCoeffI := by
  intro n
  unfold besselCoeffI
  rw [factNat_succ]
  have hf_pos : (0 : ℚ) < ((factNat n : ℕ) : ℚ) := Nat.cast_pos.mpr (factNat_pos n)
  have hn1_pos : (0 : ℚ) < (((n + 1 : ℕ) : ℚ)) := Nat.cast_pos.mpr (by omega)
  have hd2 : (((factNat n : ℕ) : ℚ) ^ 2) ≠ 0 := by positivity
  have hcast : ((( (n + 1) * factNat n : ℕ) : ℚ) ^ 2) =
      (((n + 1 : ℕ) : ℚ) ^ 2) * (((factNat n : ℕ) : ℚ) ^ 2) := by
    push_cast
    ring
  rw [hcast, mul_one_div, div_eq_div_iff (mul_ne_zero (by positivity) hd2) hd2]
  ring

/-- Exact companion Bessel recurrence for `besselCoeffK γ₀` at *every* rational parameter `γ₀`. -/
theorem isBesselCompanion_besselCoeffK (γ₀ : ℚ) :
    IsBesselCompanion besselCoeffI (besselCoeffK γ₀) := by
  intro n
  unfold besselCoeffK
  rw [harmonicH_succ n]
  have hn1_ne : (((n + 1 : ℕ) : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsplit :
      (((n + 1 : ℕ) : ℚ) ^ 2) *
          ((harmonicH n + 1 / (((n + 1 : ℕ) : ℚ)) - γ₀) * besselCoeffI (n + 1)) =
        (harmonicH n - γ₀) * ((((n + 1 : ℕ) : ℚ) ^ 2) * besselCoeffI (n + 1)) +
          (((n + 1 : ℕ) : ℚ) * ((((n + 1 : ℕ) : ℚ)) * (1 / (((n + 1 : ℕ) : ℚ))))) *
            besselCoeffI (n + 1) := by
    ring
  rw [hsplit, isBesselHomogeneous_besselCoeffI n, mul_one_div_cancel hn1_ne, mul_one]
  ring

/-! ### 2. Formal Cauchy Convolution & All-Order Nonlinear Wronskian Identity -/

/-- Euler scaling derivation `θ_x` on even power series `∑ u_n x^{2n}`: `(θ_x u)_n = 2 n u_n`. -/
def eulerTheta (u : ℕ → ℚ) (n : ℕ) : ℚ :=
  2 * (n : ℚ) * u n

/-- Multiplication by `4 x²` on even power series: `(shiftFour u)_0 = 0`,
`(shiftFour u)_{k+1} = 4 u_k`. -/
def shiftFour (u : ℕ → ℚ) (n : ℕ) : ℚ :=
  if n = 0 then 0 else 4 * u (n - 1)

/-- Cauchy power-series convolution `(u ⋆ v)_m = ∑_{j=0}^m u_j v_{m - j}`. -/
def cauchyConv (u v : ℕ → ℚ) (m : ℕ) : ℚ :=
  intervalSum (fun j => u j * v (m - j)) 0 (m + 1)

theorem cauchyConv_comm (u v : ℕ → ℚ) (m : ℕ) :
    cauchyConv u v m = cauchyConv v u m := by
  unfold cauchyConv
  rw [← intervalSum_zero_rev (fun j => v j * u (m - j)) m]
  apply intervalSum_congr_loc
  intro j _ hj
  have hsub : m - (m - j) = j := by omega
  rw [hsub, mul_comm]

theorem cauchyConv_add_right (u v₁ v₂ : ℕ → ℚ) (m : ℕ) :
    cauchyConv u (fun n => v₁ n + v₂ n) m = cauchyConv u v₁ m + cauchyConv u v₂ m := by
  unfold cauchyConv
  rw [← intervalSum_add_distrib]
  apply intervalSum_congr_loc
  intro j _ _
  ring

theorem cauchyConv_sub_right (u v₁ v₂ : ℕ → ℚ) (m : ℕ) :
    cauchyConv u (fun n => v₁ n - v₂ n) m = cauchyConv u v₁ m - cauchyConv u v₂ m := by
  unfold cauchyConv
  rw [← intervalSum_sub_eq]
  apply intervalSum_congr_loc
  intro j _ _
  ring

theorem cauchyConv_sub_left (u₁ u₂ v : ℕ → ℚ) (m : ℕ) :
    cauchyConv (fun n => u₁ n - u₂ n) v m = cauchyConv u₁ v m - cauchyConv u₂ v m := by
  unfold cauchyConv
  rw [← intervalSum_sub_eq]
  apply intervalSum_congr_loc
  intro j _ _
  ring

theorem cauchyConv_mul_const_right (u v : ℕ → ℚ) (c : ℚ) (m : ℕ) :
    cauchyConv u (fun n => c * v n) m = c * cauchyConv u v m := by
  unfold cauchyConv
  rw [← intervalSum_mul_const]
  apply intervalSum_congr_loc
  intro j _ _
  ring

theorem cauchyConv_mul_const_left (u v : ℕ → ℚ) (c : ℚ) (m : ℕ) :
    cauchyConv (fun n => c * u n) v m = c * cauchyConv u v m := by
  unfold cauchyConv
  rw [← intervalSum_mul_const]
  apply intervalSum_congr_loc
  intro j _ _
  ring

/-- Leibniz rule for `eulerTheta` across `cauchyConv`. -/
theorem eulerTheta_cauchyConv (u v : ℕ → ℚ) (m : ℕ) :
    eulerTheta (cauchyConv u v) m =
      cauchyConv (eulerTheta u) v m + cauchyConv u (eulerTheta v) m := by
  unfold eulerTheta cauchyConv
  rw [← intervalSum_mul_const, ← intervalSum_add_distrib]
  apply intervalSum_congr_loc
  intro j _ hj
  have hsub : (((m - j : ℕ) : ℚ)) = (m : ℚ) - (j : ℚ) := by
    have hadd : (j : ℚ) + (((m - j : ℕ) : ℚ)) = (m : ℚ) := by
      exact_mod_cast Nat.add_sub_of_le (by omega)
    linarith
  dsimp only
  rw [hsub]
  ring

theorem cauchyConv_shiftFour_right (u v : ℕ → ℚ) (m : ℕ) :
    cauchyConv u (shiftFour v) m = shiftFour (cauchyConv u v) m := by
  cases m with
  | zero =>
    unfold cauchyConv shiftFour
    rw [intervalSum_succ_right (Nat.le_refl 0), intervalSum_self]
    simp
  | succ d =>
    unfold cauchyConv
    rw [intervalSum_succ_right (Nat.zero_le (d + 1))]
    have htop : u (d + 1) * shiftFour v (d + 1 - (d + 1)) = 0 := by
      rw [Nat.sub_self]
      simp [shiftFour]
    rw [htop, add_zero]
    have hbody :
        intervalSum (fun j => u j * shiftFour v (d + 1 - j)) 0 (d + 1) =
          4 * intervalSum (fun j => u j * v (d - j)) 0 (d + 1) := by
      rw [← intervalSum_mul_const]
      apply intervalSum_congr_loc
      intro j _ hj
      have hne : d + 1 - j ≠ 0 := by omega
      have hsub : d + 1 - j - 1 = d - j := by omega
      unfold shiftFour
      simp only [hne, ↓reduceIte, hsub]
      ring
    rw [hbody]
    unfold shiftFour
    have hd_sub : d + 1 - 1 = d := by omega
    simp [hd_sub]

theorem cauchyConv_shiftFour_comm (u v : ℕ → ℚ) (m : ℕ) :
    cauchyConv u (shiftFour v) m = cauchyConv (shiftFour u) v m := by
  rw [cauchyConv_shiftFour_right, cauchyConv_comm (shiftFour u) v,
      cauchyConv_shiftFour_right]
  have hfn : cauchyConv u v = cauchyConv v u := funext (cauchyConv_comm u v)
  rw [hfn]

theorem eulerTheta_sq_of_homogeneous {a : ℕ → ℚ} (ha : IsBesselHomogeneous a) (n : ℕ) :
    eulerTheta (eulerTheta a) n = shiftFour a n := by
  cases n with
  | zero => simp [eulerTheta, shiftFour]
  | succ k =>
    unfold eulerTheta shiftFour
    have hne : k + 1 ≠ 0 := by omega
    have hsub : k + 1 - 1 = k := by omega
    simp only [hne, ↓reduceIte, hsub]
    calc
      2 * (((k + 1 : ℕ) : ℚ)) * (2 * (((k + 1 : ℕ) : ℚ)) * a (k + 1))
        = 4 * ((((k + 1 : ℕ) : ℚ) ^ 2) * a (k + 1)) := by ring
      _ = 4 * a k := by rw [ha k]

theorem eulerTheta_sq_of_companion {a b : ℕ → ℚ} (hb : IsBesselCompanion a b) (n : ℕ) :
    eulerTheta (eulerTheta b) n - 2 * eulerTheta a n = shiftFour b n := by
  cases n with
  | zero => simp [eulerTheta, shiftFour]
  | succ k =>
    unfold eulerTheta shiftFour
    have hne : k + 1 ≠ 0 := by omega
    have hsub : k + 1 - 1 = k := by omega
    simp only [hne, ↓reduceIte, hsub]
    have hk := hb k
    have h4 :
        2 * (((k + 1 : ℕ) : ℚ)) * (2 * (((k + 1 : ℕ) : ℚ)) * b (k + 1)) -
            2 * (2 * (((k + 1 : ℕ) : ℚ)) * a (k + 1)) =
          4 * ((((k + 1 : ℕ) : ℚ) ^ 2) * b (k + 1) -
            ((k + 1 : ℕ) : ℚ) * a (k + 1)) := by
      ring
    linarith [h4, hk]

/-- Power-series coefficients of the normalized Wronskian
`x W_{2x}(I_0(2x), K_0(2x)) = (1/2) * (-f² + f (θ_x g) - g (θ_x f))`
(after exact cancellation of the `(-ln x)` terms). -/
def wronskianSeries (a b : ℕ → ℚ) (m : ℕ) : ℚ :=
  (1 / 2 : ℚ) *
    (-cauchyConv a a m + cauchyConv a (eulerTheta b) m - cauchyConv b (eulerTheta a) m)

theorem wronskianSeries_zero (a b : ℕ → ℚ) :
    wronskianSeries a b 0 = -(1 / 2 : ℚ) * (a 0) ^ 2 := by
  unfold wronskianSeries cauchyConv eulerTheta
  rw [intervalSum_succ_right (Nat.le_refl 0),
      intervalSum_succ_right (Nat.le_refl 0),
      intervalSum_succ_right (Nat.le_refl 0)]
  simp only [intervalSum_self, zero_add, Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul]
  ring

theorem eulerTheta_wronskianSeries_eq_zero {a b : ℕ → ℚ}
    (ha : IsBesselHomogeneous a) (hb : IsBesselCompanion a b) (m : ℕ) :
    eulerTheta (wronskianSeries a b) m = 0 := by
  have hexpand :
      eulerTheta (wronskianSeries a b) m =
        (1 / 2 : ℚ) *
          (-eulerTheta (cauchyConv a a) m +
            eulerTheta (cauchyConv a (eulerTheta b)) m -
            eulerTheta (cauchyConv b (eulerTheta a)) m) := by
    change 2 * (m : ℚ) * wronskianSeries a b m =
      (1 / 2 : ℚ) * (-(2 * (m : ℚ) * cauchyConv a a m) +
        2 * (m : ℚ) * cauchyConv a (eulerTheta b) m -
        2 * (m : ℚ) * cauchyConv b (eulerTheta a) m)
    unfold wronskianSeries
    ring
  rw [hexpand,
      eulerTheta_cauchyConv a a m,
      eulerTheta_cauchyConv a (eulerTheta b) m,
      eulerTheta_cauchyConv b (eulerTheta a) m,
      cauchyConv_comm (eulerTheta a) a m,
      cauchyConv_comm (eulerTheta b) (eulerTheta a) m]
  have hcomp :
      cauchyConv a (eulerTheta (eulerTheta b)) m -
          2 * cauchyConv a (eulerTheta a) m =
        cauchyConv a (shiftFour b) m := by
    have hlin :
        cauchyConv a (eulerTheta (eulerTheta b)) m -
            2 * cauchyConv a (eulerTheta a) m =
          cauchyConv a (fun n => eulerTheta (eulerTheta b) n - 2 * eulerTheta a n) m := by
      rw [cauchyConv_sub_right, cauchyConv_mul_const_right]
    rw [hlin]
    unfold cauchyConv
    apply intervalSum_congr_loc
    intro j _ _
    dsimp only; rw [eulerTheta_sq_of_companion hb (m - j)]
  have hhom :
      cauchyConv b (eulerTheta (eulerTheta a)) m = cauchyConv b (shiftFour a) m := by
    unfold cauchyConv
    apply intervalSum_congr_loc
    intro j _ _
    rw [eulerTheta_sq_of_homogeneous ha (m - j)]
  have hshift_eq := cauchyConv_shiftFour_comm a b m
  have hcomm_bs := cauchyConv_comm b (shiftFour a) m
  linarith [hcomp, hhom, hshift_eq, hcomm_bs]

/-- **All-Order Nonlinear Wronskian Theorem (`x W_{2x}(I_0, K_0) = -1/2`)**:
For *every* solution pair `(a, b)` of the Bessel system, `wronskianSeries a b 0 = -(1/2) a_0²`
and `wronskianSeries a b m = 0` for all `m ≥ 1`.
In particular, for `(besselCoeffI, besselCoeffK γ₀)`,
`wronskianSeries = -1/2` at `m = 0` and `0` for all `m ≥ 1`, completely independent of `γ₀`. -/
theorem wronskianSeries_eq_of_bessel {a b : ℕ → ℚ}
    (ha : IsBesselHomogeneous a) (hb : IsBesselCompanion a b) (m : ℕ) :
    wronskianSeries a b m = if m = 0 then -(1 / 2 : ℚ) * (a 0) ^ 2 else 0 := by
  cases m with
  | zero =>
    simp [wronskianSeries_zero]
  | succ k =>
    have hne : k + 1 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    have hth := eulerTheta_wronskianSeries_eq_zero ha hb (k + 1)
    unfold eulerTheta at hth
    have hcoef_ne : 2 * (((k + 1 : ℕ) : ℚ)) ≠ 0 := by
      have hk1 : (0 : ℚ) < (((k + 1 : ℕ) : ℚ)) := Nat.cast_pos.mpr (by omega)
      positivity
    exact (mul_eq_zero.mp hth).resolve_left hcoef_ne

theorem wronskianSeries_bessel (γ₀ : ℚ) (m : ℕ) :
    wronskianSeries besselCoeffI (besselCoeffK γ₀) m =
      if m = 0 then -(1 / 2 : ℚ) else 0 := by
  rw [wronskianSeries_eq_of_bessel isBesselHomogeneous_besselCoeffI
        (isBesselCompanion_besselCoeffK γ₀) m,
      besselCoeffI_zero]
  split <;> norm_num

/-! ### 3. `𝔾_a` Stokes Gauge Automorphism & Step-`B` Partial-Sum Invariance -/

/-- Additive `𝔾_a` Stokes shear `τ_c(γ₀, b) = (γ₀ + c, b - c a)` on `(ℚ, (ℕ → ℚ))`. -/
def stokesShearSeries (a : ℕ → ℚ) (c : ℚ) (st : ℚ × (ℕ → ℚ)) : ℚ × (ℕ → ℚ) :=
  (st.1 + c, fun n => st.2 n - c * a n)

@[simp]
theorem stokesShearSeries_zero (a : ℕ → ℚ) (st : ℚ × (ℕ → ℚ)) :
    stokesShearSeries a 0 st = st := by
  cases st with
  | mk γ₀ b =>
    unfold stokesShearSeries
    simp only [add_zero, zero_mul, sub_zero]

theorem stokesShearSeries_add (a : ℕ → ℚ) (c₁ c₂ : ℚ) (st : ℚ × (ℕ → ℚ)) :
    stokesShearSeries a c₂ (stokesShearSeries a c₁ st) =
      stokesShearSeries a (c₁ + c₂) st := by
  cases st with
  | mk γ₀ b =>
    unfold stokesShearSeries
    dsimp only
    ext
    · ring
    · ring

/-- Exact compatibility of `besselCoeffK` with the `𝔾_a` Stokes shear. -/
theorem besselCoeffK_add (γ₀ c : ℚ) (n : ℕ) :
    besselCoeffK (γ₀ + c) n = besselCoeffK γ₀ n - c * besselCoeffI n := by
  unfold besselCoeffK
  ring

/-- **Exact `𝔾_a` Gauge Invariance of the Bessel System**:
For any homogeneous Bessel series `a` and any shift `c ∈ ℚ`, `stokesShearSeries a c` preserves:
1. the companion Bessel ODE `IsBesselCompanion a b`;
2. the `n = 0` initial-value coupling `b 0 + γ₀ * a 0 = 0`;
3. the nonlinear Wronskian series `wronskianSeries a b m` at every order `m`. -/
theorem stokesShear_preserves_bessel_system {a b : ℕ → ℚ} (ha : IsBesselHomogeneous a)
    (γ₀ c : ℚ) :
    (IsBesselCompanion a (fun n => b n - c * a n) ↔ IsBesselCompanion a b) ∧
    ((b 0 - c * a 0) + (γ₀ + c) * a 0 = b 0 + γ₀ * a 0) ∧
    (∀ m : ℕ, wronskianSeries a (fun n => b n - c * a n) m = wronskianSeries a b m) := by
  have hshift : ∀ n : ℕ,
      (((n + 1 : ℕ) : ℚ) ^ 2) * (b (n + 1) - c * a (n + 1)) - (b n - c * a n) =
        (((n + 1 : ℕ) : ℚ) ^ 2) * b (n + 1) - b n := by
    intro n
    have han : (((n + 1 : ℕ) : ℚ) ^ 2) * a (n + 1) = a n := ha n
    calc
      (((n + 1 : ℕ) : ℚ) ^ 2) * (b (n + 1) - c * a (n + 1)) - (b n - c * a n)
        = ((((n + 1 : ℕ) : ℚ) ^ 2) * b (n + 1) - b n) -
            c * ((((n + 1 : ℕ) : ℚ) ^ 2) * a (n + 1) - a n) := by ring
      _ = (((n + 1 : ℕ) : ℚ) ^ 2) * b (n + 1) - b n := by rw [han]; ring
  refine ⟨?_, by ring, ?_⟩
  · constructor
    · intro hcomp n
      have hn := hcomp n
      dsimp only at hn
      rw [hshift n] at hn
      exact hn
    · intro hcomp n
      dsimp only
      rw [hshift n]
      exact hcomp n
  · intro m
    have htheta :
        eulerTheta (fun k => b k - c * a k) =
          fun n => eulerTheta b n - c * eulerTheta a n := by
      funext n
      unfold eulerTheta
      ring
    unfold wronskianSeries
    rw [htheta,
        cauchyConv_sub_right a (eulerTheta b) (fun n => c * eulerTheta a n) m,
        cauchyConv_mul_const_right a (eulerTheta a) c m,
        cauchyConv_sub_left b (fun n => c * a n) (eulerTheta a) m,
        cauchyConv_mul_const_left a (eulerTheta a) c m]
    ring

/-- Finite-budget partial sum `I_{0, B}(z) = ∑_{n=0}^B a_n z^n`. -/
def besselSumI (z : ℚ) (B : ℕ) : ℚ :=
  intervalSum (fun n => besselCoeffI n * z ^ n) 0 (B + 1)

/-- Finite-budget companion partial sum
`K_{0, B}(γ₀, L_x, z) = ∑_{n=0}^B (H_n - (γ₀ + L_x)) a_n z^n`
(where `L_x ∈ ℚ` represents the logarithmic scale parameter `ln x`). -/
def besselSumK (γ₀ Lx z : ℚ) (B : ℕ) : ℚ :=
  intervalSum (fun n => besselCoeffK (γ₀ + Lx) n * z ^ n) 0 (B + 1)

/-- Shear decomposition: `K_{0, B}(γ₀, L_x, z) = K_{0, B}(0, 0, z) - (γ₀ + L_x) I_{0, B}(z)`. -/
theorem besselSumK_decomp (γ₀ Lx z : ℚ) (B : ℕ) :
    besselSumK γ₀ Lx z B = besselSumK 0 0 z B - (γ₀ + Lx) * besselSumI z B := by
  unfold besselSumK besselSumI
  rw [← intervalSum_mul_const, ← intervalSum_sub_eq]
  apply intervalSum_congr_loc
  intro n _ _
  unfold besselCoeffK
  ring

/-- Exact `B = 0` initial-value coupling `K_{0, 0} + (γ₀ + L_x) I_{0, 0} = 0` and 2nd-order
step-`B` difference recurrence for `(besselSumI, besselSumK)`. -/
theorem besselSum_initial_and_step_recurrence (γ₀ Lx z : ℚ) (B : ℕ) :
    besselSumI z 0 = 1 ∧
      besselSumK γ₀ Lx z 0 + (γ₀ + Lx) * besselSumI z 0 = 0 ∧
      (((B + 2 : ℕ) : ℚ) ^ 2) * (besselSumI z (B + 2) - besselSumI z (B + 1)) -
          z * (besselSumI z (B + 1) - besselSumI z B) = 0 ∧
      (((B + 2 : ℕ) : ℚ) ^ 2) *
          (besselSumK γ₀ Lx z (B + 2) - besselSumK γ₀ Lx z (B + 1)) -
          z * (besselSumK γ₀ Lx z (B + 1) - besselSumK γ₀ Lx z B) =
        ((B + 2 : ℕ) : ℚ) * (besselSumI z (B + 2) - besselSumI z (B + 1)) := by
  have hI0 : besselSumI z 0 = 1 := by
    unfold besselSumI
    rw [intervalSum_succ_right (Nat.le_refl 0), intervalSum_self]
    simp
  have hK0 : besselSumK γ₀ Lx z 0 = -(γ₀ + Lx) := by
    unfold besselSumK
    rw [intervalSum_succ_right (Nat.le_refl 0), intervalSum_self]
    simp
  have hdI1 : besselSumI z (B + 1) - besselSumI z B = besselCoeffI (B + 1) * z ^ (B + 1) := by
    unfold besselSumI
    rw [intervalSum_succ_right (Nat.zero_le (B + 1))]
    ring
  have hdI2 : besselSumI z (B + 2) - besselSumI z (B + 1) =
      besselCoeffI (B + 2) * z ^ (B + 1) * z := by
    unfold besselSumI
    rw [intervalSum_succ_right (Nat.zero_le (B + 2)), pow_succ z (B + 1)]
    ring
  have hdK1 : besselSumK γ₀ Lx z (B + 1) - besselSumK γ₀ Lx z B =
      besselCoeffK (γ₀ + Lx) (B + 1) * z ^ (B + 1) := by
    unfold besselSumK
    rw [intervalSum_succ_right (Nat.zero_le (B + 1))]
    ring
  have hdK2 : besselSumK γ₀ Lx z (B + 2) - besselSumK γ₀ Lx z (B + 1) =
      besselCoeffK (γ₀ + Lx) (B + 2) * z ^ (B + 1) * z := by
    unfold besselSumK
    rw [intervalSum_succ_right (Nat.zero_le (B + 2)), pow_succ z (B + 1)]
    ring
  have hrecI := isBesselHomogeneous_besselCoeffI (B + 1)
  have hrecK := isBesselCompanion_besselCoeffK (γ₀ + Lx) (B + 1)
  refine ⟨hI0, by rw [hI0, hK0]; ring, ?_, ?_⟩
  · rw [hdI1, hdI2]
    calc
      (((B + 2 : ℕ) : ℚ) ^ 2) * (besselCoeffI (B + 2) * z ^ (B + 1) * z) -
          z * (besselCoeffI (B + 1) * z ^ (B + 1))
        = ((((B + 2 : ℕ) : ℚ) ^ 2) * besselCoeffI (B + 2) - besselCoeffI (B + 1)) *
            (z ^ (B + 1) * z) := by ring
      _ = 0 * (z ^ (B + 1) * z) := by
            have h0 : (((B + 2 : ℕ) : ℚ) ^ 2) * besselCoeffI (B + 2) - besselCoeffI (B + 1) = 0 :=
              sub_eq_zero.mpr hrecI
            rw [h0]
      _ = 0 := zero_mul _
  · rw [hdK1, hdK2, hdI2]
    calc
      (((B + 2 : ℕ) : ℚ) ^ 2) * (besselCoeffK (γ₀ + Lx) (B + 2) * z ^ (B + 1) * z) -
          z * (besselCoeffK (γ₀ + Lx) (B + 1) * z ^ (B + 1))
        = ((((B + 2 : ℕ) : ℚ) ^ 2) * besselCoeffK (γ₀ + Lx) (B + 2) -
            besselCoeffK (γ₀ + Lx) (B + 1)) * (z ^ (B + 1) * z) := by ring
      _ = (((B + 2 : ℕ) : ℚ) * besselCoeffI (B + 2)) * (z ^ (B + 1) * z) := by rw [hrecK]
      _ = ((B + 2 : ℕ) : ℚ) * (besselCoeffI (B + 2) * z ^ (B + 1) * z) := by ring

/-! ### 4. Casorati & General Companion-Elimination Self-Cancellation (No-Go Theorem III) -/

/-- Discrete Casorati determinant `I_{0, B} K_{0, B+1} - I_{0, B+1} K_{0, B}` between adjacent
budget shells `B` and `B + 1`. -/
def besselCasorati (γ₀ Lx z : ℚ) (B : ℕ) : ℚ :=
  besselSumI z B * besselSumK γ₀ Lx z (B + 1) -
    besselSumI z (B + 1) * besselSumK γ₀ Lx z B

/-- **Exact Casorati Self-Cancellation Identity**:
Eliminating `L_x` via the local Casorati determinant cancels `γ₀` identically at every `B` and `z`:
`besselCasorati γ₀ Lx z B = besselCasorati 0 0 z B`. -/
theorem besselCasorati_independent_of_gamma (γ₀ Lx z : ℚ) (B : ℕ) :
    besselCasorati γ₀ Lx z B = besselCasorati 0 0 z B := by
  unfold besselCasorati
  rw [besselSumK_decomp γ₀ Lx z (B + 1),
      besselSumK_decomp γ₀ Lx z B]
  ring

/-- **Series-Level Stokes Self-Cancellation Theorem**:
Any observable `F : (ℕ → ℚ) → α` invariant under homogeneous `I_0`-shears (`b ↦ b - c a`)
evaluates identically to `F (besselCoeffK 0)` on `besselCoeffK γ₀` for *every* `γ₀ ∈ ℚ`. -/
theorem stokes_invariant_series_const_in_gamma {α : Type*} (F : (ℕ → ℚ) → α)
    (hInv : ∀ (b : ℕ → ℚ) (c : ℚ), F (fun n => b n - c * besselCoeffI n) = F b)
    (γ₁ γ₂ : ℚ) :
    F (besselCoeffK γ₁) = F (besselCoeffK γ₂) := by
  have h1 : besselCoeffK γ₁ = fun n => besselCoeffK 0 n - γ₁ * besselCoeffI n := by
    funext n
    have h := besselCoeffK_add 0 γ₁ n
    rw [zero_add] at h
    exact h
  have h2 : besselCoeffK γ₂ = fun n => besselCoeffK 0 n - γ₂ * besselCoeffI n := by
    funext n
    have h := besselCoeffK_add 0 γ₂ n
    rw [zero_add] at h
    exact h
  rw [h1, h2, hInv (besselCoeffK 0) γ₁, hInv (besselCoeffK 0) γ₂]

/-- **Partial-Sum Log-Elimination Forces `γ`-Self-Cancellation (No-Go Theorem III)**:
Any observable `G : (ℕ → ℚ) → α` on the partial-sum trajectory `B ↦ K_{0, B}(γ₀, L_x, z)` that
eliminates the logarithmic scale parameter `L_x` (`∀ γ₀ L₁ L₂, G(K(γ₀, L₁)) = G(K(γ₀, L₂))`)
is automatically constant in `γ₀`: `G (besselSumK γ₁ Lx z) = G (besselSumK γ₂ Lx z)`. -/
theorem log_elimination_forces_gamma_invariance {α : Type*} (z : ℚ) (G : (ℕ → ℚ) → α)
    (hElimLog : ∀ γ₀ L₁ L₂ : ℚ, G (besselSumK γ₀ L₁ z) = G (besselSumK γ₀ L₂ z))
    (γ₁ γ₂ Lx : ℚ) :
    G (besselSumK γ₁ Lx z) = G (besselSumK γ₂ Lx z) := by
  have hshift : ∀ γ₀ L : ℚ, besselSumK γ₀ L z = besselSumK 0 (γ₀ + L) z := by
    intro γ₀ L
    funext B
    unfold besselSumK
    rw [zero_add]
  rw [hshift γ₁ Lx, hshift γ₂ Lx,
      hElimLog 0 (γ₁ + Lx) 0, hElimLog 0 (γ₂ + Lx) 0]

end Horizon

end ConstructiveContinuum
