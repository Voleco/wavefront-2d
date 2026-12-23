/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Valuation.DiscreteCR
public import ConstructiveContinuum.Valuation.HarmonicCocycle
public import ConstructiveContinuum.Valuation.PreLimitField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Logarithmic Vacuum Holomorphicity and Harmonic Cocycle `∂̄`-Curvature (`CocycleCurvature`)

File path: `ConstructiveContinuum/Valuation/CocycleCurvature.lean`

This file formalizes Stage 0.3 of the constructive wavefront program, connecting the generic
discrete Cauchy--Riemann calculus (`DiscreteCR`) to the logarithmic Haar readout (`bdLog`) and
the 2D Euler--Mascheroni harmonic cocycle (`harmonicCocycle`):

1. **Multiplicative Logarithmic Vacuum (`α = PrimeVec`)**:
   * Proves that `bdLog2D B` shifts by `(ℓ, ±ℓ)` with `ℓ = (1/2) dLog_B(e_p)` under `primeStep p`,
     so `bdLog B` (and even its planar square `bdLog2D B ⋆ bdLog2D B`) satisfies the discrete
     Cauchy--Riemann equation `∂̄_p = (0, 0)` and diagonal Laplace equation `Δ_{diag, p} = (0, 0)`
     identically across ALL `PrimeVec × PrimeVec` plaquettes.
   * Computes the exact conformal plaquette Shoelace area `(1/2) * (dLog B (single p 1))² > 0`.
2. **Additive Harmonic Potential `∂̄`-Defect (`α = ℕ`)**:
   * Defines the 2D trapezoidal harmonic potential
     `trapHPotential x w = ((1/2) H̃_{xw}, (1/2) (H̃_x - H̃_w))` under forward multiplication
     `natMulStep m := (m * ·)` (zero divisibility preconditions).
   * Proves that the leading logarithmic constant `H̃_m` cancels identically inside `∂̄_m`, leaving
     pure 2-cocycle curvature:
     `∂̄_m Φ_{H̃}(x, w) = ((1/2)(γ(m, w) - γ(m, x)),`
     `                    (1/2)(γ(m, xw) + γ(m, mxw) - γ(m, x) - γ(m, w)))`.
   * Establishes exact real-part annihilation along the `σ = 1/2` diagonal `x = w` together with
     strict imaginary-part positivity (`> 0`) for every scale `m ≥ 2` and `x, w ≥ 1`, proving an
     unconditional rational `∂̄`-anomaly (`∂̄_p Φ_{H̃}(x, w) ≠ (0, 0)` everywhere on `ℕ_{>0}²`).
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Valuation

/-! ### 1. Multiplicative Logarithmic Vacuum (`α = PrimeVec`, `∂̄_p bdLog ≡ 0`) -/

/-- Curried two-variable form of `bdLog B` on `PrimeVec × PrimeVec`. -/
def bdLog2D (B : ℕ) (x w : PrimeVec) : RatPoint :=
  bdLog B ⟨x, w⟩

/-- Half prime step length `(1/2) * dLog_B(p)` in planar `(U, V)` coordinates. -/
def halfPrimeLog (B : ℕ) (p : Primes) : ℚ :=
  (1 / 2 : ℚ) * dLog B (PrimeVec.single p 1)

theorem bdLog2D_primeStep_left (B : ℕ) (p : Primes) (x w : PrimeVec) :
    bdLog2D B (primeStep p x) w =
      bdLog2D B x w + (halfPrimeLog B p, halfPrimeLog B p) := by
  have hsplit : (⟨primeStep p x, w⟩ : PrimeVec.State) =
      ⟨x, w⟩ + ⟨PrimeVec.single p 1, 0⟩ := by
    change (⟨x + PrimeVec.single p 1, w⟩ : PrimeVec.State) =
      ⟨x + PrimeVec.single p 1, w + 0⟩
    rw [add_zero]
  unfold bdLog2D
  rw [hsplit, bdLog_add]
  congr 1
  unfold bdLog halfPrimeLog PrimeVec.State.radial PrimeVec.State.angular
  dsimp only
  rw [add_zero, sub_zero]

theorem bdLog2D_primeStep_right (B : ℕ) (p : Primes) (x w : PrimeVec) :
    bdLog2D B x (primeStep p w) =
      bdLog2D B x w + (halfPrimeLog B p, -halfPrimeLog B p) := by
  have hsplit : (⟨x, primeStep p w⟩ : PrimeVec.State) =
      ⟨x, w⟩ + ⟨0, PrimeVec.single p 1⟩ := by
    change (⟨x, w + PrimeVec.single p 1⟩ : PrimeVec.State) =
      ⟨x + 0, w + PrimeVec.single p 1⟩
    rw [add_zero]
  unfold bdLog2D
  rw [hsplit, bdLog_add]
  congr 1
  unfold bdLog halfPrimeLog PrimeVec.State.radial PrimeVec.State.angular
  dsimp only
  rw [zero_add, zero_sub, dLog_neg]
  ext <;> ring

@[simp]
theorem radDiff_bdLog2D (B : ℕ) (p : Primes) (x w : PrimeVec) :
    radDiff (primeStep p) (bdLog2D B) x w = (dLog B (PrimeVec.single p 1), 0) := by
  unfold radDiff
  rw [bdLog2D_primeStep_left, bdLog2D_primeStep_right]
  unfold halfPrimeLog
  ext <;> dsimp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> ring

@[simp]
theorem angDiff_bdLog2D (B : ℕ) (p : Primes) (x w : PrimeVec) :
    angDiff (primeStep p) (bdLog2D B) x w = (0, dLog B (PrimeVec.single p 1)) := by
  unfold angDiff
  rw [bdLog2D_primeStep_left, bdLog2D_primeStep_right]
  unfold halfPrimeLog
  ext <;> dsimp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> ring

/-- **Exact Vacuum Holomorphicity Theorem (`∂̄_p bdLog_B ≡ 0`)**:
For every budget `B : ℕ`, every prime `p : Primes`, and every state `(x, w)`, the 2D rational
logarithmic readout `bdLog B` satisfies the discrete Cauchy--Riemann equation with zero error. -/
@[simp]
theorem dbar_bdLog2D (B : ℕ) (p : Primes) (x w : PrimeVec) :
    dbar (primeStep p) (bdLog2D B) x w = (0, 0) :=
  dbar_eq_zero_of_step_shift (primeStep p) (bdLog2D B) (halfPrimeLog B p)
    (bdLog2D_primeStep_left B p) (bdLog2D_primeStep_right B p) x w

theorem bdLog2D_holomorphic (B : ℕ) (p : Primes) :
    IsDiscreteHolomorphic (primeStep p) (bdLog2D B) :=
  fun x w => dbar_bdLog2D B p x w

@[simp]
theorem dbarState_bdLog (B : ℕ) (p : Primes) (P : PrimeVec.State) :
    dbarState p (bdLog B) P = (0, 0) :=
  dbar_bdLog2D B p P.x P.w

/-- **Exact Quadratic Logarithmic Holomorphicity**:
The planar square `(bdLog B P) ⋆ (bdLog B P)` is also identically discrete holomorphic along
every prime fiber `p`. -/
@[simp]
theorem dbar_bdLog2D_planarSq (B : ℕ) (p : Primes) (x w : PrimeVec) :
    dbar (primeStep p) (fun a b => planarMul (bdLog2D B a b) (bdLog2D B a b)) x w = (0, 0) :=
  dbar_planarSq_eq_zero_of_step_shift (primeStep p) (bdLog2D B) (halfPrimeLog B p)
    (bdLog2D_primeStep_left B p) (bdLog2D_primeStep_right B p) x w

@[simp]
theorem diagLaplacian_bdLog2D (B : ℕ) (p : Primes) (x w : PrimeVec) :
    diagLaplacian (primeStep p) (bdLog2D B) x w = (0, 0) :=
  diagLaplacian_eq_zero_of_holomorphic (primeStep p) (bdLog2D_holomorphic B p) x w

/-- Every prime plaquette `□_p(x, w)` sweeps exact conformal Shoelace area
`(1/2) * (dLog_B p)²` under `bdLog2D B`. -/
theorem shoelaceArea_plaquette_bdLog2D (B : ℕ) (p : Primes) (x w : PrimeVec) :
    shoelaceArea (plaquetteBoundary (primeStep p) (bdLog2D B) x w) =
      (1 / 2 : ℚ) * (dLog B (PrimeVec.single p 1)) ^ 2 := by
  rw [shoelaceArea_of_holomorphicAt (primeStep p) (bdLog2D_holomorphic B p x w),
      radDiff_bdLog2D]
  unfold normSq
  ring

theorem shoelaceArea_plaquette_bdLog2D_pos {B : ℕ} (hB : 0 < B) (p : Primes) (x w : PrimeVec) :
    0 < shoelaceArea (plaquetteBoundary (primeStep p) (bdLog2D B) x w) := by
  rw [shoelaceArea_plaquette_bdLog2D]
  have hp : 0 < dLog B (PrimeVec.single p 1) := dLog_prime_pos hB p
  exact mul_pos (by norm_num) (rat_pow_pos hp 2)

/-! ### 2. Additive Trapezoidal Potential and Exact `harmonicCocycle` `∂̄`-Curvature (`α = ℕ`) -/

/-- Forward multiplicative scaling step `n ↦ m * n` on `ℕ` (requires no divisibility). -/
def natMulStep (m n : ℕ) : ℕ :=
  m * n

/-- **2D Trapezoidal Harmonic Potential `Φ_{H̃}(x, w)`** on `ℕ × ℕ`:
`Φ_{H̃}(x, w) = ((1/2) H̃_{xw}, (1/2) (H̃_x - H̃_w)) ∈ ℚ × ℚ` (`(0, 0)`
on boundary `x = 0 ∨ w = 0`). -/
def trapHPotential (x w : ℕ) : RatPoint :=
  if x = 0 ∨ w = 0 then (0, 0)
  else ((1 / 2 : ℚ) * trapH (x * w), (1 / 2 : ℚ) * (trapH x - trapH w))

theorem trapHPotential_of_pos {x w : ℕ} (hx : 0 < x) (hw : 0 < w) :
    trapHPotential x w =
      ((1 / 2 : ℚ) * trapH (x * w), (1 / 2 : ℚ) * (trapH x - trapH w)) := by
  have hx0 : x ≠ 0 := Nat.ne_of_gt hx
  have hw0 : w ≠ 0 := Nat.ne_of_gt hw
  simp [trapHPotential, hx0, hw0]

@[simp]
theorem trapHPotential_diag_snd (x : ℕ) : (trapHPotential x x).2 = 0 := by
  by_cases hx : x = 0
  · subst hx; simp [trapHPotential]
  · simp [trapHPotential, hx]

/-- Explicit cocycle-combination vector measuring the non-holomorphic `∂̄_m`-curvature of
`trapHPotential` at scale `m` and state `(x, w)`. -/
def cocycleCurvature (m x w : ℕ) : RatPoint :=
  ((1 / 2 : ℚ) * (harmonicCocycle m w - harmonicCocycle m x),
   (1 / 2 : ℚ) * (harmonicCocycle m (x * w) + harmonicCocycle m (m * (x * w)) -
     harmonicCocycle m x - harmonicCocycle m w))

theorem angDiff_trapHPotential {m x w : ℕ} (hm : 0 < m) (hx : 0 < x) (hw : 0 < w) :
    angDiff (natMulStep m) trapHPotential x w =
      (0, trapH m - (1 / 2 : ℚ) * (harmonicCocycle m x + harmonicCocycle m w)) := by
  have hmx : 0 < m * x := Nat.mul_pos hm hx
  have hmw : 0 < m * w := Nat.mul_pos hm hw
  unfold angDiff natMulStep
  rw [trapHPotential_of_pos hmx hw, trapHPotential_of_pos hx hmw]
  have hmul : (m * x) * w = x * (m * w) := by ring
  have hrec_x := (trapH_mul_reconstruct hm hx).1
  have hrec_w := (trapH_mul_reconstruct hm hw).1
  rw [hmul, hrec_x, hrec_w]
  ext <;> dsimp only [Prod.fst_sub, Prod.snd_sub] <;> ring

theorem radDiff_trapHPotential {m x w : ℕ} (hm : 0 < m) (hx : 0 < x) (hw : 0 < w) :
    radDiff (natMulStep m) trapHPotential x w =
      (trapH m - (1 / 2 : ℚ) *
        (harmonicCocycle m (x * w) + harmonicCocycle m (m * (x * w))),
       (1 / 2 : ℚ) * (harmonicCocycle m w - harmonicCocycle m x)) := by
  have hmx : 0 < m * x := Nat.mul_pos hm hx
  have hmw : 0 < m * w := Nat.mul_pos hm hw
  have hxw : 0 < x * w := Nat.mul_pos hx hw
  have hmxw : 0 < m * (x * w) := Nat.mul_pos hm hxw
  unfold radDiff natMulStep
  rw [trapHPotential_of_pos hmx hmw, trapHPotential_of_pos hx hw]
  have hprod : (m * x) * (m * w) = m * (m * (x * w)) := by ring
  have hrec_x := (trapH_mul_reconstruct hm hx).1
  have hrec_w := (trapH_mul_reconstruct hm hw).1
  have hrec_xw := (trapH_mul_reconstruct hm hxw).1
  have hrec_mxw := (trapH_mul_reconstruct hm hmxw).1
  rw [hprod, hrec_mxw, hrec_xw, hrec_x, hrec_w]
  ext <;> dsimp only [Prod.fst_sub, Prod.snd_sub] <;> ring

/-- **Exact `∂̄`-Curvature Theorem for `trapHPotential` (Scale `m ≥ 1`)**:
The leading `trapH m` terms cancel identically between `angDiff` and `J (radDiff)`, leaving an
exact rational expression purely in terms of the 2D Euler--Mascheroni 2-cocycle `γ`:
`∂̄_m Φ_{H̃}(x, w) = cocycleCurvature m x w`. -/
theorem dbar_trapHPotential {m x w : ℕ} (hm : 0 < m) (hx : 0 < x) (hw : 0 < w) :
    dbar (natMulStep m) trapHPotential x w = cocycleCurvature m x w := by
  unfold dbar cocycleCurvature
  rw [angDiff_trapHPotential hm hx hw, radDiff_trapHPotential hm hx hw]
  unfold rot90
  ext <;> dsimp only [Prod.fst_sub, Prod.snd_sub] <;> ring

/-- **Prime-Indexed `∂̄_p`-Curvature Formula**:
Along any prime scaling step `p : Primes` and positive integers `x, w ≥ 1`,
`∂̄_p Φ_{H̃}(x, w) = ((1/2)(γ(p, w) - γ(p, x)),`
`                    (1/2)(γ(p, xw) + γ(p, pxw) - γ(p, x) - γ(p, w)))`. -/
theorem dbar_trapHPotential_prime (p : Primes) {x w : ℕ} (hx : 0 < x) (hw : 0 < w) :
    dbar (natMulStep p.val) trapHPotential x w = cocycleCurvature p.val x w :=
  dbar_trapHPotential p.prop.pos hx hw

/-! ### 3. Diagonal Symmetry (`σ = 1/2`) and Unconditional Positive `∂̄`-Anomaly -/

/-- Along the balanced `σ = 1/2` diagonal `x = w`, the real component of `cocycleCurvature`
vanishes identically (`γ(m, B) - γ(m, B) = 0`), while the imaginary component simplifies to
`(1/2) * (γ(m, B²) + γ(m, m B²) - 2 γ(m, B))`. -/
@[simp]
theorem cocycleCurvature_diag_fst (m B : ℕ) :
    (cocycleCurvature m B B).1 = 0 := by
  unfold cocycleCurvature
  dsimp only
  ring

theorem dbar_trapHPotential_diag {m B : ℕ} (hm : 0 < m) (hB : 0 < B) :
    dbar (natMulStep m) trapHPotential B B =
      (0, (1 / 2 : ℚ) * (harmonicCocycle m (B * B) +
        harmonicCocycle m (m * (B * B)) - 2 * harmonicCocycle m B)) := by
  rw [dbar_trapHPotential hm hB hB]
  unfold cocycleCurvature
  ext <;> dsimp only <;> ring

@[simp]
theorem dbar_trapHPotential_diag_fst {m B : ℕ} (hm : 0 < m) (hB : 0 < B) :
    (dbar (natMulStep m) trapHPotential B B).1 = 0 := by
  rw [dbar_trapHPotential_diag hm hB]

/-- **Strict Positivity of Imaginary `∂̄`-Curvature**:
For every nontrivial scale `m ≥ 2` and ALL `x, w ≥ 1`, `(cocycleCurvature m x w).2 > 0` holds
unconditionally! -/
theorem cocycleCurvature_snd_pos {m x w : ℕ} (hm : 2 ≤ m) (hx : 1 ≤ x) (hw : 1 ≤ w) :
    0 < (cocycleCurvature m x w).2 := by
  have hm1 : 1 ≤ m := by omega
  have hxw : 1 ≤ x * w := Nat.mul_pos hx hw
  have h1 : harmonicCocycle m x ≤ harmonicCocycle m (x * w) :=
    harmonicCocycle_mono_right hm1 hx (by
      calc
        x = x * 1 := (Nat.mul_one x).symm
        _ ≤ x * w := Nat.mul_le_mul_left x hw)
  have h2_step : harmonicCocycle m w < harmonicCocycle m (w + 1) :=
    harmonicCocycle_strictMono_right hm hw
  have h2_mono : harmonicCocycle m (w + 1) ≤ harmonicCocycle m (m * (x * w)) :=
    harmonicCocycle_mono_right hm1 (by omega) (by
      have hwx : w ≤ x * w := by
        calc
          w = 1 * w := (Nat.one_mul w).symm
          _ ≤ x * w := Nat.mul_le_mul_right w hx
      have hlt : w < m * (x * w) := by
        calc
          w ≤ x * w := hwx
          _ = 1 * (x * w) := (Nat.one_mul _).symm
          _ < 2 * (x * w) := by omega
          _ ≤ m * (x * w) := Nat.mul_le_mul_right _ hm
      omega)
  have h2 : harmonicCocycle m w < harmonicCocycle m (m * (x * w)) :=
    lt_of_lt_of_le h2_step h2_mono
  unfold cocycleCurvature
  dsimp only
  linarith [h1, h2]

/-- **Unconditional Non-Holomorphic Anomaly Theorem**:
Unlike the multiplicative vacuum `bdLog B` (where `∂̄_p ≡ (0, 0)`), the additive harmonic
potential `trapHPotential` has strictly positive `∂̄_p` defect norm `‖∂̄_p Φ_{H̃}(x, w)‖² > 0`
at EVERY positive lattice point `(x, w) ∈ ℕ_{>0}²` and EVERY prime `p : Primes`. -/
theorem normSq_dbar_trapHPotential_prime_pos (p : Primes) {x w : ℕ}
    (hx : 1 ≤ x) (hw : 1 ≤ w) :
    0 < normSq (dbar (natMulStep p.val) trapHPotential x w) := by
  rw [dbar_trapHPotential_prime p hx hw]
  have hsnd : 0 < (cocycleCurvature p.val x w).2 :=
    cocycleCurvature_snd_pos p.prop.two_le hx hw
  have hsnd_sq : 0 < (cocycleCurvature p.val x w).2 ^ 2 := rat_pow_pos hsnd 2
  have hfst_nn : 0 ≤ (cocycleCurvature p.val x w).1 ^ 2 :=
    rat_sq_nonneg (cocycleCurvature p.val x w).1
  unfold normSq
  linarith [hfst_nn, hsnd_sq]

theorem not_holomorphicAt_trapHPotential_prime (p : Primes) {x w : ℕ}
    (hx : 1 ≤ x) (hw : 1 ≤ w) :
    ¬ IsDiscreteHolomorphicAt (natMulStep p.val) trapHPotential x w := by
  intro hhol
  have hpos := normSq_dbar_trapHPotential_prime_pos p hx hw
  unfold IsDiscreteHolomorphicAt at hhol
  rw [hhol] at hpos
  unfold normSq at hpos
  norm_num at hpos

end Valuation

end ConstructiveContinuum
