/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Valuation.LogCalibration
public import ConstructiveContinuum.Clifford.ExactUnitary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Pre-Limit Loop Algebra, Asymptotic Freedom, and Horizon-Invariant RG (`FiniteLoopRG`)

File path: `ConstructiveContinuum/Physics/FiniteLoopRG.lean`

This file completes the `Physics/` layer by reconstructing the archetypal ultraviolet-divergent
quantum model---2D attractive contact (`δ`-function) scattering and dimensional transmutation
(Jackiw 1991)---strictly over `ℚ` without `∞ - ∞` counterterms, `Real.log`, or `Classical.choice`:
1. **UV-Finite Hyperbolic Bubble Sum (`loopBubble B E M`)**:
   Replaces the divergent continuum integral `∫_{E}^{M} du / u → ∞` with the exact rational
   Shoelace/trapezoidal sum `trapSum (E * B) (M * B) ∈ ℚ`.
2. **Exact Discrete Renormalization Group Semigroup (`runningCoupling`)**:
   Using exact interval additivity of `trapSum`, the inverse coupling shifts linearly across
   scales (`1/g(M₂) - 1/g(M₁) = trapSum (M₁ B) (M₂ B)`), forming an **exact** transitive RG flow
   with zero perturbative beta-function truncation error!
3. **Purely Rational Asymptotic Freedom (`runningCoupling_strict_anti`)**:
   Proves unconditionally in `ℚ` that `0 < g_B(M₂) < g_B(M₁)` for all `M₁ < M₂`: the effective
   attractive coupling weakens monotonically at high energy without hitting a Landau pole.
4. **Exact Cutoff & Scale Invariance of Scattering `T`-Matrix (`tMatrix_scale_invariant`)**:
   Eliminating the bare coupling in favor of a physical reference scale (or bound-state pole
   `E_bind` via dimensional transmutation) renders the physical `T`-matrix **identically
   independent** of the UV cutoff `Λ` and sliding RG scale `M`!
5. **Sub-Resolution Budget Stability (`tMatrixInv_refinement_bound`)**:
   Invoking `LogCalibration.trapSum_scale_bounds`, refining the underlying lattice budget
   `B ↦ m * B` shifts `T⁻¹(E)` by at most `1 / (8 * B²)` without ad-hoc counterterm retuning!
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Physics

open Valuation Valuation.RatComplex Clifford

/-! ### 1. UV-Finite 2D Quantum Loop Bubble (`loopBubble`) -/

/-- **Finite-Budget 2D Loop Bubble `loopBubble B E₁ E₂ ∈ ℚ`**:
Evaluates the 1-loop momentum-squared bubble between discrete energy scales `E₁` and `E₂` at
resolution budget `B` as the exact hyperbolic Shoelace area `trapSum (E₁ * B) (E₂ * B)`. -/
def loopBubble (B E₁ E₂ : ℕ) : ℚ :=
  trapSum (E₁ * B) (E₂ * B)

@[simp]
theorem loopBubble_self (B E : ℕ) : loopBubble B E E = 0 := by
  unfold loopBubble trapSum
  exact intervalSum_self _ _

/-- **Exact Scale Additivity (Wess--Zumino / Callan--Symanzik Consistency)**:
For ordered energy scales `E₁ ≤ E₂ ≤ E₃`, the loop bubble splits with **zero error**:
`loopBubble B E₁ E₂ + loopBubble B E₂ E₃ = loopBubble B E₁ E₃`. -/
theorem loopBubble_add_adjacent {B E₁ E₂ E₃ : ℕ} (h12 : E₁ ≤ E₂) (h23 : E₂ ≤ E₃) :
    loopBubble B E₁ E₂ + loopBubble B E₂ E₃ = loopBubble B E₁ E₃ := by
  unfold loopBubble trapSum
  exact intervalSum_add_adjacent
    (Nat.mul_le_mul_right B h12) (Nat.mul_le_mul_right B h23) trapStep

theorem loopBubble_nonneg {B E₁ E₂ : ℕ} (hB : 0 < B) (hE1 : 0 < E₁) :
    0 ≤ loopBubble B E₁ E₂ := by
  unfold loopBubble trapSum
  apply intervalSum_nonneg
  intro k hk _
  have hk_pos : 0 < k := lt_of_lt_of_le (Nat.mul_pos hE1 hB) hk
  exact le_of_lt (trapStep_pos hk_pos)

/-- Strict positivity of the loop radiative shift across any non-trivial UV step `E₁ < E₂`. -/
theorem loopBubble_pos {B E₁ E₂ : ℕ} (hB : 0 < B) (hE1 : 0 < E₁) (h12 : E₁ < E₂) :
    0 < loopBubble B E₁ E₂ := by
  have hlt : E₁ * B < E₂ * B := (Nat.mul_lt_mul_right hB).mpr h12
  unfold loopBubble trapSum
  rw [intervalSum_succ_left hlt]
  have hhead : 0 < trapStep (E₁ * B) := trapStep_pos (Nat.mul_pos hE1 hB)
  have htail : 0 ≤ intervalSum trapStep (E₁ * B + 1) (E₂ * B) :=
    intervalSum_nonneg fun k hk _ =>
      le_of_lt (trapStep_pos (lt_of_lt_of_le (Nat.mul_pos hE1 hB) (by omega)))
  linarith [hhead, htail]

/-- Connection to our prime-basis unnormalized logarithm `wtLog`: for any prime scale ratio `p`,
`loopBubble B 1 p = wtLogPrime B p`! -/
theorem loopBubble_one_prime (B : ℕ) (p : Primes) :
    loopBubble B 1 p.val = wtLogPrime B p := by
  unfold loopBubble wtLogPrime
  rw [Nat.one_mul]

/-- Exact signed radiative difference `signedLoopShift B E₁ E₂ ∈ ℚ` valid for arbitrary
(unordered) positive energy scales `E₁, E₂`:
`signedLoopShift B E₁ E₂ = trapSum (1 * B) (E₂ * B) - trapSum (1 * B) (E₁ * B)`. -/
def signedLoopShift (B E₁ E₂ : ℕ) : ℚ :=
  loopBubble B 1 E₂ - loopBubble B 1 E₁

@[simp]
theorem signedLoopShift_self (B E : ℕ) : signedLoopShift B E E = 0 :=
  sub_self _

theorem signedLoopShift_skew (B E₁ E₂ : ℕ) :
    signedLoopShift B E₁ E₂ = -signedLoopShift B E₂ E₁ := by
  unfold signedLoopShift
  ring

/-- **Exact 1-Cocycle Law for `signedLoopShift`**:
For **any** three scales `E₁, E₂, E₃ : ℕ` (in any order!),
`signedLoopShift B E₁ E₂ + signedLoopShift B E₂ E₃ = signedLoopShift B E₁ E₃`! -/
theorem signedLoopShift_trans (B E₁ E₂ E₃ : ℕ) :
    signedLoopShift B E₁ E₂ + signedLoopShift B E₂ E₃ = signedLoopShift B E₁ E₃ := by
  unfold signedLoopShift
  ring

/-- Whenever `1 ≤ E₁ ≤ E₂`, `signedLoopShift B E₁ E₂` equals `loopBubble B E₁ E₂`! -/
theorem signedLoopShift_eq_loopBubble {B E₁ E₂ : ℕ} (h1 : 1 ≤ E₁) (h12 : E₁ ≤ E₂) :
    signedLoopShift B E₁ E₂ = loopBubble B E₁ E₂ := by
  unfold signedLoopShift
  have hadd := loopBubble_add_adjacent h1 h12 (B := B)
  linarith [hadd]

/-! ### 2. Exact Discrete Renormalization Group Flow & Asymptotic Freedom -/

/-- **Inverse Running Coupling `invCoupling B invG_ref M_ref M`**:
Given inverse coupling `invG_ref = 1 / g(M_ref)` measured at reference scale `M_ref`,
returns the exact inverse running coupling `1 / g(M)` at scale `M`. -/
def invCoupling (B : ℕ) (invG_ref : ℚ) (M_ref M : ℕ) : ℚ :=
  invG_ref + signedLoopShift B M_ref M

/-- **Running Effective Coupling `runningCoupling B g_ref M_ref M ∈ ℚ`**:
`g(M) = g_ref / (1 + g_ref * signedLoopShift B M_ref M)`. -/
def runningCoupling (B : ℕ) (g_ref : ℚ) (M_ref M : ℕ) : ℚ :=
  1 / invCoupling B (1 / g_ref) M_ref M

@[simp]
theorem invCoupling_self (B : ℕ) (invG_ref : ℚ) (M : ℕ) :
    invCoupling B invG_ref M M = invG_ref := by
  unfold invCoupling
  rw [signedLoopShift_self, add_zero]

@[simp]
theorem runningCoupling_self (B : ℕ) (g_ref : ℚ) (M : ℕ) :
    runningCoupling B g_ref M M = g_ref := by
  unfold runningCoupling
  rw [invCoupling_self, one_div_one_div]

/-- **Exact Non-Perturbative RG Group Law (Zero Truncation Drift!)**:
Flowing from `M₁ → M₂` and then from `M₂ → M₃` reproduces the direct flow `M₁ → M₃`
**identically** in `ℚ`! -/
theorem invCoupling_semigroup (B : ℕ) (invG₁ : ℚ) (M₁ M₂ M₃ : ℕ) :
    invCoupling B (invCoupling B invG₁ M₁ M₂) M₂ M₃ =
      invCoupling B invG₁ M₁ M₃ := by
  unfold invCoupling
  rw [add_assoc, signedLoopShift_trans]

theorem runningCoupling_group_law (B : ℕ) (g₁ : ℚ) (M₁ M₂ M₃ : ℕ) :
    runningCoupling B (runningCoupling B g₁ M₁ M₂) M₂ M₃ =
      runningCoupling B g₁ M₁ M₃ := by
  unfold runningCoupling
  have hcancel : 1 / (1 / invCoupling B (1 / g₁) M₁ M₂) = invCoupling B (1 / g₁) M₁ M₂ :=
    one_div_one_div _
  rw [hcancel, invCoupling_semigroup]

/-- **Purely Rational Asymptotic Freedom Theorem**:
For any attractive interaction `g_ref > 0` at scale `M_ref ≥ 1`, as the probing energy scale
increases `M_ref ≤ M₁ < M₂` (`B ≥ 1`):
1. Both running couplings remain strictly positive and finite (zero Landau pole in the UV!);
2. `runningCoupling B g_ref M_ref M₂ < runningCoupling B g_ref M_ref M₁` (strictly weakens!). -/
theorem runningCoupling_strict_anti {B M_ref M₁ M₂ : ℕ} {g_ref : ℚ}
    (hB : 0 < B) (hg : 0 < g_ref) (hM_ref : 1 ≤ M_ref)
    (h1 : M_ref ≤ M₁) (h12 : M₁ < M₂) :
    0 < runningCoupling B g_ref M_ref M₂ ∧
    runningCoupling B g_ref M_ref M₂ < runningCoupling B g_ref M_ref M₁ := by
  have hinv_g_pos : 0 < 1 / g_ref := one_div_pos.mpr hg
  have hshift1_nn : 0 ≤ signedLoopShift B M_ref M₁ := by
    rw [signedLoopShift_eq_loopBubble hM_ref h1]
    exact loopBubble_nonneg hB hM_ref
  have hstep_pos : 0 < loopBubble B M₁ M₂ :=
    loopBubble_pos hB (lt_of_lt_of_le Nat.zero_lt_one (le_trans hM_ref h1)) h12
  have hinv1_pos : 0 < invCoupling B (1 / g_ref) M_ref M₁ := by
    unfold invCoupling
    linarith [hinv_g_pos, hshift1_nn]
  have hinv_diff : invCoupling B (1 / g_ref) M_ref M₂ -
      invCoupling B (1 / g_ref) M_ref M₁ = loopBubble B M₁ M₂ := by
    have hsemi := invCoupling_semigroup B (1 / g_ref) M_ref M₁ M₂
    rw [← hsemi]
    unfold invCoupling
    rw [signedLoopShift_eq_loopBubble (le_trans hM_ref h1) (Nat.le_of_lt h12)]
    ring
  have hinv2_gt : invCoupling B (1 / g_ref) M_ref M₁ <
      invCoupling B (1 / g_ref) M_ref M₂ := by
    linarith [hinv_diff, hstep_pos]
  have hinv2_pos : 0 < invCoupling B (1 / g_ref) M_ref M₂ :=
    lt_trans hinv1_pos hinv2_gt
  unfold runningCoupling
  refine ⟨one_div_pos.mpr hinv2_pos, ?_⟩
  rw [div_lt_div_iff₀ hinv2_pos hinv1_pos, one_mul, one_mul]
  exact hinv2_gt

/-! ### 3. Exact Cutoff & Scale Invariance of Physical `T`-Matrix (Dimensional Transmutation) -/

/-- **Unrenormalized (Bare-Cutoff) Inverse `T`-Matrix `bareTInv B invG_Λ Λ E`**:
In finite-cutoff lattice regularization at UV scale `Λ ≥ E ≥ 1`, one-loop lippmann-Schwinger
resummation gives `T⁻¹(E) = 1 / g_0(Λ) - loopBubble B E Λ`. -/
def bareTInv (B : ℕ) (invG_Λ : ℚ) (Λ E : ℕ) : ℚ :=
  invG_Λ - loopBubble B E Λ

/-- **Renormalized Physical Inverse `T`-Matrix `renormTInv B invG_ref M_ref E`**:
Expressed directly in terms of a finite renormalization scale `(M_ref, invG_ref)` without
mentioning any infinite cutoff `Λ`. -/
def renormTInv (B : ℕ) (invG_ref : ℚ) (M_ref E : ℕ) : ℚ :=
  invG_ref - signedLoopShift B E M_ref

/-- **Theorem 1 (Exact Cancellation of UV Cutoff `Λ` Without `∞ - ∞`!)**:
Matching the bare coupling at UV cutoff `Λ` via `invG_Λ = invCoupling B invG_ref M_ref Λ`
(`1 ≤ E ≤ Λ`) makes `bareTInv B invG_Λ Λ E` **identically equal** to
`renormTInv B invG_ref M_ref E`---every dependence on the UV cutoff `Λ` cancels algebraically! -/
theorem bareTInv_eq_renormTInv {B M_ref E Λ : ℕ} (invG_ref : ℚ)
    (hE1 : 1 ≤ E) (hEΛ : E ≤ Λ) :
    bareTInv B (invCoupling B invG_ref M_ref Λ) Λ E =
      renormTInv B invG_ref M_ref E := by
  unfold bareTInv renormTInv invCoupling
  rw [← signedLoopShift_eq_loopBubble hE1 hEΛ]
  have hcocycle := signedLoopShift_trans B E M_ref Λ
  linarith [hcocycle]

/-- **Theorem 2 (Exact Callan--Symanzik Sliding-Scale Invariance)**:
Sliding the arbitrary renormalization reference scale from `(M₁, invG₁)` to
`(M₂, invCoupling B invG₁ M₁ M₂)` leaves the physical scattering observable `renormTInv`
**strictly invariant** at every energy `E`! -/
theorem renormTInv_scale_invariant (B : ℕ) (invG₁ : ℚ) (M₁ M₂ E : ℕ) :
    renormTInv B (invCoupling B invG₁ M₁ M₂) M₂ E =
      renormTInv B invG₁ M₁ E := by
  unfold renormTInv invCoupling
  have hcocycle := signedLoopShift_trans B E M₁ M₂
  linarith [hcocycle]

/-- **Dimensional Transmutation (`boundStateTInv B E_bind E`)**:
Trading the dimensionless coupling `invG_ref` completely for the physical bound-state energy
scale `E_bind ≥ 1` (where `T⁻¹(E_bind) = 0`, i.e., `invG(E_bind) = 0`):
`T⁻¹(E) = signedLoopShift B E_bind E`! -/
def boundStateTInv (B E_bind E : ℕ) : ℚ :=
  renormTInv B 0 E_bind E

theorem boundStateTInv_eq_shift (B E_bind E : ℕ) :
    boundStateTInv B E_bind E = signedLoopShift B E_bind E := by
  unfold boundStateTInv renormTInv
  rw [zero_sub, signedLoopShift_skew, neg_neg]

/-- **Exact Bound-State Pole & Unitary Elastic Phase Shift**:
1. `boundStateTInv B E_bind E_bind = 0` (exact bound-state resonance pole at `E = E_bind`);
2. For scattering above threshold `1 ≤ E_bind < E` (`B ≥ 1`), `0 < boundStateTInv B E_bind E`;
3. Mapping the real reaction `K`-matrix `K(E) = -1 / (π_B * T⁻¹(E))` onto the `S`-matrix via
   our 1D Cayley transform `sMatrix B E_bind E = rotorComplex (K(E))` satisfies **exact
   elastic `S`-matrix unitarity `|S(E)|² = 1`** at every finite budget `B`! -/
def elasticSMatrix (B E_bind E : ℕ) : RatComplex :=
  rotorComplex (-(1 / (dPi B * boundStateTInv B E_bind E)))

theorem dimensional_transmutation_properties {B E_bind E : ℕ}
    (hB : 0 < B) (hEb : 1 ≤ E_bind) (hlt : E_bind < E) :
    boundStateTInv B E_bind E_bind = 0 ∧
    0 < boundStateTInv B E_bind E ∧
    (elasticSMatrix B E_bind E).normSq = 1 := by
  refine ⟨?_, ?_, normSq_rotorComplex _⟩
  · rw [boundStateTInv_eq_shift, signedLoopShift_self]
  · rw [boundStateTInv_eq_shift, signedLoopShift_eq_loopBubble hEb (Nat.le_of_lt hlt)]
    exact loopBubble_pos hB hEb hlt

/-! ### 4. Sub-Resolution Budget Stability Without Counterterm Retuning -/

/-- **Theorem 3 (UV Budget-Refinement Convergence Without Ad-Hoc Retuning!)**:
For any bound-state scale `1 ≤ E_bind ≤ E`, refining the underlying wavefront resolution budget
from `B ≥ 1` to `m * B` (`m ≥ 1`) requires **zero infinite counterterms**: the physical inverse
amplitude `boundStateTInv` decreases monotonically and shifts by at most `1 / (8 * (E_bind * B)²)`
(`≤ 1 / (8 * B²)`), guaranteeing Cauchy convergence purely inside `ℚ`! -/
theorem boundStateTInv_refinement_bound {B m E_bind E : ℕ}
    (hB : 0 < B) (hm : 0 < m) (hEb : 1 ≤ E_bind) (hEE : E_bind ≤ E) :
    0 ≤ boundStateTInv B E_bind E - boundStateTInv (m * B) E_bind E ∧
    boundStateTInv B E_bind E - boundStateTInv (m * B) E_bind E ≤
      1 / (8 * (B : ℚ) ^ 2) := by
  rw [boundStateTInv_eq_shift, boundStateTInv_eq_shift,
      signedLoopShift_eq_loopBubble hEb hEE,
      signedLoopShift_eq_loopBubble hEb hEE]
  unfold loopBubble
  by_cases hEq : E_bind = E
  · subst hEq
    unfold trapSum
    rw [intervalSum_self, intervalSum_self, sub_self]
    exact ⟨le_refl 0, by positivity⟩
  · have hEbB_pos : 0 < E_bind * B := Nat.mul_pos hEb hB
    have hEb_ge1 : (1 : ℚ) ≤ (E_bind : ℚ) := Nat.cast_le.mpr hEb
    -- Apply block-by-block symmetric pairing bound over `[E_bind * B, E * B)`
    have hle : E_bind * B ≤ E * B := Nat.mul_le_mul_right B hEE
    have hblock : trapSum (E_bind * (m * B)) (E * (m * B)) =
        intervalSum (fun k => trapSum (m * k) (m * (k + 1))) (E_bind * B) (E * B) := by
      unfold trapSum
      have hm1 : E_bind * (m * B) = m * (E_bind * B) := by ring
      have hm2 : E * (m * B) = m * (E * B) := by ring
      rw [hm1, hm2, intervalSum_mul_block hle m trapStep]
    rw [hblock]
    unfold trapSum
    rw [← intervalSum_sub_eq]
    refine ⟨?_, ?_⟩
    · apply intervalSum_nonneg
      intro k hk _
      exact (trapStep_sub_block_bounds hm (lt_of_lt_of_le hEbB_pos hk)).1
    · have hsum_le :
          intervalSum (fun k => trapStep k - trapSum (m * k) (m * (k + 1)))
              (E_bind * B) (E * B) ≤
            intervalSum
              (fun k => (1 / 8 : ℚ) * (1 / (k : ℚ) ^ 2 - 1 / ((k + 1 : ℕ) : ℚ) ^ 2))
              (E_bind * B) (E * B) := by
        apply intervalSum_le_intervalSum
        intro k hk _
        exact (trapStep_sub_block_bounds hm (lt_of_lt_of_le hEbB_pos hk)).2
      rw [intervalSum_mul_const,
          intervalSum_sub_telescope hle (fun k => 1 / (k : ℚ) ^ 2)] at hsum_le
      have htail_nn : (0 : ℚ) ≤ 1 / ((E * B : ℕ) : ℚ) ^ 2 := by positivity
      have hB_pos : (0 : ℚ) < (B : ℚ) := Nat.cast_pos.mpr hB
      have hEbB_ge : (B : ℚ) ^ 2 ≤ ((E_bind * B : ℕ) : ℚ) ^ 2 := by
        have hcast : ((E_bind * B : ℕ) : ℚ) = (E_bind : ℚ) * (B : ℚ) := by push_cast; rfl
        rw [hcast]
        have hge : (B : ℚ) ≤ (E_bind : ℚ) * (B : ℚ) := by nlinarith [hEb_ge1, hB_pos]
        nlinarith [hge, hB_pos]
      have hinv_le : 1 / ((E_bind * B : ℕ) : ℚ) ^ 2 ≤ 1 / (B : ℚ) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
        exact hEbB_ge
      have h8 : (1 / 8 : ℚ) * (1 / (B : ℚ) ^ 2) = 1 / (8 * (B : ℚ) ^ 2) := by ring
      unfold trapSum at hsum_le
      linarith [hsum_le, htail_nn, hinv_le, h8]

end Physics

end ConstructiveContinuum
