/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Elliptic.RatInterval
public import ConstructiveContinuum.Valuation.TwinConstants
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Radical-Free Rational Interval AGM and Dual-Track `π` Brackets (`RationalAGM`)

File path: `ConstructiveContinuum/Elliptic/RationalAGM.lean`

Purely rational (`ℚ`-valued, `Real`-free, `i`-free, `noncomputable`-free) transcendental
arithmetic kernels built on `RatInterval`:
1. **Radical-Free Heron Square-Root & Gauss AGM (`sqrtBox`, `agmBox`)**: Pure `ℚ` dyadic
   scaling seed + quadratic Heron enclosures `L² ≤ I.lo ≤ I.hi ≤ U²` driving an interval
   Arithmetic-Geometric Mean.
2. **Dual-Track Rational `π` Brackets (`piBox`, `piBoxFast`)**:
   - *Track 1 (`piBox B`)*: Pairs `Valuation.dPi B` (`TwinConstants`) with `dPiUpper B`,
     proving width `≤ 4 / B²`.
   - *Track 2 (`piBoxFast m`)*: Pairs the `(3, 4, 5)` Cayley rotor identity
     `R₁(1/2) × R₁(1/3) = R₁(1) = (0, 1)` with pair-grouped Gregory series (`O(16⁻ᵐ)`).
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Elliptic

/-! ### 1. Radical-Free Heron Square-Root Enclosures & Gauss Interval AGM -/

/-- Pure `ℚ` dyadic scaling seed for `√q`: adjusts `s` by powers of `2` until `s² ≈ q`
in `O(|log₂ q|)` steps without touching `Rat.num`/`Rat.den`. -/
def scaleSqrtSeed : ℕ → ℚ → ℚ → ℚ
  | 0, _, s => s
  | fuel + 1, q, s =>
    if 4 * (s * s) ≤ q then scaleSqrtSeed fuel q (2 * s)
    else if 4 * q ≤ s * s then scaleSqrtSeed fuel q (s / 2)
    else s

theorem scaleSqrtSeed_pos : ∀ (fuel : ℕ) (q : ℚ) {s : ℚ},
    0 < s → 0 < scaleSqrtSeed fuel q s
  | 0, _, _, hs => hs
  | fuel + 1, q, s, hs => by
    unfold scaleSqrtSeed
    split
    · exact scaleSqrtSeed_pos fuel q (by linarith)
    · split
      · exact scaleSqrtSeed_pos fuel q (by linarith)
      · exact hs

theorem scaleSqrtSeed_mul2 {fuel : ℕ} {q s : ℚ} (hf : 0 < fuel) (h : 4 * (s * s) ≤ q) :
    scaleSqrtSeed fuel q s = scaleSqrtSeed (fuel - 1) q (2 * s) := by
  cases fuel with
  | zero => exact absurd hf (lt_irrefl 0)
  | succ n =>
    conv_lhs => unfold scaleSqrtSeed
    simp [h]

theorem scaleSqrtSeed_div2 {fuel : ℕ} {q s : ℚ}
    (hf : 0 < fuel) (h1 : ¬ 4 * (s * s) ≤ q) (h2 : 4 * q ≤ s * s) :
    scaleSqrtSeed fuel q s = scaleSqrtSeed (fuel - 1) q (s / 2) := by
  cases fuel with
  | zero => exact absurd hf (lt_irrefl 0)
  | succ n =>
    conv_lhs => unfold scaleSqrtSeed
    simp [h1, h2]

theorem scaleSqrtSeed_stop {fuel : ℕ} {q s : ℚ}
    (hf : 0 < fuel) (h1 : ¬ 4 * (s * s) ≤ q) (h2 : ¬ 4 * q ≤ s * s) :
    scaleSqrtSeed fuel q s = s := by
  cases fuel with
  | zero => exact absurd hf (lt_irrefl 0)
  | succ n =>
    conv_lhs => unfold scaleSqrtSeed
    simp [h1, h2]
/-- Single rational Heron step `u ↦ (u + q / u) / 2`. -/
def heronStep (q u : ℚ) : ℚ :=
  (u + q / u) / 2

theorem heronStep_pos {q u : ℚ} (hq : 0 < q) (hu : 0 < u) : 0 < heronStep q u := by
  unfold heronStep
  positivity

/-- **Unconditional Heron Upper Dominance**: For every `u > 0` and any `q : ℚ`,
`q ≤ (heronStep q u)²` holds identically via `((u + q/u)/2)² - q = ((u - q/u)/2)² ≥ 0`. -/
theorem le_sq_heronStep (q : ℚ) {u : ℚ} (hu : 0 < u) :
    q ≤ (heronStep q u) ^ 2 := by
  have hne : u ≠ 0 := ne_of_gt hu
  have hid : (heronStep q u) ^ 2 - q = ((u - q / u) / 2) ^ 2 := by
    unfold heronStep
    field_simp [hne]
    ring
  have hnn : 0 ≤ ((u - q / u) / 2) ^ 2 := sq_nonneg _
  linarith

/-- Monotonic descent of Heron upper bounds: if `0 < u` and `q ≤ u²`, then `heronStep q u ≤ u`. -/
theorem heronStep_le_self {q u : ℚ} (hu : 0 < u) (hle : q ≤ u ^ 2) :
    heronStep q u ≤ u := by
  have hdiv : q / u ≤ u := (div_le_iff₀ hu).mpr (by linarith [hle, sq u])
  unfold heronStep
  linarith

/-- Structural `m`-fold Heron iteration. -/
def heronIter (q : ℚ) : ℕ → ℚ → ℚ
  | 0, u => u
  | m + 1, u => heronIter q m (heronStep q u)

theorem heronIter_pos_and_le_sq {q : ℚ} (hq : 0 < q) :
    ∀ (m : ℕ) {u : ℚ}, 0 < u → q ≤ u ^ 2 →
      0 < heronIter q m u ∧ q ≤ (heronIter q m u) ^ 2
  | 0, _, hu, hsq => ⟨hu, hsq⟩
  | m + 1, _, hu, _ =>
    heronIter_pos_and_le_sq hq m (heronStep_pos hq hu) (le_sq_heronStep q hu)

/-- Certified rational upper bound `u_m(q) ≥ √q` (`m` quadratic Heron refinements after seed). -/
def heronUpper (m : ℕ) (q : ℚ) : ℚ :=
  heronIter q m (heronStep q (scaleSqrtSeed 32 q 1))

/-- Certified rational lower bound `q / u_m(q) ≤ √q`. -/
def heronLower (m : ℕ) (q : ℚ) : ℚ :=
  q / heronUpper m q

theorem heronUpper_spec {q : ℚ} (hq : 0 < q) (m : ℕ) :
    0 < heronUpper m q ∧ q ≤ (heronUpper m q) ^ 2 := by
  unfold heronUpper
  have hs : 0 < scaleSqrtSeed 32 q 1 := scaleSqrtSeed_pos 32 q zero_lt_one
  exact heronIter_pos_and_le_sq hq m (heronStep_pos hq hs) (le_sq_heronStep q hs)

theorem heronLower_spec {q : ℚ} (hq : 0 < q) (m : ℕ) :
    0 < heronLower m q ∧ (heronLower m q) ^ 2 ≤ q := by
  obtain ⟨hu_pos, hu_sq⟩ := heronUpper_spec hq m
  unfold heronLower
  refine ⟨div_pos hq hu_pos, ?_⟩
  rw [div_pow, div_le_iff₀ (pow_pos hu_pos 2)]
  have hd : q * (heronUpper m q) ^ 2 - q ^ 2 = q * ((heronUpper m q) ^ 2 - q) := by ring
  have hn : 0 ≤ q * ((heronUpper m q) ^ 2 - q) :=
    mul_nonneg (le_of_lt hq) (by linarith)
  linarith

namespace RatInterval

/-- **Radical-Free Interval Square Root `I.sqrtBox m`**:
Encloses `[√I.lo, √I.hi]` purely in `ℚ` via `[heronLower m I.lo, heronUpper m I.hi]`. -/
def sqrtBox (m : ℕ) (I : RatInterval) : RatInterval :=
  ⟨heronLower m I.lo, heronUpper m I.hi⟩

/-- **Exact Rational Square-Root Certificate**: For every `PosValid` interval `I` and depth `m`,
`I.sqrtBox m` is `PosValid` and satisfies `(sqrtBox m).lo² ≤ I.lo` and `I.hi ≤ (sqrtBox m).hi²`. -/
theorem sqrtBox_spec {I : RatInterval} (hI : I.PosValid) (m : ℕ) :
    (I.sqrtBox m).PosValid ∧
    (I.sqrtBox m).lo ^ 2 ≤ I.lo ∧
    I.hi ≤ (I.sqrtBox m).hi ^ 2 := by
  have hlo := heronLower_spec hI.1 m
  have hhi := heronUpper_spec hI.hi_pos m
  dsimp only [sqrtBox, PosValid]
  have hsq_le : (heronLower m I.lo) ^ 2 ≤ (heronUpper m I.hi) ^ 2 :=
    le_trans hlo.2 (le_trans hI.2 hhi.2)
  have hle : heronLower m I.lo ≤ heronUpper m I.hi := by
    by_contra hlt
    push Not at hlt
    have hdiff : (heronUpper m I.hi) ^ 2 - (heronLower m I.lo) ^ 2 =
        (heronUpper m I.hi - heronLower m I.lo) *
          (heronUpper m I.hi + heronLower m I.lo) := by ring
    have hneg : (heronUpper m I.hi - heronLower m I.lo) *
        (heronUpper m I.hi + heronLower m I.lo) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (by linarith [hlo.1, hhi.1])
    linarith
  exact ⟨⟨hlo.1, hle⟩, hlo.2, hhi.2⟩

theorem PosValid.sqrtBox {I : RatInterval} (hI : I.PosValid) (m : ℕ) :
    (I.sqrtBox m).PosValid :=
  (sqrtBox_spec hI m).1

end RatInterval

/-- Single interval Arithmetic-Geometric Mean step `(A, B) ↦ ((A + B)/2, √(A * B))`
with precision-coupled dyadic coarsening (`16 * m + 32` bits). -/
def agmStep (m : ℕ) (A B : RatInterval) : RatInterval × RatInterval :=
  let bits := 16 * m + 32
  (((A.add B).scalePos (1 / 2)).coarsenPos bits, ((A.mulPos B).sqrtBox m).coarsenPos bits)

/-- Structural `k`-step Gauss interval AGM iteration. -/
def agmIter (m : ℕ) : ℕ → RatInterval → RatInterval → RatInterval × RatInterval
  | 0, A, B => (A, B)
  | k + 1, A, B =>
    let step := agmStep m A B
    agmIter m k step.1 step.2

/-- **Certified Rational Gauss AGM Enclosure `agmBox m k A B`**:
Runs `k` interval AGM iterations (each with `m`-step Heron square roots) and returns the
convex hull `[min A_k.lo G_k.lo, max A_k.hi G_k.hi]`. -/
def agmBox (m k : ℕ) (A B : RatInterval) : RatInterval :=
  let res := agmIter m k A B
  res.1.hull res.2

theorem agmStep_posValid (m : ℕ) {A B : RatInterval}
    (hA : A.PosValid) (hB : B.PosValid) :
    (agmStep m A B).1.PosValid ∧ (agmStep m A B).2.PosValid := by
  unfold agmStep
  dsimp only
  refine ⟨?_, ((hA.mulPos hB).sqrtBox m).coarsenPos _⟩
  apply RatInterval.PosValid.coarsenPos
  unfold RatInterval.scalePos RatInterval.add RatInterval.PosValid at *
  exact ⟨by linarith, by linarith⟩

theorem agmIter_posValid (m : ℕ) : ∀ (k : ℕ) {A B : RatInterval},
    A.PosValid → B.PosValid →
      (agmIter m k A B).1.PosValid ∧ (agmIter m k A B).2.PosValid
  | 0, _, _, hA, hB => ⟨hA, hB⟩
  | k + 1, _, _, hA, hB => by
    obtain ⟨h1, h2⟩ := agmStep_posValid m hA hB
    exact agmIter_posValid m k h1 h2

theorem agmBox_posValid (m k : ℕ) {A B : RatInterval}
    (hA : A.PosValid) (hB : B.PosValid) :
    (agmBox m k A B).PosValid := by
  obtain ⟨h1, h2⟩ := agmIter_posValid m k hA hB
  exact h1.hull h2

/-! ### 2. Dual-Track Rational `π` Brackets (`piBox` & `piBoxFast`) -/

/-- Step chord-tangent parameter `u_k = B / (B² + k(k + 1)) ∈ (0, 1/B] ∩ ℚ`. -/
def piStepParam (B k : ℕ) : ℚ :=
  (B : ℚ) / ((B : ℚ) ^ 2 + (k : ℚ) * ((k : ℚ) + 1))

theorem piStepParam_pos {B : ℕ} (hB : 0 < B) (k : ℕ) : 0 < piStepParam B k := by
  have hb : (0 : ℚ) < (B : ℚ) := Nat.cast_pos.mpr hB
  unfold piStepParam
  positivity

theorem piStepParam_le_inv {B : ℕ} (hB : 0 < B) (k : ℕ) :
    piStepParam B k ≤ 1 / (B : ℚ) := by
  have hb : (0 : ℚ) < (B : ℚ) := Nat.cast_pos.mpr hB
  have hden : 0 < (B : ℚ) ^ 2 + (k : ℚ) * ((k : ℚ) + 1) := by positivity
  unfold piStepParam
  rw [div_le_div_iff₀ hden hb]
  have hkn : (0 : ℚ) ≤ (k : ℚ) * ((k : ℚ) + 1) := by positivity
  linarith [sq (B : ℚ)]

/-- **Exact Rational Tangent Factorization of `TwinConstants.piSummand`**:
`piSummand B k = u_k / (1 + u_k²)` where `u_k = B / (B² + k(k + 1))`, reflecting
`(B² + k²)(B² + (k + 1)²) = (B² + k(k + 1))² + B²`. -/
theorem piSummand_eq_rational_atan {B : ℕ} (hB : 0 < B) (k : ℕ) :
    Valuation.piSummand B k = piStepParam B k / (1 + (piStepParam B k) ^ 2) := by
  unfold Valuation.piSummand piStepParam
  set b : ℚ := (B : ℚ)
  set a : ℚ := (k : ℚ)
  have hb_pos : 0 < b := Nat.cast_pos.mpr hB
  have ha_nn : 0 ≤ a := Nat.cast_nonneg k
  have hS : 0 < b ^ 2 + a * (a + 1) := by positivity
  have hd1 : 0 < b ^ 2 + a ^ 2 := by positivity
  have hd2 : 0 < b ^ 2 + (a + 1) ^ 2 := by positivity
  have hS_ne : b ^ 2 + a * (a + 1) ≠ 0 := ne_of_gt hS
  have hd1_ne : b ^ 2 + a ^ 2 ≠ 0 := ne_of_gt hd1
  have hd2_ne : b ^ 2 + (a + 1) ^ 2 ≠ 0 := ne_of_gt hd2
  field_simp [hS_ne, hd1_ne, hd2_ne]
  ring

theorem piSummand_le_piStepParam {B : ℕ} (hB : 0 < B) (k : ℕ) :
    Valuation.piSummand B k ≤ piStepParam B k := by
  rw [piSummand_eq_rational_atan hB k]
  set u := piStepParam B k
  have hu : 0 < u := piStepParam_pos hB k
  have hden : 0 < 1 + u ^ 2 := by positivity
  rw [div_le_iff₀ hden]
  have hu3 : 0 ≤ u ^ 3 := by positivity
  linarith

theorem piStepParam_sub_piSummand_le {B : ℕ} (hB : 0 < B) (k : ℕ) :
    piStepParam B k - Valuation.piSummand B k ≤ 1 / ((B : ℚ) ^ 3) := by
  rw [piSummand_eq_rational_atan hB k]
  set u := piStepParam B k
  have hu_pos : 0 < u := piStepParam_pos hB k
  have hu_le : u ≤ 1 / (B : ℚ) := piStepParam_le_inv hB k
  have hden : 0 < 1 + u ^ 2 := by positivity
  have hden_ne : 1 + u ^ 2 ≠ 0 := ne_of_gt hden
  have hdiff : u - u / (1 + u ^ 2) = u ^ 3 / (1 + u ^ 2) := by
    field_simp [hden_ne]
    ring
  have hle_u3 : u ^ 3 / (1 + u ^ 2) ≤ u ^ 3 := by
    rw [div_le_iff₀ hden]
    have hnn : 0 ≤ u ^ 5 := by positivity
    linarith
  have hu3_le : u ^ 3 ≤ (1 / (B : ℚ)) ^ 3 :=
    pow_le_pow_left₀ (le_of_lt hu_pos) hu_le 3
  have hpow : (1 / (B : ℚ)) ^ 3 = 1 / ((B : ℚ) ^ 3) := one_div_pow (B : ℚ) 3
  linarith

/-- **Track 1 Rational Upper Bound `dPiUpper B`**:
Pairs directly with `Valuation.dPi B` (`4 * ∑ u_k ≥ π > dPi B`). -/
def dPiUpper (B : ℕ) : ℚ :=
  4 * (Finset.range B).sum (fun k => piStepParam B k)

/-- **Track 1 Canonical `π` Bracket `piBox B = [dPi B, dPiUpper B]`** (`B ≥ 1`). -/
def piBox (B : ℕ) : RatInterval :=
  let B' := max B 1
  ⟨Valuation.dPi B', dPiUpper B'⟩

theorem dPi_le_dPiUpper {B : ℕ} (hB : 0 < B) :
    Valuation.dPi B ≤ dPiUpper B := by
  unfold Valuation.dPi dPiUpper
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Finset.sum_le_sum fun k _ => piSummand_le_piStepParam hB k

theorem piBox_posValid (B : ℕ) : (piBox B).PosValid := by
  unfold piBox
  set B' := max B 1
  have hB' : 0 < B' := lt_of_lt_of_le Nat.one_pos (le_max_right B 1)
  exact ⟨Valuation.dPi_pos hB', dPi_le_dPiUpper hB'⟩

/-- Width of `piBox B` shrinks as `O(B⁻²)` (`≤ 4 / B²` for all `B ≥ 1`). -/
theorem piBox_width_le {B : ℕ} (hB : 0 < B) :
    (piBox B).width ≤ 4 / ((B : ℚ) ^ 2) := by
  have hmax : max B 1 = B := max_eq_left hB
  unfold piBox RatInterval.width
  dsimp only
  rw [hmax]
  unfold dPiUpper Valuation.dPi
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hsum :
      (Finset.range B).sum (fun k => piStepParam B k - Valuation.piSummand B k) ≤
        (Finset.range B).sum (fun _ => 1 / ((B : ℚ) ^ 3)) :=
    Finset.sum_le_sum fun k _ => piStepParam_sub_piSummand_le hB k
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hb_ne : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hB)
  have hcancel : 4 * ((B : ℚ) * (1 / ((B : ℚ) ^ 3))) = 4 / ((B : ℚ) ^ 2) := by
    field_simp [hb_ne]
  linarith

/-! #### Track 2: Fast `(3, 4, 5)` Cayley Rotor Identity & `O(16⁻ᵐ)` Gregory Bracket -/

/-- Planar `i`-free multiplication `(x₁, y₁) × (x₂, y₂) = (x₁ x₂ - y₁ y₂, x₁ y₂ + y₁ x₂)`. -/
def rotorMul (P Q : Valuation.RatPoint) : Valuation.RatPoint :=
  (P.1 * Q.1 - P.2 * Q.2, P.1 * Q.2 + P.2 * Q.1)

/-- **Exact `(3, 4, 5)` Cayley Rotor Identity**:
`R₁(1/2) × R₁(1/3) = (3/5, 4/5) × (4/5, 3/5) = (0, 1) = R₁(1)` (quarter-turn `π / 2`),
algebraically encoding Euler's formula `π / 4 = arctan(1/2) + arctan(1/3)` without `i` or `ℝ`. -/
theorem cayleyRotor_half_mul_third :
    rotorMul (Valuation.cayleyRotor (1 / 2)) (Valuation.cayleyRotor (1 / 3)) =
      Valuation.cayleyRotor 1 := by
  unfold rotorMul Valuation.cayleyRotor
  norm_num

/-- Pair-grouped positive Gregory summand `z^{4j+1}/(4j+1) - z^{4j+3}/(4j+3) > 0`
for `z ∈ (0, 1)`. -/
def atanPairTerm (z : ℚ) (j : ℕ) : ℚ :=
  z ^ (4 * j + 1) / ((4 * j + 1 : ℕ) : ℚ) -
    z ^ (4 * j + 3) / ((4 * j + 3 : ℕ) : ℚ)

theorem atanPairTerm_pos {z : ℚ} (hz0 : 0 < z) (hz1 : z < 1) (j : ℕ) :
    0 < atanPairTerm z j := by
  unfold atanPairTerm
  have hd1 : (0 : ℚ) < ((4 * j + 1 : ℕ) : ℚ) := by positivity
  have hd2 : (0 : ℚ) < ((4 * j + 3 : ℕ) : ℚ) := by positivity
  rw [sub_pos, div_lt_div_iff₀ hd2 hd1]
  have hpow : z ^ (4 * j + 3) = z ^ (4 * j + 1) * z ^ 2 := by
    have heq : 4 * j + 3 = (4 * j + 1) + 2 := by omega
    rw [heq, pow_add]
  have hz_pow : 0 < z ^ (4 * j + 1) := pow_pos hz0 _
  have hz2_lt : z ^ 2 < 1 := by
    have hd : 1 - z ^ 2 = (1 - z) * (1 + z) := by ring
    have hp : 0 < (1 - z) * (1 + z) := mul_pos (by linarith) (by linarith)
    linarith
  have hlt1 : z ^ (4 * j + 3) < z ^ (4 * j + 1) := by
    rw [hpow]
    nlinarith
  have hlt2 : ((4 * j + 1 : ℕ) : ℚ) < ((4 * j + 3 : ℕ) : ℚ) := by
    exact_mod_cast (by omega : 4 * j + 1 < 4 * j + 3)
  nlinarith

/-- Structural `m`-pair rational arctangent lower sum (`2m` alternating Gregory terms). -/
def atanEvenSum (z : ℚ) : ℕ → ℚ
  | 0 => 0
  | m + 1 => atanEvenSum z m + atanPairTerm z m

/-- Certified rational arctangent bracket `[S_{2m}(z), S_{2m}(z) + z^{4m+1}/(4m+1)]` (`m ≥ 1`). -/
def atanBox (m : ℕ) (z : ℚ) : RatInterval :=
  let m' := max m 1
  let lo := atanEvenSum z m'
  ⟨lo, lo + z ^ (4 * m' + 1) / ((4 * m' + 1 : ℕ) : ℚ)⟩

theorem atanEvenSum_pos {z : ℚ} (hz0 : 0 < z) (hz1 : z < 1) :
    ∀ {m : ℕ}, 0 < m → 0 < atanEvenSum z m
  | 0, hm => absurd hm (lt_irrefl 0)
  | 1, _ => by
    simp only [atanEvenSum, zero_add]
    exact atanPairTerm_pos hz0 hz1 0
  | m + 2, _ => by
    unfold atanEvenSum
    linarith [atanEvenSum_pos hz0 hz1 (Nat.succ_pos m), atanPairTerm_pos hz0 hz1 (m + 1)]

theorem atanBox_posValid (m : ℕ) {z : ℚ} (hz0 : 0 < z) (hz1 : z < 1) :
    (atanBox m z).PosValid := by
  unfold atanBox
  set m' := max m 1
  have hm' : 0 < m' := lt_of_lt_of_le Nat.one_pos (le_max_right m 1)
  have hlo : 0 < atanEvenSum z m' := atanEvenSum_pos hz0 hz1 hm'
  have hrem : 0 ≤ z ^ (4 * m' + 1) / ((4 * m' + 1 : ℕ) : ℚ) := by positivity
  exact ⟨hlo, by linarith⟩

/-- **Track 2 Fast `π` Bracket `piBoxFast m`**:
`4 * (atanBox m (1/2) + atanBox m (1/3))`, achieving `< 10⁻¹²` width already at `m = 10`. -/
def piBoxFast (m : ℕ) : RatInterval :=
  ((atanBox m (1 / 2)).add (atanBox m (1 / 3))).scalePos 4

theorem piBoxFast_posValid (m : ℕ) : (piBoxFast m).PosValid := by
  unfold piBoxFast
  have h1 : (atanBox m (1 / 2)).PosValid := atanBox_posValid m (by norm_num) (by norm_num)
  have h2 : (atanBox m (1 / 3)).PosValid := atanBox_posValid m (by norm_num) (by norm_num)
  have hadd : ((atanBox m (1 / 2)).add (atanBox m (1 / 3))).PosValid := by
    unfold RatInterval.add RatInterval.PosValid at *
    exact ⟨by linarith, by linarith⟩
  exact hadd.scalePos (by norm_num)

end Elliptic

end ConstructiveContinuum
