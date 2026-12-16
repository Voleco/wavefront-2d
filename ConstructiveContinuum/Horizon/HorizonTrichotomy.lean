/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Horizon.ExteriorFlux
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constructive Verification of the Horizon Trichotomy (`HorizonTrichotomy`)

File path: `ConstructiveContinuum/Horizon/HorizonTrichotomy.lean`

This file constructively establishes Regimes (i) and (ii) of the Horizon Trichotomy
purely in `ℤ`/`ℚ` (100% computable via `#eval`, zero `Real`, zero `Classical.choice`):
1. **Regime (i) — Rationals as Degree-`1` Horizon Fixed Points**:
   For any rational `p / q` (`q ≠ 0`), its degree-`1` horizon vectors satisfy
   `Ω_1(B_0, B_1) = 0` identically across all horizon pairs.
2. **Regime (ii) — Quadratic Irrationals (`√(m² + 1)`, including `√2`) as Degree-`2` Operator
   Fixed Points**:
   Using the Pell--Cayley wavefront `(p_B, q_B)` for `D = m² + 1` (`m ≥ 1`):
   * **Exact Pell Norm**: `p_B² - D * q_B² = (-1)^B`;
   * **Degree-`1` Persistent Flux (`Ω_1 = ±1 ≠ 0`, Constructive Irrationality)**:
     `HasPersistentFlux 1 (pellVec1 m)` holds unconditionally;
   * **Degree-`2` Exact Exterior Rank Collapse (`Ω_2 ≡ 0`)**:
     For the shared-denominator degree-`2` wavefront `w_B = (q_B, p_B, D * q_B)`,
     `Ω_2(B_0, B_1, B_2) = 0` holds identically across **all** horizon triples!
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Horizon

/-! ### 1. Regime (i): Rationals as Degree-`1` State-Horizon Fixed Points -/

/-- Scaled degree-`1` horizon state `w_B = (scale B * q, scale B * p)` for rational `p / q`. -/
def scaledRationalHorizonVec (p q : ℤ) (scale : ℕ → ℤ) (B : ℕ) : HorizonVec 1 :=
  vec2 (scale B * q) (scale B * p)

/-- Minimal linear annihilator `c = (-p, q)` for rational `p / q` (`q ≠ 0`). -/
def rationalAnnihilator (p q : ℤ) : HorizonVec 1 :=
  vec2 (-p) q

theorem rationalAnnihilator_nonZero {p q : ℤ} (hq : q ≠ 0) :
    IsNonZeroVec (rationalAnnihilator p q) :=
  ⟨1, hq⟩

theorem dotInt_rationalAnnihilator (p q : ℤ) (scale : ℕ → ℤ) (B : ℕ) :
    dotInt (rationalAnnihilator p q) (scaledRationalHorizonVec p q scale B) = 0 := by
  rw [dotInt_two]
  simp only [rationalAnnihilator, scaledRationalHorizonVec, vec2_zero, vec2_one]
  ring

/-- **Regime (i) Theorem (Exact Degree-`1` Rank Collapse for Rationals)**:
For any rational `p / q` (`q ≠ 0`) and any scaling profile `scale : ℕ → ℤ`, the degree-`1`
exterior flux vanishes identically across all horizon pairs `(B_0, B_1)`. -/
theorem rational_exteriorFlux_one_collapse {p q : ℤ} (hq : q ≠ 0)
    (scale : ℕ → ℤ) (B_seq : Fin 2 → ℕ) :
    exteriorFlux 1 (sampleHorizons (scaledRationalHorizonVec p q scale) B_seq) = 0 := by
  apply exteriorFlux_eq_zero_of_ortho _ (rationalAnnihilator p q) (rationalAnnihilator_nonZero hq)
  intro i
  exact dotInt_rationalAnnihilator p q scale (B_seq i)

/-! ### 2. Regime (ii): Quadratic Algebraics (`√(m² + 1)`, e.g. `√2` at `m = 1`) -/

/-- Pell--Cayley continuant pair `(p_B, q_B) ∈ ℤ × ℤ` approximating `√(m² + 1)`,
generated constructively by `(p_0, q_0) = (1, 0)` and multiplication by `(m + √(m² + 1))`. -/
def pellPair (m : ℕ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | B + 1 =>
    let pq := pellPair m B
    let mz : ℤ := m
    let D : ℤ := mz ^ 2 + 1
    (mz * pq.1 + D * pq.2, pq.1 + mz * pq.2)

/-- Numerator `p_B` of the Pell--Cayley wavefront for `√(m² + 1)`. -/
def pellP (m B : ℕ) : ℤ := (pellPair m B).1

/-- Shared denominator `q_B` of the Pell--Cayley wavefront for `√(m² + 1)`. -/
def pellQ (m B : ℕ) : ℤ := (pellPair m B).2

theorem pellP_succ (m B : ℕ) :
    pellP m (B + 1) = (m : ℤ) * pellP m B + ((m : ℤ) ^ 2 + 1) * pellQ m B := rfl

theorem pellQ_succ (m B : ℕ) :
    pellQ m (B + 1) = pellP m B + (m : ℤ) * pellQ m B := rfl

/-- Strict positivity of `p_B` and `q_B` (`B ≥ 1`) for `m ≥ 1`. -/
theorem pell_pos {m : ℕ} (hm : 1 ≤ m) :
    ∀ B : ℕ, 1 ≤ pellP m B ∧ (1 ≤ B → 1 ≤ pellQ m B)
  | 0 => ⟨le_refl 1, fun h => absurd h (by omega)⟩
  | B + 1 => by
    obtain ⟨hp, hq⟩ := pell_pos hm B
    have hm1 : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    have hq_nn : (0 : ℤ) ≤ pellQ m B := by
      rcases Nat.eq_zero_or_pos B with rfl | hpos
      · rfl
      · have h1 := hq hpos; omega
    have hD_pos : (0 : ℤ) ≤ (m : ℤ) ^ 2 + 1 := by positivity
    rw [pellP_succ, pellQ_succ]
    refine ⟨?_, fun _ => ?_⟩
    · nlinarith [hm1, hp, hq_nn, hD_pos]
    · nlinarith [hm1, hp, hq_nn]

/-- **Exact Pell Hyperbolic Norm Identity**:
`p_B² - (m² + 1) * q_B² = (-1)^B` for every `B : ℕ` (at `m = 1`, `p_B² - 2 q_B² = (-1)^B`). -/
theorem pell_norm_identity (m B : ℕ) :
    (pellP m B) ^ 2 - ((m : ℤ) ^ 2 + 1) * (pellQ m B) ^ 2 = (-1 : ℤ) ^ B := by
  induction B with
  | zero =>
    change (1 : ℤ) ^ 2 - ((m : ℤ) ^ 2 + 1) * (0 : ℤ) ^ 2 = 1
    ring
  | succ k ih =>
    rw [pellP_succ, pellQ_succ, pow_succ (-1 : ℤ) k, ← ih]
    ring

private theorem neg_one_int_pow_or (B : ℕ) :
    ((-1 : ℤ) ^ B = 1) ∨ ((-1 : ℤ) ^ B = -1) := by
  induction B with
  | zero => left; rfl
  | succ k ih =>
    rw [pow_succ (-1 : ℤ) k]
    rcases ih with h | h <;> rw [h]
    · right; rfl
    · left; rfl

private theorem neg_one_rat_pow_or (B : ℕ) :
    ((-1 : ℚ) ^ B = 1) ∨ ((-1 : ℚ) ^ B = -1) := by
  induction B with
  | zero => left; rfl
  | succ k ih =>
    rw [pow_succ (-1 : ℚ) k]
    rcases ih with h | h <;> rw [h]
    · right; norm_num
    · left; norm_num

/-- Rational Diophantine quadratic convergence of `p_B / q_B` to `D = m² + 1`:
`|(p_B / q_B)² - (m² + 1)| = 1 / q_B²` for all `B ≥ 1` (`m ≥ 1`). -/
theorem pell_rat_sq_error {m B : ℕ} (hm : 1 ≤ m) (hB : 1 ≤ B) :
    |((pellP m B : ℚ) / (pellQ m B : ℚ)) ^ 2 - ((m : ℚ) ^ 2 + 1)| =
      1 / ((pellQ m B : ℚ) ^ 2) := by
  have hq_ge1 : (1 : ℤ) ≤ pellQ m B := (pell_pos hm B).2 hB
  have hq_pos : (0 : ℚ) < (pellQ m B : ℚ) := by
    have h1 : (1 : ℚ) ≤ (pellQ m B : ℚ) := by exact_mod_cast hq_ge1
    linarith
  have hq0 : (pellQ m B : ℚ) ≠ 0 := ne_of_gt hq_pos
  have hnorm_q : (pellP m B : ℚ) ^ 2 - ((m : ℚ) ^ 2 + 1) * (pellQ m B : ℚ) ^ 2 =
      (-1 : ℚ) ^ B := by
    exact_mod_cast pell_norm_identity m B
  have hdiff : ((pellP m B : ℚ) / (pellQ m B : ℚ)) ^ 2 - ((m : ℚ) ^ 2 + 1) =
      ((-1 : ℚ) ^ B) / ((pellQ m B : ℚ) ^ 2) := by
    field_simp [hq0]
    linarith [hnorm_q]
  have hinv_nn : (0 : ℚ) ≤ 1 / ((pellQ m B : ℚ) ^ 2) := by positivity
  rw [hdiff]
  rcases neg_one_rat_pow_or B with h1 | hneg1
  · rw [h1, abs_of_nonneg hinv_nn]
  · have hneg_div : (-1 : ℚ) / ((pellQ m B : ℚ) ^ 2) = -(1 / ((pellQ m B : ℚ) ^ 2)) := by ring
    rw [hneg1, hneg_div, abs_neg, abs_of_nonneg hinv_nn]

/-- Degree-`1` Pell horizon vector `w_B^(1) = (q_B, p_B) ∈ ℤ²`. -/
def pellVec1 (m B : ℕ) : HorizonVec 1 :=
  vec2 (pellQ m B) (pellP m B)

/-- **Exact Adjacent Degree-`1` Flux Identity (`Ω_1 = ±1 ≠ 0`)**:
`Ω_1(w_B^(1), w_{B+1}^(1)) = q_B p_{B+1} - p_B q_{B+1} = -(-1)^B`. -/
theorem pellVec1_flux_succ (m B : ℕ) :
    exteriorFlux 1 (sampleHorizons (pellVec1 m) (vec2 B (B + 1))) = -((-1 : ℤ) ^ B) := by
  rw [exteriorFlux_one]
  simp only [sampleHorizons, pellVec1, vec2_zero, vec2_one]
  rw [pellP_succ, pellQ_succ, ← pell_norm_identity m B]
  ring

theorem neg_neg_one_pow_ne_zero (B : ℕ) : -((-1 : ℤ) ^ B) ≠ 0 := by
  rcases neg_one_int_pow_or B with h | h <;> rw [h] <;> omega

/-- **Regime (ii)(a) — Persistent Degree-`1` Flux (`HasPersistentFlux 1`)**:
Constructive irrationality: for every `m : ℕ` (including `m = 1` for `√2`), the degree-`1`
Pell wavefront sustains non-collapsing flux `|Ω_1(B, B + 1)| = 1` at **every** horizon `B`! -/
theorem pellVec1_hasPersistentFlux (m : ℕ) :
    HasPersistentFlux 1 (pellVec1 m) := by
  intro B_min
  refine ⟨vec2 B_min (B_min + 1), ⟨le_refl B_min, ?_⟩, ?_⟩
  · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    change i < j at hij
    have hi0 : i = 0 := by omega
    have hj1 : j = 1 := by omega
    subst hi0; subst hj1
    change B_min < B_min + 1
    omega
  · rw [pellVec1_flux_succ]
    exact neg_neg_one_pow_ne_zero B_min

/-- Shared-denominator degree-`2` horizon state `w_B^(2) = (q_B, p_B, (m² + 1) * q_B) ∈ ℤ³`
synchronously approximating `(1, √D, D)` with common denominator `w_{B, 0} = q_B`. -/
def pellVec2 (m B : ℕ) : HorizonVec 2 :=
  vec3 (pellQ m B) (pellP m B) (((m : ℤ) ^ 2 + 1) * pellQ m B)

/-- Minimal quadratic polynomial vector `c = (-D, 0, 1)` corresponding to `-D + α² = 0`. -/
def pellQuadPoly (m : ℕ) : HorizonVec 2 :=
  vec3 (-((m : ℤ) ^ 2 + 1)) 0 1

theorem pellQuadPoly_nonZero (m : ℕ) : IsNonZeroVec (pellQuadPoly m) :=
  ⟨2, by change (1 : ℤ) ≠ 0; decide⟩

theorem dotInt_pellQuadPoly (m B : ℕ) :
    dotInt (pellQuadPoly m) (pellVec2 m B) = 0 := by
  rw [dotInt_three]
  simp only [pellQuadPoly, pellVec2, vec3_zero, vec3_one, vec3_two]
  ring

/-- **Regime (ii)(b) — Exact Degree-`2` Exterior Rank Collapse (`Ω_2 ≡ 0`)**:
For **every** triple of horizons `(B_0, B_1, B_2)`, the `3 × 3` exterior flux of `pellVec2 m`
collapses identically to `0`, confirming that quadratic algebraics (`d = 2`) are exact
degree-`2` operator-horizon fixed points! -/
theorem pellVec2_exteriorFlux_two_collapse (m : ℕ) (B_seq : Fin 3 → ℕ) :
    exteriorFlux 2 (sampleHorizons (pellVec2 m) B_seq) = 0 := by
  apply exteriorFlux_eq_zero_of_ortho _ (pellQuadPoly m) (pellQuadPoly_nonZero m)
  intro i
  exact dotInt_pellQuadPoly m (B_seq i)

/-- Concrete specialization to `√2` (`m = 1`, `D = 2`):
`HasPersistentFlux 1` (`Ω_1 ≠ 0` forever) coexists with `Ω_2 ≡ 0` everywhere! -/
theorem sqrt2_horizon_dichotomy :
    HasPersistentFlux 1 (pellVec1 1) ∧
    (∀ B_seq : Fin 3 → ℕ, exteriorFlux 2 (sampleHorizons (pellVec2 1) B_seq) = 0) :=
  ⟨pellVec1_hasPersistentFlux 1, pellVec2_exteriorFlux_two_collapse 1⟩

end Horizon

end ConstructiveContinuum
