/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Expr.DiffElimination
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Joint Algebraic Independence and Verified Holographic Telescoper (`VerifiedTelescoper`)

File path: `ConstructiveContinuum/Expr/VerifiedTelescoper.lean`

Capstone sixth layer of `ConstructiveContinuum/Expr/`, uniting `QPoly`, `QRatFunc`, `LaurentOrbit`,
`WavefrontFingerprints`, and `DiffElimination`:

1. **Master Joint Algebraic Independence Theorem (`wavefront_joint_alg_indep_ratFunc` / `_poly`)**:
   Proves that `{H̃_B} ∪ {γ(B, p)}_{p ∈ ps} ∪ {ζ_B(k)}_{k ∈ ks}` are strictly jointly algebraically
   independent over `ℚ(B)` and `ℚ[B]`.
2. **Transcendence of `γ(B, p)` & Pre-Limit Non-Degeneracy of Even Zeta Values**:
   * `cocyclePrime_transcendental` & `cocyclePrime_not_rational`: every prime harmonic 2-cocycle is
     transcendental over `ℚ(B)`.
   * `even_zeta_prelimit_nondegenerate`: although `5 ζ(4) - 2 ζ(2)² = 0` at `B = ∞`, the pre-limit
     expression `5 ζ_B(4) - 2 ζ_B(2)²` never vanishes eventually for `B ≥ B₀`.
3. **Executable Verified Hermite--Karr Telescoper (`solveHolographicDecomp`)**:
   * Projects any `f : QRatFunc` uniquely onto `[ΔH̃_B, Δγ_p, Δζ_k]` (`holographic_decomp_unique`),
     leaving an orbitally orthogonal residual (`telescopingResidual_orthogonality`);
   * Certifies non-telescopability (`not_exact_delta_of_obstruction`) whenever any coordinate ≠ 0;
   * Reconstructs exact rational antidifferences `R(B)` via Laurent coset prefix sums
     (`antidiffOnCosets`) and emits a self-certifying `VerifiedHolographicDecomp`.
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Expr

open ConstructiveContinuum.Valuation
open ConstructiveContinuum.Horizon

/-! ### 1. Master Joint Algebraic Independence Theorems -/

/-- **Master Theorem (Joint Algebraic Independence of Wavefront Expressions over `ℚ(B)`)**:
For any duplicate-free list of primes `ps` and duplicate-free list of Zeta weights `ks` (`≥ 2`),
any polynomial `P ∈ ℚ(B)[Y_0, ..., Y_{N-1}]` (`N = 1 + ps.length + ks.length`) of degree `≤ D`
that vanishes on `(B, H̃_B, γ(B, p_i), ζ_B(k_j))` for all `B ≥ B₀` has **all coefficients zero**. -/
theorem wavefront_joint_alg_indep_ratFunc {ps : List Primes} {ks : List ℕ}
    (hps_nd : ps.Nodup) (hks_nd : ks.Nodup) (hks_ge2 : ∀ m ∈ ks, 2 ≤ m)
    (D : ℕ) (P : List ℕ → QRatFunc)
    (hvan : ∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B →
      evalMv (1 + ps.length + ks.length) D P (B : ℚ)
        (fun idx => wavefrontBasisSeqs ps ks idx B) = 0) :
    ∀ α ∈ monomsLe (1 + ps.length + ks.length) D, P α = 0 := by
  refine alg_indep_of_cohom_indep_ratFunc (B_step := 1)
    (f := fun idx => listAt 0 (wavefrontBasisSteps ps ks) idx) ?_ ?_ D P hvan
  · intro B hB idx hidx
    exact wavefrontBasisSeqs_step_eval ps ks hidx hB
  · intro u R hrel
    exact wavefrontBasis_cohom_indep hps_nd hks_nd hks_ge2 hrel

/-- **Joint Algebraic Independence of Wavefront Expressions over `ℚ[B]` (`QPoly`)**. -/
theorem wavefront_joint_alg_indep_poly {ps : List Primes} {ks : List ℕ}
    (hps_nd : ps.Nodup) (hks_nd : ks.Nodup) (hks_ge2 : ∀ m ∈ ks, 2 ≤ m)
    (D : ℕ) (P : List ℕ → QPoly)
    (hvan : ∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B →
      evalMvPoly (1 + ps.length + ks.length) D P (B : ℚ)
        (fun idx => wavefrontBasisSeqs ps ks idx B) = 0) :
    ∀ α ∈ monomsLe (1 + ps.length + ks.length) D, P α = 0 := by
  refine alg_indep_of_cohom_indep_poly (B_step := 1)
    (f := fun idx => listAt 0 (wavefrontBasisSteps ps ks) idx) ?_ ?_ D P hvan
  · intro B hB idx hidx
    exact wavefrontBasisSeqs_step_eval ps ks hidx hB
  · intro u R hrel
    exact wavefrontBasis_cohom_indep hps_nd hks_nd hks_ge2 hrel

/-! ### 2. Univariate Transcendence of `γ(B, p)` & Even-Zeta Pre-Limit Non-Degeneracy -/

/-- **Univariate Transcendence of `γ(B, p)` over `ℚ(B)`**:
For every prime `p`, no non-zero polynomial `P ∈ ℚ(B)[Y]` vanishes asymptotically on `γ(B, p)`. -/
theorem cocyclePrime_transcendental (p : Primes) (D : ℕ) (P : List ℕ → QRatFunc)
    (hvan : ∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B →
      evalMv 1 D P (B : ℚ) (fun _ => harmonicCocycle B p.val) = 0) :
    ∀ α ∈ monomsLe 1 D, P α = 0 := by
  refine alg_indep_of_cohom_indep_ratFunc (B_step := 1)
    (f := fun _ => cocyclePrimeStepRF p)
    (seq := fun _ B => harmonicCocycle B p.val) ?_ ?_ D P hvan
  · intro B hB _ _
    obtain ⟨hd, hev⟩ := eval_cocyclePrimeStepRF p hB
    exact ⟨hd, hev.symm⟩
  · intro u R hrel i hi
    have hi0 : i = 0 := by omega
    subst hi0
    have h1 : QRatFunc.smul (u 0) (cocyclePrimeStepRF p) = R.delta := by
      simpa [ratFuncRangeSum] using hrel
    have horb := congrArg (orbitalResidue (-(1 / (p.val : ℚ))) 1) h1
    rw [orbitalResidue_smul, orbital_cocyclePrime_prime_one p p,
        orbitalResidue_delta_eq_zero] at horb
    simp only [↓reduceIte] at horb
    have hp_pos : (0 : ℚ) < (p.val : ℚ) := Nat.cast_pos.mpr p.prop.pos
    have hinv_ne : -(1 / (p.val : ℚ)) ≠ 0 := by
      have hd : (0 : ℚ) < 1 / (p.val : ℚ) := div_pos zero_lt_one hp_pos
      linarith
    exact (mul_eq_zero.mp horb).resolve_right hinv_ne

/-- **Rational Non-Representability of `γ(B, p)`**:
For every prime `p`, `γ(B, p)` cannot coincide asymptotically with any `R(B) ∈ ℚ(B)`. -/
theorem cocyclePrime_not_rational (p : Primes) (R : QRatFunc) :
    ¬ ∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B → harmonicCocycle B p.val = R.eval (B : ℚ) := by
  rintro ⟨B₀, hB₀⟩
  let N₀ : ℕ :=
    max (max B₀ 1)
      (max (QPoly.natUpper R.den.rootBound) (QPoly.natUpper R.shift.den.rootBound))
  have hfeq : cocyclePrimeStepRF p = R.delta := by
    rw [QRatFunc.eq_iff_eventually_eval_eq]
    refine ⟨N₀, fun B hBN => ?_⟩
    have hB0 : B₀ ≤ B := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hBN)
    have hB1 : 1 ≤ B := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hBN)
    have hr1 : R.den.rootBound ≤ |(B : ℚ)| := by
      rw [abs_of_nonneg (Nat.cast_nonneg B)]
      exact le_of_lt (lt_of_lt_of_le (QPoly.lt_natUpper _)
        (Nat.cast_le.mpr (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hBN))))
    have hr2 : R.shift.den.rootBound ≤ |(B : ℚ)| := by
      rw [abs_of_nonneg (Nat.cast_nonneg B)]
      exact le_of_lt (lt_of_lt_of_le (QPoly.lt_natUpper _)
        (Nat.cast_le.mpr (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hBN))))
    have hdR := QPoly.eval_ne_zero_of_rootBound_le R.den_ne_zero hr1
    have hdRs := QPoly.eval_ne_zero_of_rootBound_le R.shift.den_ne_zero hr2
    have hr_next : R.den.rootBound ≤ |(1 + (B : ℚ))| := by
      have hpos : (0 : ℚ) ≤ 1 + (B : ℚ) := by positivity
      have hB_nn : |(B : ℚ)| = (B : ℚ) := abs_of_nonneg (Nat.cast_nonneg B)
      rw [abs_of_nonneg hpos]
      linarith [hr1, hB_nn]
    have hdR1 := QPoly.eval_ne_zero_of_rootBound_le R.den_ne_zero hr_next
    have hsh_ev := (QRatFunc.eval_shiftBy_of_den_ne 1 (f := R) (x := (B : ℚ)) hdR1).2
    change R.shift.eval (B : ℚ) = R.eval (1 + (B : ℚ)) at hsh_ev
    have hc : (1 : ℚ) + (B : ℚ) = ((B + 1 : ℕ) : ℚ) := by push_cast; ring
    rw [hc] at hsh_ev
    have hdel_ev : R.delta.eval (B : ℚ) = R.eval (((B + 1 : ℕ) : ℚ)) - R.eval (B : ℚ) := by
      unfold QRatFunc.delta
      rw [(QRatFunc.eval_sub_of_den_ne hdRs hdR).2, hsh_ev]
    rw [(eval_cocyclePrimeStepRF p hB1).2, hdel_ev,
        hB₀ (B + 1) (by omega), hB₀ B hB0]
  have horb := congrArg (orbitalResidue (-(1 / (p.val : ℚ))) 1) hfeq
  rw [orbital_cocyclePrime_prime_one p p, orbitalResidue_delta_eq_zero] at horb
  simp only [↓reduceIte] at horb
  have hp_pos : (0 : ℚ) < (p.val : ℚ) := Nat.cast_pos.mpr p.prop.pos
  have hdiv_pos : (0 : ℚ) < 1 / (p.val : ℚ) := div_pos zero_lt_one hp_pos
  linarith

/-- **Pre-Limit Non-Degeneracy of the Even Zeta Relation (`5 ζ_B(4) - 2 ζ_B(2)² ≢ 0`)**:
In the `B → ∞` limit, `5 ζ(4) - 2 ζ(2)² = 5(π⁴/90) - 2(π²/6)² = 0` collapses due to loss of
finite-horizon pole-order distinctions. At finite budget, no threshold `B₀` can make
`5 * harmonicZeta 4 B - 2 * (harmonicZeta 2 B)^2` vanish for all `B ≥ B₀`. -/
theorem even_zeta_prelimit_nondegenerate :
    ¬ ∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B →
      5 * harmonicZeta 4 B - 2 * (harmonicZeta 2 B) ^ 2 = 0 := by
  rintro ⟨B₀, hB₀⟩
  let f : ℕ → QRatFunc := fun i => if i = 0 then zetaStepRF 2 else zetaStepRF 4
  let seq : ℕ → ℕ → ℚ := fun i B => if i = 0 then harmonicZeta 2 B else harmonicZeta 4 B
  let P : List ℕ → QPoly := fun α =>
    if α = [0, 1] then QPoly.const 5
    else if α = [2, 0] then QPoly.const (-2)
    else 0
  have hstep : ∀ B : ℕ, 1 ≤ B → ∀ i < 2,
      (f i).den.eval (B : ℚ) ≠ 0 ∧ seq i (B + 1) - seq i B = (f i).eval (B : ℚ) := by
    intro B _ i hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · dsimp [f, seq]
      obtain ⟨hd, hev⟩ := eval_zetaStepRF 2 B
      exact ⟨hd, hev.symm⟩
    · dsimp [f, seq]
      obtain ⟨hd, hev⟩ := eval_zetaStepRF 4 B
      exact ⟨hd, hev.symm⟩
  have hcohom : ∀ (u : ℕ → ℚ) (R : QRatFunc),
      ratFuncRangeSum (fun i => QRatFunc.smul (u i) (f i)) 2 = R.delta →
        ∀ i < 2, u i = 0 := by
    intro u R hrel i hi
    have hsum :
        QRatFunc.smul (u 0) (zetaStepRF 2) + QRatFunc.smul (u 1) (zetaStepRF 4) = R.delta := by
      simpa [ratFuncRangeSum, f, _root_.zero_add] using hrel
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · have h2 := congrArg (orbitalResidue 0 2) hsum
      rw [orbitalResidue_add, orbitalResidue_smul, orbitalResidue_smul,
          orbital_zeta_int_order (by decide) (by decide),
          orbital_zeta_int_order (by decide) (by decide),
          orbitalResidue_delta_eq_zero] at h2
      norm_num at h2
      exact h2
    · have h4 := congrArg (orbitalResidue 0 4) hsum
      rw [orbitalResidue_add, orbitalResidue_smul, orbitalResidue_smul,
          orbital_zeta_int_order (by decide) (by decide),
          orbital_zeta_int_order (by decide) (by decide),
          orbitalResidue_delta_eq_zero] at h4
      norm_num at h4
      exact h4
  have hvan : ∃ B₁ : ℕ, ∀ B : ℕ, B₁ ≤ B → evalMvPoly 2 2 P (B : ℚ) (fun i => seq i B) = 0 := by
    refine ⟨B₀, fun B hB => ?_⟩
    have hev_eq :
        evalMvPoly 2 2 P (B : ℚ) (fun i => seq i B) =
          5 * harmonicZeta 4 B - 2 * (harmonicZeta 2 B) ^ 2 := by
      have hmon : monomsLe 2 2 = [[0, 0], [0, 1], [1, 0], [0, 2], [1, 1], [2, 0]] := by decide
      rw [evalMvPoly, hmon]
      simp [listSum, monomEval, P, seq]
      ring
    rw [hev_eq]
    exact hB₀ B hB
  have hall0 := alg_indep_of_cohom_indep_poly hstep hcohom 2 P hvan
  have hmem : [0, 1] ∈ monomsLe 2 2 := mem_monomsLe_iff.mpr ⟨rfl, by decide⟩
  have hp0 : P [0, 1] = 0 := hall0 [0, 1] hmem
  dsimp [P] at hp0
  exact QPoly.const_ne_zero (by norm_num : (5 : ℚ) ≠ 0) hp0

/-! ### 3. Verified Hermite--Karr Cohomology Projection & Exact Rational Telescoper -/

/-- Tabulate `[g 0, g 1, ..., g (n - 1)]` as a computable `List`. -/
def tabulateList (g : ℕ → α) : ℕ → List α
  | 0 => []
  | n + 1 => g 0 :: tabulateList (fun i => g (i + 1)) n

theorem length_tabulateList (g : ℕ → α) (n : ℕ) : (tabulateList g n).length = n := by
  induction n generalizing g with
  | zero => rfl
  | succ m ih => simp [tabulateList, ih]

theorem listAt_tabulateList (d : α) (g : ℕ → α) {n i : ℕ} (hi : i < n) :
    listAt d (tabulateList g n) i = g i := by
  induction n generalizing g i with
  | zero => omega
  | succ m ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih (fun k => g (k + 1)) (by omega)

theorem ratFuncRangeSum_congr {f g : ℕ → QRatFunc} {d : ℕ}
    (h : ∀ i < d, f i = g i) : ratFuncRangeSum f d = ratFuncRangeSum g d := by
  induction d with
  | zero => rfl
  | succ m ih =>
    unfold ratFuncRangeSum
    rw [ih (fun i hi => h i (by omega)), h m (Nat.lt_succ_self m)]

theorem wavefrontLinearComb_congr (ps : List Primes) (ks : List ℕ)
    {cH₁ cH₂ : ℚ} {cP₁ cP₂ cZ₁ cZ₂ : ℕ → ℚ}
    (hH : cH₁ = cH₂)
    (hP : ∀ i < ps.length, cP₁ i = cP₂ i)
    (hZ : ∀ j < ks.length, cZ₁ j = cZ₂ j) :
    wavefrontLinearComb ps ks cH₁ cP₁ cZ₁ = wavefrontLinearComb ps ks cH₂ cP₂ cZ₂ := by
  unfold wavefrontLinearComb
  have hP_sum :
      ratFuncRangeSum
        (fun i => QRatFunc.smul (cP₁ i) (cocyclePrimeStepRF (listAt defaultPrime ps i)))
        ps.length =
      ratFuncRangeSum
        (fun i => QRatFunc.smul (cP₂ i) (cocyclePrimeStepRF (listAt defaultPrime ps i)))
        ps.length := ratFuncRangeSum_congr fun i hi => by rw [hP i hi]
  have hZ_sum :
      ratFuncRangeSum (fun j => QRatFunc.smul (cZ₁ j) (zetaStepRF (listAt 2 ks j))) ks.length =
      ratFuncRangeSum (fun j => QRatFunc.smul (cZ₂ j) (zetaStepRF (listAt 2 ks j))) ks.length :=
    ratFuncRangeSum_congr fun j hj => by rw [hZ j hj]
  rw [hH, hP_sum, hZ_sum]

theorem wavefrontLinearComb_zero (ps : List Primes) (ks : List ℕ) :
    wavefrontLinearComb ps ks 0 (fun _ => 0) (fun _ => 0) = 0 := by
  have hsmul0 : ∀ g : QRatFunc, QRatFunc.smul 0 g = 0 := fun g => by
    change QRatFunc.const 0 * g = 0
    have hc0 : QRatFunc.const 0 = 0 :=
      QRatFunc.ext ((QPoly.const_eq_zero_iff 0).mpr rfl) rfl
    rw [hc0, zero_mul]
  have hsum0 : ∀ (g : ℕ → QRatFunc) (d : ℕ),
      ratFuncRangeSum (fun k => QRatFunc.smul 0 (g k)) d = 0 := by
    intro g d
    induction d with
    | zero => rfl
    | succ m ih =>
      unfold ratFuncRangeSum
      rw [ih, hsmul0, _root_.add_zero]
  unfold wavefrontLinearComb
  rw [hsmul0, hsum0, hsum0]
  ring

/-- Computable coordinate extractor for `Δζ_B(ks[j])` via `Orb_{ℤ, ks[j]}`. -/
def extractZetaCoord (ks : List ℕ) (f : QRatFunc) (j : ℕ) : ℚ :=
  orbitalResidue 0 (listAt 2 ks j) f

/-- Computable coordinate extractor for `Δ_B γ(B, ps[i])` via `-p_i * Orb_{-1/p_i + ℤ, 1}`. -/
def extractPrimeCoord (ps : List Primes) (f : QRatFunc) (i : ℕ) : ℚ :=
  -((listAt defaultPrime ps i).val : ℚ) *
    orbitalResidue (-(1 / ((listAt defaultPrime ps i).val : ℚ))) 1 f

/-- Computable coordinate extractor for the harmonic stem `ΔH̃_B`. -/
def extractStemCoord (ps : List Primes) (f : QRatFunc) : ℚ :=
  orbitalResidue 0 1 f -
    (Finset.range ps.length).sum
      (fun i => extractPrimeCoord ps f i *
        ((((listAt defaultPrime ps i).val : ℚ) - 1) /
          ((listAt defaultPrime ps i).val : ℚ)))

/-- Non-telescopable singular projection onto `[ΔH̃_B] ⊕ bigoplus Δγ_p ⊕ bigoplus Δζ_k`. -/
def singularProjection (ps : List Primes) (ks : List ℕ) (f : QRatFunc) : QRatFunc :=
  wavefrontLinearComb ps ks
    (extractStemCoord ps f) (extractPrimeCoord ps f) (extractZetaCoord ks f)

/-- Stripped remainder `f - singularProjection ps ks f` after removing orbital obstructions. -/
def telescopingResidual (ps : List Primes) (ks : List ℕ) (f : QRatFunc) : QRatFunc :=
  f - singularProjection ps ks f

theorem eq_singularProjection_add_residual (ps : List Primes) (ks : List ℕ) (f : QRatFunc) :
    f = singularProjection ps ks f + telescopingResidual ps ks f := by
  unfold telescopingResidual
  ring

/-- **Orbital Orthogonality of `telescopingResidual`**:
Subtracting `singularProjection` annihilates every probed integer and prime-coset residue. -/
theorem telescopingResidual_orthogonality {ps : List Primes} {ks : List ℕ}
    (hps_nd : ps.Nodup) (hks_nd : ks.Nodup) (hks_ge2 : ∀ m ∈ ks, 2 ≤ m) (f : QRatFunc) :
    orbitalResidue 0 1 (telescopingResidual ps ks f) = 0 ∧
      (∀ i < ps.length,
        orbitalResidue (-(1 / ((listAt defaultPrime ps i).val : ℚ))) 1
          (telescopingResidual ps ks f) = 0) ∧
      (∀ j < ks.length,
        orbitalResidue 0 (listAt 2 ks j) (telescopingResidual ps ks f) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold telescopingResidual singularProjection
    rw [orbitalResidue_sub, orbital_readout_stem hks_ge2]
    unfold extractStemCoord
    ring
  · intro i hi
    unfold telescopingResidual singularProjection
    rw [orbitalResidue_sub, orbital_readout_prime hps_nd hks_ge2 _ _ _ hi]
    unfold extractPrimeCoord
    have hp0 : ((listAt defaultPrime ps i).val : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (listAt defaultPrime ps i).prop.pos)
    field_simp [hp0]
    ring
  · intro j hj
    unfold telescopingResidual singularProjection
    rw [orbitalResidue_sub, orbital_readout_zeta hks_nd hks_ge2 _ _ _ hj]
    unfold extractZetaCoord
    ring
/-- **Canonical Uniqueness of Hermite--Karr Cohomological Decomposition**:
Whenever `f = wavefrontLinearComb ps ks cH cP cZ + R.delta`, the basis coordinates are uniquely
equal to `(extractStemCoord, extractPrimeCoord, extractZetaCoord)` and `R.delta` equals
`telescopingResidual ps ks f`. -/
theorem holographic_decomp_unique {ps : List Primes} {ks : List ℕ}
    (hps_nd : ps.Nodup) (hks_nd : ks.Nodup) (hks_ge2 : ∀ m ∈ ks, 2 ≤ m)
    {f R : QRatFunc} {cH : ℚ} {cP cZ : ℕ → ℚ}
    (hdecomp : f = wavefrontLinearComb ps ks cH cP cZ + R.delta) :
    cH = extractStemCoord ps f ∧
      (∀ i < ps.length, cP i = extractPrimeCoord ps f i) ∧
      (∀ j < ks.length, cZ j = extractZetaCoord ks f j) ∧
      R.delta = telescopingResidual ps ks f := by
  have hcZ : ∀ j < ks.length, cZ j = extractZetaCoord ks f j := fun j hj => by
    unfold extractZetaCoord
    rw [hdecomp, orbitalResidue_add, orbital_readout_zeta hks_nd hks_ge2 _ _ _ hj,
        orbitalResidue_delta_eq_zero, _root_.add_zero]
  have hcP : ∀ i < ps.length, cP i = extractPrimeCoord ps f i := fun i hi => by
    unfold extractPrimeCoord
    rw [hdecomp, orbitalResidue_add, orbital_readout_prime hps_nd hks_ge2 _ _ _ hi,
        orbitalResidue_delta_eq_zero, _root_.add_zero]
    have hp0 : ((listAt defaultPrime ps i).val : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (listAt defaultPrime ps i).prop.pos)
    field_simp [hp0]
  have hcH : cH = extractStemCoord ps f := by
    unfold extractStemCoord
    have horb_f : orbitalResidue 0 1 f =
        cH + (Finset.range ps.length).sum
          (fun i => cP i *
            ((((listAt defaultPrime ps i).val : ℚ) - 1) /
              ((listAt defaultPrime ps i).val : ℚ))) := by
      rw [hdecomp, orbitalResidue_add, orbital_readout_stem hks_ge2,
          orbitalResidue_delta_eq_zero, _root_.add_zero]
    have hsum_eq :
        (Finset.range ps.length).sum
            (fun i => cP i *
              ((((listAt defaultPrime ps i).val : ℚ) - 1) /
                ((listAt defaultPrime ps i).val : ℚ))) =
          (Finset.range ps.length).sum
            (fun i => extractPrimeCoord ps f i *
              ((((listAt defaultPrime ps i).val : ℚ) - 1) /
                ((listAt defaultPrime ps i).val : ℚ))) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hcP i (Finset.mem_range.mp hi)]
    linarith [horb_f, hsum_eq]
  have hsing : wavefrontLinearComb ps ks cH cP cZ = singularProjection ps ks f :=
    wavefrontLinearComb_congr ps ks hcH hcP hcZ
  have hrem : R.delta = telescopingResidual ps ks f := by
    unfold telescopingResidual
    rw [← hsing]
    calc
      R.delta = (wavefrontLinearComb ps ks cH cP cZ + R.delta) -
          wavefrontLinearComb ps ks cH cP cZ := by ring
      _ = f - wavefrontLinearComb ps ks cH cP cZ := by rw [← hdecomp]
  exact ⟨hcH, hcP, hcZ, hrem⟩

/-- Boolean check whether `g i ≠ 0` for some `i < n`. -/
def hasNonzeroInRange (g : ℕ → ℚ) : ℕ → Bool
  | 0 => false
  | n + 1 => decide (g n ≠ 0) || hasNonzeroInRange g n

theorem hasNonzeroInRange_iff {g : ℕ → ℚ} {n : ℕ} :
    hasNonzeroInRange g n = true ↔ ∃ i < n, g i ≠ 0 := by
  induction n with
  | zero => simp [hasNonzeroInRange]
  | succ m ih =>
    unfold hasNonzeroInRange
    simp only [Bool.or_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro (hm | ⟨i, hi, hne⟩)
      · exact ⟨m, Nat.lt_succ_self m, hm⟩
      · exact ⟨i, by omega, hne⟩
    · rintro ⟨i, hi, hne⟩
      by_cases him : i = m
      · subst him; exact Or.inl hne
      · exact Or.inr ⟨i, by omega, hne⟩

/-- Executable detector returning `true` when `f` has a non-zero transcendental obstruction. -/
def hasTranscendentalObstruction (ps : List Primes) (ks : List ℕ) (f : QRatFunc) : Bool :=
  decide (extractStemCoord ps f ≠ 0) ||
    hasNonzeroInRange (extractPrimeCoord ps f) ps.length ||
    hasNonzeroInRange (extractZetaCoord ks f) ks.length

/-- **Certified Non-Telescopability Theorem**:
If `hasTranscendentalObstruction ps ks f = true`,
`f` is provably not `R.delta` for any `R ∈ ℚ(B)`. -/
theorem not_exact_delta_of_obstruction {ps : List Primes} {ks : List ℕ}
    (hps_nd : ps.Nodup) (hks_nd : ks.Nodup) (hks_ge2 : ∀ m ∈ ks, 2 ≤ m)
    {f : QRatFunc} (hobs : hasTranscendentalObstruction ps ks f = true) :
    ∀ R : QRatFunc, f ≠ R.delta := by
  intro R hfeq
  have h0_comb : f = wavefrontLinearComb ps ks 0 (fun _ => 0) (fun _ => 0) + R.delta := by
    rw [wavefrontLinearComb_zero, _root_.zero_add, hfeq]
  obtain ⟨hH, hP, hZ, _⟩ := holographic_decomp_unique hps_nd hks_nd hks_ge2 h0_comb
  unfold hasTranscendentalObstruction at hobs
  simp only [Bool.or_eq_true, decide_eq_true_eq, hasNonzeroInRange_iff] at hobs
  rcases hobs with ((hneH | ⟨i, hi, hneP⟩) | ⟨j, hj, hneZ⟩)
  · exact hneH hH.symm
  · exact hneP (hP i hi).symm
  · exact hneZ (hZ j hj).symm

/-! #### Laurent Prefix-Sum Rational Antidifference Finder (`antidiffOnCosets`) -/

/-- Antidifference component on coset `c + ℤ` at pole order `k ≥ 1` via Laurent prefix sums. -/
def antidiffCosetOrder (c : ℚ) (k : ℕ) (g : QRatFunc) : QRatFunc :=
  let M : ℕ := orbitalBound c g
  ratFuncRangeSum
    (fun j =>
      let n : ℤ := -(M : ℤ) + (j : ℤ)
      let r : ℚ := intRangeSum (fun m => laurentCoeff (c + (m : ℚ)) k g) (-(M : ℤ)) n
      if r = 0 then 0 else QRatFunc.smul r (QRatFunc.linPow (c + (n : ℚ)) k))
    (2 * M + 1)

/-- Antidifference component across all pole orders `1 .. g.den.natDegree` on coset `c + ℤ`. -/
def antidiffCoset (c : ℚ) (g : QRatFunc) : QRatFunc :=
  ratFuncRangeSum (fun idx => antidiffCosetOrder c (idx + 1) g) g.den.natDegree

/-- Candidate rational antidifference summed across candidate cosets `cosets : List ℚ`. -/
def antidiffOnCosets : List ℚ → QRatFunc → QRatFunc
  | [], _ => 0
  | c :: cs, g => antidiffCoset c g + antidiffOnCosets cs g

/-- Self-certifying holographic decomposition witness for `f : QRatFunc`. -/
structure VerifiedHolographicDecomp (ps : List Primes) (ks : List ℕ) (f : QRatFunc) where
  cH : ℚ
  cP : List ℚ
  cZ : List ℚ
  antidiff : QRatFunc
  cP_len : cP.length = ps.length
  cZ_len : cZ.length = ks.length
  cert : f = wavefrontLinearComb ps ks cH (listAt 0 cP) (listAt 0 cZ) + antidiff.delta

/-- **`#eval`-Executable Self-Certifying Hermite--Karr Solver**:
Extracts exact transcendental wavefront coordinates `(cH, cP, cZ)`, constructs the candidate
rational antidifference `R` on `cosets`, and verifies `f = sing + R.delta` via `DecidableEq`. -/
def solveHolographicDecomp (ps : List Primes) (ks : List ℕ) (cosets : List ℚ) (f : QRatFunc) :
    Option (VerifiedHolographicDecomp ps ks f) :=
  let cH := extractStemCoord ps f
  let cP := tabulateList (extractPrimeCoord ps f) ps.length
  let cZ := tabulateList (extractZetaCoord ks f) ks.length
  let sing := wavefrontLinearComb ps ks cH (listAt 0 cP) (listAt 0 cZ)
  let R := antidiffOnCosets cosets (f - sing)
  if h : f = sing + R.delta then
    some
      { cH := cH
        cP := cP
        cZ := cZ
        antidiff := R
        cP_len := length_tabulateList _ _
        cZ_len := length_tabulateList _ _
        cert := h }
  else
    none

/-- Every witness returned by `solveHolographicDecomp` carries canonical, unique coordinates. -/
theorem solveHolographicDecomp_sound_unique {ps : List Primes} {ks : List ℕ}
    (hps_nd : ps.Nodup) (hks_nd : ks.Nodup) (hks_ge2 : ∀ m ∈ ks, 2 ≤ m)
    {cosets : List ℚ} {f : QRatFunc} {d : VerifiedHolographicDecomp ps ks f}
    (_hsolve : solveHolographicDecomp ps ks cosets f = some d) :
    f = wavefrontLinearComb ps ks d.cH (listAt 0 d.cP) (listAt 0 d.cZ) + d.antidiff.delta ∧
      d.cH = extractStemCoord ps f ∧
      (∀ i < ps.length, listAt 0 d.cP i = extractPrimeCoord ps f i) ∧
      (∀ j < ks.length, listAt 0 d.cZ j = extractZetaCoord ks f j) := by
  obtain ⟨hH, hP, hZ, _⟩ := holographic_decomp_unique hps_nd hks_nd hks_ge2 d.cert
  exact ⟨d.cert, hH, hP, hZ⟩

/-- Canonical showcase identity: `1 / (B(B + 2))` telescopes exactly to
`Δ(-1/(2B) - 1/(2(B + 1)))` with zero transcendental residue. -/
theorem twoStepRational_exact_delta :
    QRatFunc.mkRat 1 (QPoly.X * (QPoly.X + QPoly.const 2)) =
      (-QRatFunc.smul (1 / 2) (QRatFunc.linPow 0 1 + QRatFunc.linPow (-1) 1)).delta := by
  rw [QRatFunc.eq_iff_eventually_eval_eq]
  refine ⟨1, fun B hB => ?_⟩
  have hB_pos : (0 : ℚ) < (B : ℚ) := Nat.cast_pos.mpr hB
  have hden_lhs : (QPoly.X * (QPoly.X + QPoly.const 2)).eval (B : ℚ) ≠ 0 := by
    simp only [QPoly.eval_mul_ring, QPoly.eval_add_ring, QPoly.eval_X, QPoly.eval_const]
    positivity
  rw [(QRatFunc.eval_mkRat_of_den_ne hden_lhs).2]
  let R : QRatFunc := -QRatFunc.smul (1 / 2) (QRatFunc.linPow 0 1 + QRatFunc.linPow (-1) 1)
  have hR_eval : ∀ x : ℚ, 0 < x →
      R.den.eval x ≠ 0 ∧ R.eval x = -((1 / 2 : ℚ) * (1 / x + 1 / (x + 1))) := by
    intro x hx
    have h0 : (QRatFunc.linPow 0 1).den.eval x ≠ 0 := den_eval_linPow_ne_zero 1 (ne_of_gt hx)
    have hm1 : (QRatFunc.linPow (-1) 1).den.eval x ≠ 0 := den_eval_linPow_ne_zero 1 (by linarith)
    obtain ⟨hd_add, hev_add⟩ := QRatFunc.eval_add_of_den_ne h0 hm1
    have hd_sm := den_eval_smul_ne_zero (1 / 2) hd_add
    refine ⟨hd_sm, ?_⟩
    dsimp [R]
    rw [QRatFunc.eval_neg, QRatFunc.eval_smul, hev_add,
        QRatFunc.eval_linPow, QRatFunc.eval_linPow]
    have hs1 : (x - 0) ^ 1 = x := by ring
    have hs2 : (x - -1) ^ 1 = x + 1 := by ring
    rw [hs1, hs2]
  obtain ⟨hd_B, hev_B⟩ := hR_eval (B : ℚ) hB_pos
  obtain ⟨hd_B1, hev_B1⟩ := hR_eval (1 + (B : ℚ)) (by positivity)
  obtain ⟨hd_sh, hev_sh⟩ := QRatFunc.eval_shiftBy_of_den_ne 1 (f := R) (x := (B : ℚ)) hd_B1
  change _ = (QRatFunc.shiftBy 1 R - R).eval (B : ℚ)
  rw [(QRatFunc.eval_sub_of_den_ne hd_sh hd_B).2, hev_sh, hev_B1, hev_B]
  simp only [QPoly.eval_one_ring, QPoly.eval_mul_ring, QPoly.eval_add_ring,
    QPoly.eval_X, QPoly.eval_const]
  have h1 : (B : ℚ) ≠ 0 := ne_of_gt hB_pos
  have h2 : (B : ℚ) + 1 ≠ 0 := by positivity
  have h3 : 1 + (B : ℚ) + 1 ≠ 0 := by positivity
  have h4 : (B : ℚ) + 2 ≠ 0 := by positivity
  have h5 : 1 + (B : ℚ) ≠ 0 := by positivity
  field_simp [h1, h2, h3, h4, h5]
  ring

end Expr

end ConstructiveContinuum
