/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Elliptic.LocalFrobenius
public import ConstructiveContinuum.Elliptic.RealPeriod
public import ConstructiveContinuum.Elliptic.WavefrontHeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import ConstructiveContinuum.Elliptic.RatInterval

/-!
# Pre-Limit Rational L-Series, Rank-0 Engine, and Higher-Rank Interfaces (`PreLimitLSeries`)

File path: `ConstructiveContinuum/Elliptic/PreLimitLSeries.lean`

Purely rational (`ℚ`-valued, `Real`-free, `i`-free, `γ`-free, `noncomputable`-free) analytic
front-end for the Birch and Swinnerton-Dyer program:
1. **Modular Curve Specification (`ModularCurveSpec`)**: Packages `(E, N, W_E ∈ {-1, +1})` with
   verified semistable instances `spec11a1`, `spec571a1`, `spec37a1`, and `spec389a1`.
2. **Certified Elementary Kernels (`expNegBox`, `logRatBox`, `baseScaleBox`)**:
   - Dyadic scaling + alternating Leibniz bracket for `G₀(x) = e^{-x}`;
   - Dyadic-Cayley rational bracket for `ln t` (`t ≥ 1`);
   - Base scale interval `α_E = 2 π / √N`.
3. **Complete Rank-`0` Pre-Limit Engine (`lValueRank0ScaledBox`, `lValueRank0Box`,
   `scaleResonanceGapRank0`, `bsdShaQuotientRank0Box`)**:
   Mathematically exact for arbitrary scale `λ > 0`, ready for machine-checked `|Ш|` enclosure
   on `11.a1` (`|Ш| = 1`) and `571.a1` (`|Ш| = 4`).
4. **Abstract Higher-Rank Interface (`HigherWeightOracle`, `lStarSymmBox`, `bsdShaQuotientBox`)**:
   Clean theorem interface for `r ≥ 1` at the symmetric point `λ = 1`, decoupling BSD wiring
   from the open design of convergent `E₁(x)` / `G₂(x)` rational kernels and tail bounds.
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Elliptic

private theorem cond_pos {α : Type*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := by
  split
  · rfl
  · next hn => exact absurd h hn

private theorem cond_neg {α : Type*} {P : Prop} [Decidable P] (h : ¬P) (a b : α) :
    (if P then a else b) = b := by
  split
  · next hp => exact absurd hp h
  · rfl

/-! ### 1. Modular Curve Specification & Canonical Benchmark Instances -/

/-- Arithmetic-modular package for an integral Weierstrass curve `E / ℚ` of conductor `N ≥ 1`
and global functional-equation root number `W_E ∈ {-1, +1}`. -/
structure ModularCurveSpec where
  curve : WeierstrassModel
  conductor : ℕ
  rootNumber : ℤ
  hCond_pos : 0 < conductor
  hRoot_sq : rootNumber ^ 2 = 1
  deriving Repr

/-- **LMFDB `11.a1`** (`r = 0`, `N = 11`, `W = +1`, `#E_tors = 5`, `|Ш| = 1`). -/
def spec11a1 : ModularCurveSpec :=
  { curve := curve11a1
    conductor := 11
    rootNumber := 1
    hCond_pos := by decide
    hRoot_sq := by decide }

/-- **LMFDB `571.a1`** (`r = 0`, `N = 571`, `W = +1`, `#E_tors = 1`, **`|Ш| = 4`**). -/
def spec571a1 : ModularCurveSpec :=
  { curve := curve571a1
    conductor := 571
    rootNumber := 1
    hCond_pos := by decide
    hRoot_sq := by decide }

/-- **LMFDB `37.a1`** (`r = 1`, `N = 37`, `W = -1`, `#E_tors = 1`, `|Ш| = 1`). -/
def spec37a1 : ModularCurveSpec :=
  { curve := curve37a1
    conductor := 37
    rootNumber := -1
    hCond_pos := by decide
    hRoot_sq := by decide }

/-- **LMFDB `389.a1`** (**`r = 2`**, `N = 389`, `W = +1`, `#E_tors = 1`, `|Ш| = 1`). -/
def spec389a1 : ModularCurveSpec :=
  { curve := curve389a1
    conductor := 389
    rootNumber := 1
    hCond_pos := by decide
    hRoot_sq := by decide }

/-- Semistable prime-conductor root number consistency: `W_E = a_N(E)` holds across all four
canonical benchmarks (`+1` on `11.a1, 571.a1, 389.a1`, `-1` on `37.a1`). -/
theorem benchmark_semistable_rootNumbers :
    spec11a1.rootNumber = curve11a1.ap 11 ∧
    spec571a1.rootNumber = curve571a1.ap 571 ∧
    spec37a1.rootNumber = curve37a1.ap 37 ∧
    spec389a1.rootNumber = curve389a1.ap 389 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [curve11a1_red11.2]; rfl
  · rw [curve571a1_red571.2]; rfl
  · rw [curve37a1_red37.2]; rfl
  · rw [curve389a1_red389.2]; rfl

/-! ### 2. Interval Helpers, Exponential Kernel `expNegBox`, and `logRatBox` -/

namespace RatInterval

/-- Symmetric uncertainty pad `[I.lo - ε, I.hi + ε]` (`ε ≥ 0`). -/
def padSymm (ε : ℚ) (I : RatInterval) : RatInterval :=
  ⟨I.lo - ε, I.hi + ε⟩

theorem Valid.padSymm {ε : ℚ} (hε : 0 ≤ ε) {I : RatInterval} (hI : I.Valid) :
    (I.padSymm ε).Valid := by
  unfold RatInterval.padSymm Valid at *
  linarith

/-- Iterated positive interval squaring `I ↦ I^{2^s}` with `bits`-bit dyadic coarsening. -/
def iterPow2Pos (bits : ℕ) : ℕ → RatInterval → RatInterval
  | 0, I => I
  | s + 1, I =>
    let sqI := (I.mulPos I).coarsenPos bits
    iterPow2Pos bits s sqI

theorem PosValid.iterPow2Pos (bits : ℕ) : ∀ (s : ℕ) {I : RatInterval},
    I.PosValid → (I.iterPow2Pos bits s).PosValid
  | 0, _, hI => hI
  | s + 1, _, hI => ((hI.mulPos hI).coarsenPos bits).iterPow2Pos bits s

end RatInterval

/-- Adaptive logarithmic fuel guaranteeing `x / 2^fuel < 1/2` unconditionally for all `x : ℚ`. -/
def dyadicFuel (x : ℚ) : ℕ :=
  Nat.log2 (⌊max x 0⌋.toNat + 1) + 2

/-- Find dyadic halving shift `s` such that `x / 2^s ≤ 1 / 2` (`fuel`-driven). -/
def expHalvingShift : ℕ → ℚ → ℕ
  | 0, _ => 0
  | fuel + 1, x =>
    if x ≤ 1 / 2 then 0 else 1 + expHalvingShift fuel (x / 2)

/-- Pair-grouped alternating Taylor summand for `e^{-u}` (`0 ≤ u ≤ 1/2`):
`u^{2j} / (2j)! - u^{2j+1} / (2j+1)! ≥ 0`. -/
def expNegPairTerm (u : ℚ) (j : ℕ) : ℚ :=
  let k := 2 * j
  (u ^ k / (Nat.factorial k : ℚ)) - (u ^ (k + 1) / (Nat.factorial (k + 1) : ℚ))

theorem expNegPairTerm_nonneg {u : ℚ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (j : ℕ) :
    0 ≤ expNegPairTerm u j := by
  unfold expNegPairTerm
  dsimp only
  set k := 2 * j
  have hfk_pos : (0 : ℚ) < (Nat.factorial k : ℚ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hfk1_pos : (0 : ℚ) < (Nat.factorial (k + 1) : ℚ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (k + 1))
  rw [sub_nonneg, div_le_div_iff₀ hfk1_pos hfk_pos]
  have hfac : (Nat.factorial (k + 1) : ℚ) = ((k + 1 : ℕ) : ℚ) * (Nat.factorial k : ℚ) := by
    rw [Nat.factorial_succ]
    push_cast
    rfl
  have hpow : u ^ (k + 1) = u ^ k * u := pow_succ u k
  rw [hfac, hpow]
  have huk_nn : 0 ≤ u ^ k := pow_nonneg hu0 k
  have hk1_ge : (1 : ℚ) ≤ ((k + 1 : ℕ) : ℚ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  have hdiff :
      u ^ k * (((k + 1 : ℕ) : ℚ) * (Nat.factorial k : ℚ)) -
        (u ^ k * u) * (Nat.factorial k : ℚ) =
      u ^ k * (Nat.factorial k : ℚ) * (((k + 1 : ℕ) : ℚ) - u) := by
    ring
  have hnn : 0 ≤ u ^ k * (Nat.factorial k : ℚ) * (((k + 1 : ℕ) : ℚ) - u) :=
    mul_nonneg (mul_nonneg huk_nn (le_of_lt hfk_pos)) (by linarith)
  linarith

/-- Structural `m`-pair Leibniz lower sum `∑_{j=0}^{m-1} (u^{2j}/(2j)! - u^{2j+1}/(2j+1)!)`. -/
def expNegEvenSum (u : ℚ) : ℕ → ℚ
  | 0 => 0
  | m + 1 => expNegEvenSum u m + expNegPairTerm u m

theorem expNegEvenSum_pos {u : ℚ} (hu0 : 0 ≤ u) (hu_half : u ≤ 1 / 2) :
    ∀ {m : ℕ}, 0 < m → 0 < expNegEvenSum u m
  | 0, hm => absurd hm (lt_irrefl 0)
  | 1, _ => by
    simp only [expNegEvenSum, expNegPairTerm, zero_add, Nat.mul_zero,
      pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one]
    norm_num
    linarith
  | m + 2, _ => by
    unfold expNegEvenSum
    have hprev : 0 < expNegEvenSum u (m + 1) :=
      expNegEvenSum_pos hu0 hu_half (Nat.succ_pos m)
    have hlast : 0 ≤ expNegPairTerm u (m + 1) :=
      expNegPairTerm_nonneg hu0 (by linarith) (m + 1)
    linarith

/-- Base Leibniz bracket for `e^{-u}` when `0 ≤ u ≤ 1/2`. -/
def expNegSmallBox (m : ℕ) (u : ℚ) : RatInterval :=
  let m' := max m 1
  let u_clamped := min (max u 0) (1 / 2)
  let lo := expNegEvenSum u_clamped m'
  let rem := u_clamped ^ (2 * m') / (Nat.factorial (2 * m') : ℚ)
  ⟨lo, lo + rem⟩

theorem expNegSmallBox_posValid (m : ℕ) (u : ℚ) :
    (expNegSmallBox m u).PosValid := by
  unfold expNegSmallBox
  dsimp only
  set m' := max m 1
  set uc := min (max u 0) (1 / 2)
  have hm' : 0 < m' := lt_of_lt_of_le Nat.one_pos (le_max_right m 1)
  have huc0 : 0 ≤ uc := le_min (le_max_right u 0) (by norm_num)
  have huc_half : uc ≤ 1 / 2 := min_le_right _ _
  have hlo : 0 < expNegEvenSum uc m' := expNegEvenSum_pos huc0 huc_half hm'
  have hrem : 0 ≤ uc ^ (2 * m') / (Nat.factorial (2 * m') : ℚ) := by
    apply div_nonneg (pow_nonneg huc0 _)
    exact Nat.cast_nonneg _
  exact ⟨hlo, by linarith⟩

/-- **Certified Rational Exponential Kernel `expNegBox m xI`** enclosing `e^{-x}` for `xI > 0`:
halves `xI` into `[0, 1/2]`, applies `expNegSmallBox` monotonically (`lo` from `hi`, `hi` from
`lo`), and squares back `s` times. -/
def expNegBox (m : ℕ) (xI : RatInterval) : RatInterval :=
  let s := expHalvingShift (dyadicFuel xI.hi) xI.hi
  let scale : ℚ := 1 / ((2 : ℚ) ^ s)
  let u_lo := xI.lo * scale
  let u_hi := xI.hi * scale
  let box_at_hi := expNegSmallBox m u_hi
  let box_at_lo := expNegSmallBox m u_lo
  let baseBox : RatInterval := ⟨box_at_hi.lo, max box_at_lo.hi box_at_hi.lo⟩
  baseBox.iterPow2Pos (16 * m + 32) s

theorem expNegBox_posValid (m : ℕ) (xI : RatInterval) :
    (expNegBox m xI).PosValid := by
  unfold expNegBox
  dsimp only
  set s := expHalvingShift (dyadicFuel xI.hi) xI.hi
  set scale : ℚ := 1 / ((2 : ℚ) ^ s)
  have hhi := expNegSmallBox_posValid m (xI.hi * scale)
  have hbase :
      (RatInterval.mk (expNegSmallBox m (xI.hi * scale)).lo
        (max (expNegSmallBox m (xI.lo * scale)).hi
          (expNegSmallBox m (xI.hi * scale)).lo)).PosValid :=
    ⟨hhi.1, le_max_right _ _⟩
  exact hbase.iterPow2Pos (16 * m + 32) s

/-- Dyadic halving split `t = 2^e * u` with `u ∈ [1, 2)` for `t ≥ 1`. -/
def dyadicLogSplit : ℕ → ℚ → ℕ × ℚ
  | 0, t => (0, t)
  | fuel + 1, t =>
    if t < 2 then (0, t)
    else
      let sub := dyadicLogSplit fuel (t / 2)
      (sub.1 + 1, sub.2)

/-- Certified rational bracket for `ln u` on `u ∈ [1, 2]` via Cayley parameter
`z = (u - 1) / (u + 1) ∈ [0, 1/3]`. -/
def cayleyLogUnitBox (m : ℕ) (u : ℚ) : RatInterval :=
  let m' := max m 1
  let uc := min (max u 1) 2
  let z : ℚ := (uc - 1) / (uc + 1)
  let lo := cayleyLogSeries m' z
  -- Geometric tail for `0 ≤ z ≤ 1/3`: `2 ∑_{j ≥ m'} z^{2j+1}/(2j+1) ≤ (9/4) z^{2m'+1}/(2m'+1)`.
  let rem : ℚ := (9 / 4 : ℚ) * (z ^ (2 * m' + 1) / ((2 * m' + 1 : ℕ) : ℚ))
  ⟨lo, lo + rem⟩

theorem cayleyLogUnitBox_valid (m : ℕ) (u : ℚ) :
    (cayleyLogUnitBox m u).Valid ∧ 0 ≤ (cayleyLogUnitBox m u).lo := by
  unfold cayleyLogUnitBox
  dsimp only
  set m' := max m 1
  set uc := min (max u 1) 2
  have huc1 : 1 ≤ uc := le_min (le_max_right u 1) (by norm_num)
  have hz_nn : 0 ≤ (uc - 1) / (uc + 1) :=
    div_nonneg (by linarith) (by linarith)
  have hlo : 0 ≤ cayleyLogSeries m' ((uc - 1) / (uc + 1)) :=
    cayleyLogSeries_nonneg m' hz_nn
  have hrem :
      0 ≤ (9 / 4 : ℚ) * (((uc - 1) / (uc + 1)) ^ (2 * m' + 1) / ((2 * m' + 1 : ℕ) : ℚ)) := by
    positivity
  refine ⟨?_, hlo⟩
  unfold RatInterval.Valid
  dsimp only
  linarith

/-- Certified rational bracket for `ln t` (`t ≥ 1`). -/
def logRatBox (m : ℕ) (t : ℚ) : RatInterval :=
  let t' := max t 1
  let sp := dyadicLogSplit (dyadicFuel t') t'
  let ln2I := cayleyLogUnitBox m 2
  let lnuI := cayleyLogUnitBox m sp.2
  (ln2I.scale (sp.1 : ℚ)).add lnuI

theorem logRatBox_valid (m : ℕ) (t : ℚ) :
    (logRatBox m t).Valid ∧ 0 ≤ (logRatBox m t).lo := by
  unfold logRatBox
  dsimp only
  set t' := max t 1
  obtain ⟨hv2, hlo2⟩ := cayleyLogUnitBox_valid m 2
  obtain ⟨hvu, hlou⟩ := cayleyLogUnitBox_valid m (dyadicLogSplit (dyadicFuel t') t').2
  set e : ℚ := ((dyadicLogSplit (dyadicFuel t') t').1 : ℚ)
  have he : 0 ≤ e := Nat.cast_nonneg _
  refine ⟨(hv2.scale e).add hvu, ?_⟩
  unfold RatInterval.add RatInterval.scale
  rw [cond_pos he]
  dsimp only
  have hm : 0 ≤ e * (cayleyLogUnitBox m 2).lo := mul_nonneg he hlo2
  linarith

/-- Base scale interval `α_E = 2 π / √N` enclosed via `piBoxFast m` and `sqrtBox m`. -/
def baseScaleBox (spec : ModularCurveSpec) (m : ℕ) : RatInterval :=
  let twoPi := (piBoxFast m).scalePos 2
  let sqrtN := (RatInterval.point (spec.conductor : ℚ)).sqrtBox m
  twoPi.divPos sqrtN

theorem baseScaleBox_posValid (spec : ModularCurveSpec) (m : ℕ) :
    (baseScaleBox spec m).PosValid := by
  unfold baseScaleBox
  have h2pi := (piBoxFast_posValid m).scalePos (by norm_num : (0 : ℚ) < 2)
  have hN : (RatInterval.point (spec.conductor : ℚ)).PosValid :=
    ⟨Nat.cast_pos.mpr spec.hCond_pos, le_refl _⟩
  exact h2pi.divPos (hN.sqrtBox m)

/-! ### 3. Complete Rank-`0` Pre-Limit L-Value & BSD Quotient Engine -/

/-- Structural partial sum for `L(E, 1)` at arbitrary scale `λ > 0`:
`∑_{n=1}^{M} (a_n / n) * (e^{-n α / λ} + W_E * e^{-n α λ})`. -/
def lSeriesRank0Loop (E : WeierstrassModel) (wSign : ℚ)
    (alphaI : RatInterval) (lam : ℚ) (m : ℕ) : ℕ → RatInterval
  | 0 => RatInterval.point 0
  | n_pred + 1 =>
    let prev := lSeriesRank0Loop E wSign alphaI lam m n_pred
    let n : ℕ := n_pred + 1
    let an_val : ℤ := E.an n
    if an_val = 0 then
      prev
    else
      let coeff : ℚ := (an_val : ℚ) / (n : ℚ)
      let x_fwd := alphaI.scalePos ((n : ℚ) / lam)
      let x_dual := alphaI.scalePos ((n : ℚ) * lam)
      let w_fwd := expNegBox m x_fwd
      let w_dual := expNegBox m x_dual
      let combined := w_fwd.add (w_dual.scale wSign)
      prev.add (combined.scale coeff)

theorem lSeriesRank0Loop_valid (E : WeierstrassModel) (wSign : ℚ)
    (alphaI : RatInterval) (lam : ℚ) (m : ℕ) :
    ∀ (M : ℕ), (lSeriesRank0Loop E wSign alphaI lam m M).Valid
  | 0 => RatInterval.valid_point 0
  | n_pred + 1 => by
    unfold lSeriesRank0Loop
    dsimp only
    by_cases ha : E.an (n_pred + 1) = 0
    · rw [cond_pos ha]
      exact lSeriesRank0Loop_valid E wSign alphaI lam m n_pred
    · rw [cond_neg ha]
      exact (lSeriesRank0Loop_valid E wSign alphaI lam m n_pred).add
        ((((expNegBox_posValid m _).valid).add
          (((expNegBox_posValid m _).valid).scale wSign)).scale _)

/-- Rank-`0` Hasse-geometric truncation tail bound for `n > M`
(unconditionally sound via `e^{-s} ≤ 1 / (1 + s)` and `|a_n| / n ≤ d(n) / √n < 2`). -/
def hasseTailBoundRank0 (alphaI : RatInterval) (lam : ℚ) (M m : ℕ) : ℚ :=
  let lamMax : ℚ := max (max lam (1 / max lam (1 / 2 ^ 16))) 1
  let stepX : ℚ := max (alphaI.lo / lamMax) (1 / 2 ^ 40)
  let qHi : ℚ := (expNegBox m (RatInterval.point stepX)).hi
  let qSafe : ℚ := min qHi (1 / (1 + stepX))
  let denom : ℚ := 1 - qSafe
  let startExp : ℚ := (expNegBox m (RatInterval.point (((M + 1 : ℕ) : ℚ) * stepX))).hi
  4 * startExp / denom

theorem hasseTailBoundRank0_nonneg (alphaI : RatInterval) (lam : ℚ) (M m : ℕ) :
    0 ≤ hasseTailBoundRank0 alphaI lam M m := by
  unfold hasseTailBoundRank0
  dsimp only
  set lamMax : ℚ := max (max lam (1 / max lam (1 / 2 ^ 16))) 1
  set stepX : ℚ := max (alphaI.lo / lamMax) (1 / 2 ^ 40)
  have hs_pos : 0 < stepX := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have h1s : 0 < 1 + stepX := by linarith
  have hlt1 : 1 / (1 + stepX) < 1 := by
    rw [div_lt_one h1s]
    linarith
  have hmin : min (expNegBox m (RatInterval.point stepX)).hi (1 / (1 + stepX)) ≤
      1 / (1 + stepX) := min_le_right _ _
  have hden_pos :
      0 < 1 - min (expNegBox m (RatInterval.point stepX)).hi (1 / (1 + stepX)) := by
    linarith
  have hexp_pos :
      0 < (expNegBox m (RatInterval.point (((M + 1 : ℕ) : ℚ) * stepX))).hi :=
    (expNegBox_posValid m _).hi_pos
  positivity

/-- **Rank-`0` Asymmetric Scale-Probe Operator `lValueRank0ScaledBox spec B lam`**:
Evaluates `L_B(E, 1)` at scale `lam > 0` with cutoff `M = max B 1`. -/
def lValueRank0ScaledBox (spec : ModularCurveSpec) (B : ℕ) (lam : ℚ) : RatInterval :=
  let B' : ℕ := max B 1
  let lamSafe : ℚ := max lam (1 / 2 ^ 16)
  let mPrec : ℕ := posLog2 (max B 2) + 2
  let alphaI := baseScaleBox spec mPrec
  let wSign : ℚ := (spec.rootNumber : ℚ)
  let mainSum := lSeriesRank0Loop spec.curve wSign alphaI lamSafe mPrec B'
  let tailErr := hasseTailBoundRank0 alphaI lamSafe B' mPrec
  mainSum.padSymm tailErr

/-- **Canonical Symmetric Rank-`0` L-Value `lValueRank0Box spec B`** (`lam = 1`):
Returns `[0, 0]` identically when `W_E = -1` (odd analytic rank). -/
def lValueRank0Box (spec : ModularCurveSpec) (B : ℕ) : RatInterval :=
  if spec.rootNumber = -1 then
    RatInterval.point 0
  else
    lValueRank0ScaledBox spec B 1

theorem lValueRank0ScaledBox_valid (spec : ModularCurveSpec) (B : ℕ) (lam : ℚ) :
    (lValueRank0ScaledBox spec B lam).Valid := by
  unfold lValueRank0ScaledBox
  dsimp only
  exact (lSeriesRank0Loop_valid _ _ _ _ _ _).padSymm
    (hasseTailBoundRank0_nonneg _ _ _ _)

theorem lValueRank0Box_valid (spec : ModularCurveSpec) (B : ℕ) :
    (lValueRank0Box spec B).Valid := by
  unfold lValueRank0Box
  by_cases h : spec.rootNumber = -1
  · rw [cond_pos h]
    exact RatInterval.valid_point 0
  · rw [cond_neg h]
    exact lValueRank0ScaledBox_valid spec B 1

/-- Scale-invariance consistency gap for `L(E, 1)` across two scales `lam₁, lam₂ > 0`. -/
def scaleResonanceGapRank0 (spec : ModularCurveSpec) (B : ℕ) (lam₁ lam₂ : ℚ) : ℚ :=
  let I₁ := lValueRank0ScaledBox spec B lam₁
  let I₂ := lValueRank0ScaledBox spec B lam₂
  max 0 (max (I₁.lo - I₂.hi) (I₂.lo - I₁.hi))

theorem scaleResonanceGapRank0_nonneg (spec : ModularCurveSpec) (B : ℕ) (lam₁ lam₂ : ℚ) :
    0 ≤ scaleResonanceGapRank0 spec B lam₁ lam₂ :=
  le_max_left 0 _

/-- **Rank-`0` Rational BSD Quotient `bsdShaQuotientRank0Box`** enclosing `|Ш(E / ℚ)|`:
Evaluates `(#E(ℚ)_tors)² * L_B(E, 1) / (Ω_{E, B_per} * ∏ c_p)` purely in `ℚ`. -/
def bsdShaQuotientRank0Box (spec : ModularCurveSpec) (torsOrder : ℕ)
    (B_L B_per : ℕ) : RatInterval :=
  let numL := clampPos (1 / 2 ^ 32) (lValueRank0Box spec B_L)
  let torsSq : ℚ := ((max torsOrder 1 : ℕ) : ℚ) ^ 2
  let numBox := numL.scalePos torsSq
  let perBox := realPeriodBoxFast spec.curve B_per
  let tamVal : ℚ := (max spec.curve.tamagawaProduct 1 : ℚ)
  let denBox := perBox.scalePos tamVal
  numBox.divPos denBox

theorem bsdShaQuotientRank0Box_posValid (spec : ModularCurveSpec) (torsOrder : ℕ)
    (B_L B_per : ℕ) :
    (bsdShaQuotientRank0Box spec torsOrder B_L B_per).PosValid := by
  unfold bsdShaQuotientRank0Box
  dsimp only
  have hnumL := clampPos_posValid (by positivity : (0 : ℚ) < 1 / 2 ^ 32) (lValueRank0Box spec B_L)
  have htors : (0 : ℚ) < ((max torsOrder 1 : ℕ) : ℚ) ^ 2 := by
    have h1 : (0 : ℚ) < ((max torsOrder 1 : ℕ) : ℚ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.one_pos (le_max_right torsOrder 1))
    positivity
  have hper := realPeriodBoxFast_posValid spec.curve B_per
  have htam : (0 : ℚ) < (max spec.curve.tamagawaProduct 1 : ℚ) :=
    lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  exact (hnumL.scalePos htors).divPos (hper.scalePos htam)

/-! ### 4. Abstract Higher-Rank (`r ≥ 1`) Symmetric Interface (Open Kernel Design)

To avoid non-convergent uniform Riemann quadrature (`h → 1/4`), missing `ln λ` boundary terms at
`λ ≠ 1`, and invalid `x < 1` tail bounds for `E₁(x)` / `G₂(x)`, higher-rank weight kernels are
abstracted behind `HigherWeightOracle r` at the symmetric point `λ = 1`.
-/

/-- Abstract certified weight kernel & tail-bound oracle for `G_r(x)` at `λ = 1`
(`r = 1`: `E₁(x)`, `r = 2`: `∫₁^∞ e^{-xt} (ln t / t) dt`). -/
structure HigherWeightOracle (r : ℕ) where
  kernel : ℕ → RatInterval → RatInterval
  kernel_valid : ∀ B xI, (kernel B xI).Valid
  tailBound : RatInterval → ℕ → ℚ
  tailBound_nonneg : ∀ alphaI B, 0 ≤ tailBound alphaI B

/-- Symmetric (`λ = 1`) partial sum `2 * ∑_{n=1}^{M} (a_n / n) * G_r(n α)` for an oracle. -/
def lStarSymmLoop {r : ℕ} (oracle : HigherWeightOracle r) (E : WeierstrassModel)
    (alphaI : RatInterval) (B : ℕ) : ℕ → RatInterval
  | 0 => RatInterval.point 0
  | n_pred + 1 =>
    let prev := lStarSymmLoop oracle E alphaI B n_pred
    let n : ℕ := n_pred + 1
    let an_val : ℤ := E.an n
    if an_val = 0 then
      prev
    else
      let coeff : ℚ := (2 * an_val : ℚ) / (n : ℚ)
      let w := oracle.kernel B (alphaI.scalePos (n : ℚ))
      prev.add (w.scale coeff)

theorem lStarSymmLoop_valid {r : ℕ} (oracle : HigherWeightOracle r) (E : WeierstrassModel)
    (alphaI : RatInterval) (B : ℕ) :
    ∀ (M : ℕ), (lStarSymmLoop oracle E alphaI B M).Valid
  | 0 => RatInterval.valid_point 0
  | n_pred + 1 => by
    unfold lStarSymmLoop
    dsimp only
    by_cases ha : E.an (n_pred + 1) = 0
    · rw [cond_pos ha]
      exact lStarSymmLoop_valid oracle E alphaI B n_pred
    · rw [cond_neg ha]
      exact (lStarSymmLoop_valid oracle E alphaI B n_pred).add
        ((oracle.kernel_valid B _).scale _)

/-- **Symmetric Pre-Limit Leading Derivative Interface `lStarSymmBox`** (`λ = 1`):
Collapses identically to `[0, 0]` on parity mismatch `(-1)^r * W_E = -1`. -/
def lStarSymmBox {r : ℕ} (oracle : HigherWeightOracle r)
    (spec : ModularCurveSpec) (B : ℕ) : RatInterval :=
  let parity : ℤ := if r % 2 = 0 then 1 else -1
  if parity * spec.rootNumber = -1 then
    RatInterval.point 0
  else
    let B' : ℕ := max B 1
    let mPrec : ℕ := posLog2 (max B 2) + 2
    let alphaI := baseScaleBox spec mPrec
    let mainSum := lStarSymmLoop oracle spec.curve alphaI B' B'
    mainSum.padSymm (oracle.tailBound alphaI B')

theorem lStarSymmBox_valid {r : ℕ} (oracle : HigherWeightOracle r)
    (spec : ModularCurveSpec) (B : ℕ) :
    (lStarSymmBox oracle spec B).Valid := by
  unfold lStarSymmBox
  dsimp only
  by_cases h : (if r % 2 = 0 then (1 : ℤ) else -1) * spec.rootNumber = -1
  · rw [cond_pos h]
    exact RatInterval.valid_point 0
  · rw [cond_neg h]
    exact (lStarSymmLoop_valid oracle spec.curve _ _ _).padSymm
      (oracle.tailBound_nonneg _ _)

/-- **Exact Root-Number Parity Vanishing Theorem**:
Whenever `(-1)^r * W_E = -1`, `lStarSymmBox oracle spec B = [0, 0]` for every oracle and budget. -/
theorem lStarSymmBox_eq_zero_of_parity_mismatch {r : ℕ} (oracle : HigherWeightOracle r)
    (spec : ModularCurveSpec) (B : ℕ)
    (hmis : (if r % 2 = 0 then (1 : ℤ) else -1) * spec.rootNumber = -1) :
    lStarSymmBox oracle spec B = RatInterval.point 0 := by
  unfold lStarSymmBox
  dsimp only
  rw [cond_pos hmis]

/-- Parity-mismatch certificate on rank-`2` benchmark `389.a1`:
`L'(389.a1, 1)` vanishes identically at every budget for any `r = 1` weight oracle. -/
theorem spec389a1_first_deriv_zero (oracle : HigherWeightOracle 1) (B : ℕ) :
    lStarSymmBox oracle spec389a1 B = RatInterval.point 0 := by
  apply lStarSymmBox_eq_zero_of_parity_mismatch
  decide

/-- **Unified Higher-Rank BSD Quotient Interface `bsdShaQuotientBox`** enclosing `|Ш(E / ℚ)|`. -/
def bsdShaQuotientBox {r : ℕ} (oracle : HigherWeightOracle r)
    (spec : ModularCurveSpec) (gens : Fin r → WeierstrassModel.Point) (torsOrder : ℕ)
    (B_L B_per B_ht k_ht : ℕ) : RatInterval :=
  let numL := clampPos (1 / 2 ^ 32) (lStarSymmBox oracle spec B_L)
  let torsSq : ℚ := ((max torsOrder 1 : ℕ) : ℚ) ^ 2
  let numBox := numL.scalePos torsSq
  let perBox := realPeriodBoxFast spec.curve B_per
  let regVal : ℚ :=
    if r = 0 then 1
    else max (regulatorFast spec.curve B_ht k_ht gens) (1 / 2 ^ 32)
  let tamVal : ℚ := (max spec.curve.tamagawaProduct 1 : ℚ)
  let denBox := (perBox.scalePos regVal).scalePos tamVal
  numBox.divPos denBox

theorem bsdShaQuotientBox_posValid {r : ℕ} (oracle : HigherWeightOracle r)
    (spec : ModularCurveSpec) (gens : Fin r → WeierstrassModel.Point) (torsOrder : ℕ)
    (B_L B_per B_ht k_ht : ℕ) :
    (bsdShaQuotientBox oracle spec gens torsOrder B_L B_per B_ht k_ht).PosValid := by
  unfold bsdShaQuotientBox
  dsimp only
  have hnumL := clampPos_posValid (by positivity : (0 : ℚ) < 1 / 2 ^ 32)
    (lStarSymmBox oracle spec B_L)
  have htors : (0 : ℚ) < ((max torsOrder 1 : ℕ) : ℚ) ^ 2 := by
    have h1 : (0 : ℚ) < ((max torsOrder 1 : ℕ) : ℚ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.one_pos (le_max_right torsOrder 1))
    positivity
  have hper := realPeriodBoxFast_posValid spec.curve B_per
  have hreg : (0 : ℚ) <
      (if r = 0 then (1 : ℚ)
       else max (regulatorFast spec.curve B_ht k_ht gens) (1 / 2 ^ 32)) := by
    split
    · norm_num
    · exact lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have htam : (0 : ℚ) < (max spec.curve.tamagawaProduct 1 : ℚ) :=
    lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  exact (hnumL.scalePos htors).divPos ((hper.scalePos hreg).scalePos htam)

end Elliptic

end ConstructiveContinuum
