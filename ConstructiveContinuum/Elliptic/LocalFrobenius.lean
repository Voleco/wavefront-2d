/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Elliptic.WeierstrassModel
public import ConstructiveContinuum.Elliptic.RationalAGM
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Prime Scattering, Frobenius Traces, and Hasse Clifford Rotors (`LocalFrobenius`)

File path: `ConstructiveContinuum/Elliptic/LocalFrobenius.lean`

Purely constructive (`ℤ`/`ℚ`-valued, `Real`-free, `i`-free, `noncomputable`-free) local arithmetic
and Dirichlet series front-end for integral Weierstrass models:
1. **Modular Arithmetic & Reduction Classification (`ReductionType`, `reductionType`)**:
   Exact integer classification into good, split multiplicative, non-split multiplicative, and
   additive reduction via `(disc, c₄, -c₆ mod p)` and Euler's quadratic residue criterion.
2. **Fast `O(p log p)` Point Counting & Frobenius Traces (`countPointsFp`, `ap`, `an`, `anArray`)**:
   Counts `#E(𝔽_p)` (handling `p = 2` directly and odd primes via completed-square Legendre
   characters), defines `a_p = p + 1 - #E(𝔽_p)`, and generates multiplicative Dirichlet
   coefficients `a_n` via exact Hecke prime-power recursion.
3. **Local & Global Tamagawa Numbers (`intValuation`, `tamagawaLocal`, `tamagawaProduct`)**:
   Implements exact `p`-adic valuation `v_p(Δ)` and Kodaira `I_m` Tamagawa invariants `c_p`,
   certifying `c₁₁(11.a1) = 5` and `∏ c_p = 1` on `571.a1`, `37.a1`, and `389.a1`.
4. **`i`-Free Hasse--Clifford Toroidal Rotors (`IsHasseBounded`, `frobMatrix`, `hasseRotorBox`)**:
   Represents local Frobenius evolution as a `2 × 2` `i`-free matrix over `ℚ` with exact
   determinant `p` and trace `a_p`, enclosing the normalized eigenvalue on the unit Clifford
   equator `X² + Y² = 1` via radical-free Heron brackets whenever `a_p² ≤ 4p`.
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Elliptic

/-! ### 1. Fast Modular Exponentiation, `p`-adic Valuation, and Quadratic Character -/

/-- Structural binary modular exponentiation `a ^ e mod m` in `ℕ` (`O(log e)` operations). -/
def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | fuel + 1, a, e, m, acc =>
    if e = 0 then acc
    else
      let acc' := if e % 2 = 1 then (acc * a) % m else acc
      powModAux fuel ((a * a) % m) (e / 2) m acc'

/-- Compute `a ^ e mod m` for `m ≥ 2` (`0` when `m ≤ 1`). -/
def powMod (a e m : ℕ) : ℕ :=
  if m ≤ 1 then 0 else powModAux e (a % m) e m 1

/-- Canonical non-negative residue of `z : ℤ` modulo `p : ℕ` (`p > 0`) in `[0, p)`. -/
def zmodNat (z : ℤ) (p : ℕ) : ℕ :=
  (z.emod (p : ℤ)).toNat

/-- Discrete Legendre character `(z / p) ∈ {-1, 0, 1}` for odd prime `p` via Euler's criterion
`z^{(p - 1)/2} mod p`. -/
def legendreSym (z : ℤ) (p : ℕ) : ℤ :=
  let r := zmodNat z p
  if r = 0 then 0
  else
    let e := powMod r ((p - 1) / 2) p
    if e = 1 then 1 else -1

/-- Number of solutions `y ∈ [0, p)` to `(2y + ℓ)² ≡ d (mod p)` for odd `p`,
which equals `1 + (d / p) ∈ {0, 1, 2}`. -/
def quadSolCountOdd (d : ℤ) (p : ℕ) : ℕ :=
  (1 + legendreSym d p).toNat

/-- Structural fuel-driven helper for exact `p`-adic integer valuation `v_p(|z|)`. -/
def natValuationAux (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n =>
    if n % p = 0 then 1 + natValuationAux p fuel (n / p) else 0

/-- Exact `p`-adic valuation `v_p(z) : ℕ` for `p ≥ 2` and non-zero `z : ℤ` (`0` if `z = 0`). -/
def intValuation (p : ℕ) (z : ℤ) : ℕ :=
  if p < 2 ∨ z = 0 then 0
  else natValuationAux p z.natAbs z.natAbs

/-- Strip all factors of `p` from `n : ℕ`, returning `(exponent k, cofactor m)`
such that `n = p^k * m` and `p ∤ m` (for `p ≥ 2, n ≥ 1`). -/
def splitPrimePowerAux (p : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, n, k => (k, n)
  | fuel + 1, n, k =>
    if n % p = 0 then splitPrimePowerAux p fuel (n / p) (k + 1)
    else (k, n)

def splitPrimePower (p n : ℕ) : ℕ × ℕ :=
  if p < 2 ∨ n = 0 then (0, n)
  else splitPrimePowerAux p n n 0

theorem splitPrimePowerAux_dvd_and_lt {p : ℕ} (hp : 2 ≤ p) :
    ∀ (fuel m k : ℕ), 0 < m →
      let res := splitPrimePowerAux p fuel m k
      0 < res.2 ∧ res.2 ≤ m
  | 0, m, _, hm => ⟨hm, le_refl m⟩
  | fuel + 1, m, k, hm => by
    unfold splitPrimePowerAux
    split
    · next hmod =>
      have hdvd : p ∣ m := Nat.dvd_of_mod_eq_zero hmod
      have hmul : p * (m / p) = m := Nat.mul_div_cancel' hdvd
      have hq_pos : 0 < m / p := by
        rcases Nat.eq_zero_or_pos (m / p) with h0 | hpos
        · rw [h0, Nat.mul_zero] at hmul; omega
        · exact hpos
      have hq_le : m / p ≤ m := Nat.div_le_self m p
      obtain ⟨h1, h2⟩ := splitPrimePowerAux_dvd_and_lt hp fuel (m / p) (k + 1) hq_pos
      exact ⟨h1, le_trans h2 hq_le⟩
    · exact ⟨hm, le_refl m⟩

/-- Structural smallest prime factor search (`fuel`-driven so kernel `decide` reduces cleanly). -/
def minFacAux (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => n
  | fuel + 1, d =>
    if d * d > n then n
    else if n % d = 0 then d
    else minFacAux n fuel (d + 1)

def minFacFast (n : ℕ) : ℕ :=
  if n < 2 then n else minFacAux n n 2

/-! ### 2. Reduction Classification (`ReductionType`) at Prime Fibers -/

/-- Local reduction type of an integral Weierstrass model at a prime `p`. -/
inductive ReductionType : Type where
  | good : ReductionType
  | splitMultiplicative : ReductionType
  | nonSplitMultiplicative : ReductionType
  | additive : ReductionType
  deriving DecidableEq, Repr

namespace WeierstrassModel

/-- Count solutions `y ∈ {0, 1}` to `y² + a₁ x y + a₃ y ≡ x³ + a₂ x² + a₄ x + a₆ (mod 2)`. -/
def countYMod2 (E : WeierstrassModel) (x : ℕ) : ℕ :=
  let evalAt (y : ℕ) : ℕ :=
    let lhs : ℤ := (y : ℤ) ^ 2 + E.a₁ * (x : ℤ) * (y : ℤ) + E.a₃ * (y : ℤ)
    let rhs : ℤ := (x : ℤ) ^ 3 + E.a₂ * (x : ℤ) ^ 2 + E.a₄ * (x : ℤ) + E.a₆
    if zmodNat (lhs - rhs) 2 = 0 then 1 else 0
  evalAt 0 + evalAt 1

/-- Check tangent rationality at the singular node over `𝔽₂` when `2 ∣ Δ` and `2 ∤ c₄`. -/
def isSplitNodeMod2 (E : WeierstrassModel) : Bool :=
  let checkAt (x₀ y₀ : ℤ) : Bool :=
    let onC := zmodNat ((y₀ ^ 2 + E.a₁ * x₀ * y₀ + E.a₃ * y₀) -
      (x₀ ^ 3 + E.a₂ * x₀ ^ 2 + E.a₄ * x₀ + E.a₆)) 2 == 0
    let dx := zmodNat (E.a₁ * y₀ - (3 * x₀ ^ 2 + 2 * E.a₂ * x₀ + E.a₄)) 2 == 0
    let dy := zmodNat (2 * y₀ + E.a₁ * x₀ + E.a₃) 2 == 0
    onC && dx && dy && (zmodNat (3 * x₀ + E.a₂) 2 == 0)
  checkAt 0 0 || checkAt 0 1 || checkAt 1 0 || checkAt 1 1

/-- **Exact Local Reduction Classifier** `E.reductionType p` (assuming `E` is minimal at `p`):
- `p ∤ Δ`: `.good`
- `p ∣ Δ` and `p ∤ c₄`: multiplicative (`.splitMultiplicative` iff `-c₆` is a non-zero square
  mod `p` for odd `p`, or split tangent cone at `p = 2`)
- `p ∣ Δ` and `p ∣ c₄`: `.additive`. -/
def reductionType (E : WeierstrassModel) (p : ℕ) : ReductionType :=
  if zmodNat E.disc p ≠ 0 then
    .good
  else if zmodNat E.c₄ p = 0 then
    .additive
  else if p = 2 then
    if E.isSplitNodeMod2 then .splitMultiplicative else .nonSplitMultiplicative
  else
    if legendreSym (-E.c₆) p = 1 then .splitMultiplicative else .nonSplitMultiplicative

/-- Dirichlet Euler-factor sign `ε_p(E) ∈ {0, 1}` (`1` for good reduction, `0` for bad). -/
def eulerNebentypus (E : WeierstrassModel) (p : ℕ) : ℤ :=
  if zmodNat E.disc p ≠ 0 then 1 else 0

/-! ### 3. Fast `O(p log p)` Point Counting, Frobenius Trace `ap`, and Hecke Series `an` -/

/-- Structural accumulator summing affine `𝔽_p`-solutions across `x ∈ [0, k)`. -/
def sumAffineSolutionsOdd (E : WeierstrassModel) (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let x : ℤ := (k : ℤ)
    let discY : ℤ := 4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆
    sumAffineSolutionsOdd E p k + quadSolCountOdd discY p

/-- Total projective point count `#E(𝔽_p)` (including `inf = (1 : 1 : 0)`):
exact for all primes `p ≥ 2` (both `p = 2` and odd primes `p ≥ 3`). -/
def countPointsFp (E : WeierstrassModel) (p : ℕ) : ℕ :=
  if p < 2 then 0
  else if p = 2 then
    1 + E.countYMod2 0 + E.countYMod2 1
  else
    1 + E.sumAffineSolutionsOdd p p

/-- **Local Frobenius Trace `E.ap p : ℤ`**:
Defined uniformly on a minimal model by `a_p = p + 1 - #E(𝔽_p)`.
At good primes this is the trace of Frobenius; at bad minimal primes it automatically evaluates
to `+1` (split multiplicative), `-1` (non-split multiplicative), or `0` (additive). -/
def ap (E : WeierstrassModel) (p : ℕ) : ℤ :=
  if p < 2 then 0
  else (p : ℤ) + 1 - (E.countPointsFp p : ℤ)

/-- Structural prime-power Hecke recursion computing `(a_{p^{k-1}}, a_{p^k})` for `k ≥ 1`:
`a_{p^{j+1}} = a_p * a_{p^j} - ε_p * p * a_{p^{j-1}}`. -/
def apPowerPair (E : WeierstrassModel) (p : ℕ) : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | 1 => (1, E.ap p)
  | k + 2 =>
    let prev := E.apPowerPair p (k + 1)
    let nextVal := E.ap p * prev.2 - E.eulerNebentypus p * (p : ℤ) * prev.1
    (prev.2, nextVal)

/-- Exact prime-power Dirichlet coefficient `a_{p^k}(E) ∈ ℤ`. -/
def apPower (E : WeierstrassModel) (p k : ℕ) : ℤ :=
  (E.apPowerPair p k).2

@[simp] theorem apPower_zero (E : WeierstrassModel) (p : ℕ) : E.apPower p 0 = 1 := rfl
@[simp] theorem apPower_one (E : WeierstrassModel) (p : ℕ) : E.apPower p 1 = E.ap p := rfl

theorem apPower_succ_succ (E : WeierstrassModel) (p k : ℕ) :
    E.apPower p (k + 2) =
      E.ap p * E.apPower p (k + 1) - E.eulerNebentypus p * (p : ℤ) * E.apPower p k := by
  cases k <;> rfl

/-- Structural fuel-driven multiplicative Dirichlet coefficient `a_n(E)`. -/
def anAux (E : WeierstrassModel) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | fuel + 1, n =>
    if n = 0 then 0
    else if n = 1 then 1
    else
      let p := minFacFast n
      let sp := splitPrimePower p (n / p)
      E.apPower p (sp.1 + 1) * E.anAux fuel sp.2

/-- **Multiplicative Dirichlet Coefficient `E.an n : ℤ`** (`a_0 = 0, a_1 = 1`):
Factors `n = p^k * m` (`p = minFacFast n`, `p ∤ m`) structurally so kernel `decide` reduces. -/
def an (E : WeierstrassModel) (n : ℕ) : ℤ :=
  E.anAux n n

@[simp] theorem an_zero (E : WeierstrassModel) : E.an 0 = 0 := rfl
@[simp] theorem an_one (E : WeierstrassModel) : E.an 1 = 1 := rfl

/-- High-speed array builder returning `#[a_0, a_1, ..., a_B]` for scans and demos. -/
def anArray (E : WeierstrassModel) (B : ℕ) : Array ℤ := Id.run do
  let mut arr : Array ℤ := Array.mkEmpty (B + 1)
  for n in [0 : B + 1] do
    arr := arr.push (E.an n)
  return arr

/-! ### 4. Local and Global Tamagawa Numbers (`tamagawaLocal`, `tamagawaProduct`) -/

/-- **Local Tamagawa Number `c_p(E) ∈ ℕ`** for an integral model minimal at `p`
(exact across all good primes and all semistable Kodaira `I_m` multiplicative primes). -/
def tamagawaLocal (E : WeierstrassModel) (p : ℕ) : ℕ :=
  match E.reductionType p with
  | .good => 1
  | .splitMultiplicative => max (intValuation p E.disc) 1
  | .nonSplitMultiplicative =>
    if intValuation p E.disc % 2 = 0 then 2 else 1
  | .additive => 1

theorem tamagawaLocal_pos (E : WeierstrassModel) (p : ℕ) : 0 < E.tamagawaLocal p := by
  unfold tamagawaLocal
  split
  · exact Nat.one_pos
  · exact lt_of_lt_of_le Nat.one_pos (le_max_right _ _)
  · split <;> omega
  · exact Nat.one_pos

/-- Structural fuel-driven distinct prime factor extraction. -/
def primeFactorsAux : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, n =>
    if n < 2 then []
    else
      let p := minFacFast n
      let m := (splitPrimePower p (n / p)).2
      p :: primeFactorsAux fuel m

/-- Extract distinct prime factors of a positive natural number `n`. -/
def primeFactorsList (n : ℕ) : List ℕ :=
  primeFactorsAux n n

/-- **Global Tamagawa Product `∏_{p ∣ Δ} c_p(E) ∈ ℕ`** over all bad primes dividing `|Δ|`. -/
def tamagawaProduct (E : WeierstrassModel) : ℕ :=
  (primeFactorsList E.disc.natAbs).foldl (fun acc p => acc * E.tamagawaLocal p) 1

end WeierstrassModel

/-! ### 5. `i`-Free Hasse--Clifford Toroidal Rotors & Norm Conservation -/

/-- **Hasse Bound Predicate**: At a prime `p`, the Frobenius trace `a_p` lies inside the
toroidal stability band `a_p² ≤ 4 p` (strictly elliptic when `a_p² < 4 p`). -/
def IsHasseBounded (E : WeierstrassModel) (p : ℕ) : Prop :=
  (E.ap p) ^ 2 ≤ 4 * (p : ℤ)

instance (E : WeierstrassModel) (p : ℕ) : Decidable (IsHasseBounded E p) :=
  inferInstanceAs (Decidable ((E.ap p) ^ 2 ≤ 4 * (p : ℤ)))

/-- Hasse discriminant deficit `Δ_p(E) = 4 p - a_p² ∈ ℤ` (`≥ 0` iff Hasse-bounded). -/
def hasseDeficit (E : WeierstrassModel) (p : ℕ) : ℤ :=
  4 * (p : ℤ) - (E.ap p) ^ 2

/-- **`i`-Free Companion Frobenius Matrix** `M_p(E) = [[0, -p], [1, a_p]]` acting on `ℚ²`:
encodes `Frob_p² - a_p Frob_p + p = 0` without `i` or `√p`. -/
def frobMatrix (E : WeierstrassModel) (p : ℕ) : (Fin 2 → Fin 2 → ℚ) :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => 0
    | 0, 1 => -(p : ℚ)
    | 1, 0 => 1
    | _, _ => (E.ap p : ℚ)

/-- Exact trace of `frobMatrix E p` equals `a_p`. -/
theorem frobMatrix_trace (E : WeierstrassModel) (p : ℕ) :
    frobMatrix E p 0 0 + frobMatrix E p 1 1 = (E.ap p : ℚ) := by
  unfold frobMatrix
  simp

/-- Exact determinant of `frobMatrix E p` equals `p`. -/
theorem frobMatrix_det (E : WeierstrassModel) (p : ℕ) :
    frobMatrix E p 0 0 * frobMatrix E p 1 1 - frobMatrix E p 0 1 * frobMatrix E p 1 0 =
      (p : ℚ) := by
  unfold frobMatrix
  simp

/-- **Exact Rational Double-Angle Hasse Norm Identity**:
Without extracting `√p`, the squared normalized Frobenius phase `(X₂, Y₂)` with
`X₂ = (a_p² - 2p) / (2p)` and `Y₂_sq = a_p² (4p - a_p²) / (4p²)` lies identically on the
unit Clifford equator `X₂² + Y₂_sq = 1` in `ℚ`. -/
theorem hasse_double_angle_unit_norm (E : WeierstrassModel) {p : ℕ} (hp : 0 < p) :
    let pq : ℚ := (p : ℚ)
    let aq : ℚ := (E.ap p : ℚ)
    let X₂ : ℚ := (aq ^ 2 - 2 * pq) / (2 * pq)
    let Y₂_sq : ℚ := aq ^ 2 * (4 * pq - aq ^ 2) / (4 * pq ^ 2)
    X₂ ^ 2 + Y₂_sq = 1 := by
  intro pq aq X₂ Y₂_sq
  have hp0 : pq ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hp)
  dsimp only [X₂, Y₂_sq]
  field_simp [hp0]
  ring

/-- **Radical-Free Interval Clifford Rotor `(cosBox θ_p, sinBox θ_p)`**:
For a strictly elliptic Hasse prime (`4p - a_p² > 0`), encloses the normalized Frobenius
eigenvalue `(a_p / (2√p), √(4p - a_p²) / (2√p))` on the unit Clifford circle `S¹ ⊂ ℚ²`
using `m`-step Heron square roots. -/
def hasseRotorBox (E : WeierstrassModel) (p m : ℕ) : RatInterval × RatInterval :=
  let pBox := (RatInterval.point (max (p : ℚ) 1)).sqrtBox m
  let twoSqrtP := pBox.scalePos 2
  let cosBox : RatInterval :=
    if 0 ≤ E.ap p then
      ⟨(E.ap p : ℚ) / twoSqrtP.hi, (E.ap p : ℚ) / twoSqrtP.lo⟩
    else
      ⟨(E.ap p : ℚ) / twoSqrtP.lo, (E.ap p : ℚ) / twoSqrtP.hi⟩
  let defQ : ℚ := max (hasseDeficit E p : ℚ) (1 / 2 ^ (4 * m + 16))
  let sinBox : RatInterval := ((RatInterval.point defQ).sqrtBox m).divPos twoSqrtP
  (cosBox, sinBox)

theorem hasseRotorBox_valid (E : WeierstrassModel) {p : ℕ} (hp : 0 < p) (m : ℕ) :
    (hasseRotorBox E p m).1.Valid ∧ (hasseRotorBox E p m).2.PosValid := by
  unfold hasseRotorBox
  dsimp only
  have hp1 : max (p : ℚ) 1 = (p : ℚ) := max_eq_left (by exact_mod_cast hp)
  have hp_pos : (RatInterval.point (max (p : ℚ) 1)).PosValid := by
    rw [hp1]
    exact ⟨Nat.cast_pos.mpr hp, le_refl _⟩
  have h2sp : (((RatInterval.point (max (p : ℚ) 1)).sqrtBox m).scalePos 2).PosValid :=
    (hp_pos.sqrtBox m).scalePos (by norm_num)
  refine ⟨?_, ?_⟩
  · split
    · next hnn =>
      unfold RatInterval.Valid
      have hnn_q : (0 : ℚ) ≤ (E.ap p : ℚ) := by exact_mod_cast hnn
      exact div_le_div_of_nonneg_left hnn_q h2sp.1 h2sp.2
    · next hneg =>
      unfold RatInterval.Valid
      have hle_q : (E.ap p : ℚ) ≤ 0 := by
        have hlt : E.ap p < 0 := lt_of_not_ge hneg
        exact_mod_cast le_of_lt hlt
      have hpos_neg : (0 : ℚ) ≤ -(E.ap p : ℚ) := by linarith
      have hdiv := div_le_div_of_nonneg_left hpos_neg h2sp.1 h2sp.2
      dsimp only
      rw [neg_div, neg_div] at hdiv
      linarith
  · have hdef_pos : (0 : ℚ) < max (hasseDeficit E p : ℚ) (1 / 2 ^ (4 * m + 16)) :=
      lt_of_lt_of_le (by positivity) (le_max_right _ _)
    have hdef_valid :
        (RatInterval.point (max (hasseDeficit E p : ℚ) (1 / 2 ^ (4 * m + 16)))).PosValid :=
      ⟨hdef_pos, le_refl _⟩
    exact (hdef_valid.sqrtBox m).divPos h2sp

/-! ### 6. Machine-Checked Benchmark Certificates (`11.a1`, `571.a1`, `37.a1`, `389.a1`) -/

/-! #### 6.1 Reduction Types & Bad-Prime Traces -/

theorem curve11a1_red11 :
    curve11a1.reductionType 11 = .splitMultiplicative ∧ curve11a1.ap 11 = 1 := by
  decide

set_option maxRecDepth 4096 in
theorem curve571a1_red571 :
    curve571a1.reductionType 571 = .splitMultiplicative ∧ curve571a1.ap 571 = 1 := by
  decide

theorem curve37a1_red37 :
    curve37a1.reductionType 37 = .nonSplitMultiplicative ∧ curve37a1.ap 37 = -1 := by
  decide

set_option maxRecDepth 4096 in
theorem curve389a1_red389 :
    curve389a1.reductionType 389 = .splitMultiplicative ∧ curve389a1.ap 389 = 1 := by
  decide

/-! #### 6.2 Exact Global Tamagawa Products Matching LMFDB -/

/-- `11.a1` has `Δ = -11^5` with split multiplicative reduction at `11`, so `∏ c_p = c₁₁ = 5`. -/
theorem curve11a1_tamagawa : curve11a1.tamagawaProduct = 5 := by decide

/-- `571.a1` (`|Ш| = 4`), `37.a1` (`r = 1`), and `389.a1` (`r = 2`) all have prime discriminant
`v_N(Δ) = 1`, so `∏ c_p = 1`. -/
theorem curve571a1_tamagawa : curve571a1.tamagawaProduct = 1 := by decide
theorem curve37a1_tamagawa : curve37a1.tamagawaProduct = 1 := by decide
theorem curve389a1_tamagawa : curve389a1.tamagawaProduct = 1 := by decide

/-! #### 6.3 Rank-`2` Benchmark `389.a1` Small-Prime Frobenius Spectrum & Hasse Bounds -/

/-- Exact LMFDB Frobenius traces `a_p(389.a1)` for `p = 2, 3, 5, 7, 11`:
deeply negative traces (`-2, -2, -3, -5, -4`) reflect Birch--Swinnerton-Dyer excess of rational
points (`#E(𝔽_p) = p + 1 - a_p` systematically larger than `p + 1` for rank `r = 2`). -/
theorem curve389a1_ap_first5 :
    [curve389a1.ap 2, curve389a1.ap 3, curve389a1.ap 5,
     curve389a1.ap 7, curve389a1.ap 11] = [-2, -2, -3, -5, -4] := by
  decide

theorem curve389a1_hasse_first5 :
    IsHasseBounded curve389a1 2 ∧ IsHasseBounded curve389a1 3 ∧
    IsHasseBounded curve389a1 5 ∧ IsHasseBounded curve389a1 7 ∧
    IsHasseBounded curve389a1 11 := by
  decide

/-- Exact Hecke prime-power verification on `389.a1`:
`a_4 = a_2² - 2 = 2`, `a_6 = a_2 * a_3 = 4`, `a_8 = 0`, `a_9 = a_3² - 3 = 1`. -/
theorem curve389a1_an_prefix :
    [curve389a1.an 1, curve389a1.an 2, curve389a1.an 3, curve389a1.an 4,
     curve389a1.an 5, curve389a1.an 6, curve389a1.an 7, curve389a1.an 8,
     curve389a1.an 9, curve389a1.an 10] =
    [1, -2, -2, 2, -3, 4, -5, 0, 1, 6] := by
  decide

end Elliptic

end ConstructiveContinuum
