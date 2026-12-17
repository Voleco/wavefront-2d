/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Elliptic.ModularSymbols

/-!
# Euclidean Continued-Fraction Modular Symbols and Mazur--Tate Moments (`MazurTateMoments`)

File path: `ConstructiveContinuum/Elliptic/MazurTateMoments.lean`

100% structural, pure-integer (`ℤ`/`ℕ`-valued, `Real`-free, interval-free, `sorry`-free)
evaluator for Manin modular symbols `{i∞, a / m}` and Mazur--Tate group-ring moments:
1. **Euclidean Continued-Fraction Evaluator (`evalModSymWithTrees`, `evalModSym`)**:
   Evaluates `ψ({i∞, a / m}) ∈ ℤ` in `O(log m · log N)` kernel steps using `FastTree` lookups.
2. **Structural Primitive Root Finder (`isPrimitiveRoot`, `primitiveRoot`)**:
   Finds the smallest generator `g` of `(ℤ / pℤ)^×` for odd prime `p`.
3. **Canonical Augmentation-Filtration Moments (`canonicalMoments`)**:
   Computes `(M₀, M₁ mod (p - 1), M̃₂ mod (p - 1))` of the Mazur--Tate element
   `θ_p(E) = ∑_{a=1}^{p-1} ψ({i∞, a/p}) [a] ∈ ℤ[(ℤ / pℤ)^×]` across `I⁰, I¹/I², I²/I³`.
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Elliptic

/-! ### 1. Pure-Integer Euclidean Continued-Fraction Modular Symbol Evaluator -/

/-- `O(log N)` projective normalization `(c : d) ∈ ℙ¹(𝔽_N)` using a prebuilt `invTree`. -/
def mkP1Fast (N : ℕ) (invTree : ℕ × FastTree ℕ) (c d : ℤ) : ℕ :=
  if N = 0 then 0
  else
    let cm := zmodNat c N
    if cm = 0 then N
    else
      let dm := zmodNat d N
      (dm * invTree.2.get invTree.1 cm) % N

/-- Structural Euclidean continued-fraction accumulator evaluating `ψ({i∞, ra / rm})`.
Because `rem = ra mod rm < rm` at every step, `fuel = rm + 1` always reaches `rm = 0`. -/
def evalModSymLoop (N : ℕ) (invTree : ℕ × FastTree ℕ) (psiTree : ℕ × FastTree ℤ) :
    ℕ → ℤ → ℕ → ℤ → ℤ → Bool → ℤ → ℤ
  | 0, _, _, _, _, _, total => total
  | fuel + 1, ra, rm, q_p2, q_p1, isEven, total =>
    if rm = 0 then total
    else
      let rmZ : ℤ := (rm : ℤ)
      let q : ℤ := ra.ediv rmZ
      let rem : ℕ := (ra.emod rmZ).toNat
      let qc : ℤ := q * q_p1 + q_p2
      let cCoord : ℤ := if isEven then -qc else qc
      let idx : ℕ := mkP1Fast N invTree cCoord q_p1
      let total' : ℤ := total + psiTree.2.get psiTree.1 idx
      evalModSymLoop N invTree psiTree fuel rmZ rem q_p1 qc (!isEven) total'

/-- Evaluate `ψ({i∞, a / m}) ∈ ℤ` using prebuilt `(invTree, psiTree)` (`0` when `m = 0`). -/
def evalModSymWithTrees (N : ℕ) (invTree : ℕ × FastTree ℕ) (psiTree : ℕ × FastTree ℤ)
    (a : ℤ) (m : ℕ) : ℤ :=
  if m = 0 then 0
  else
    let g : ℕ := Nat.gcd a.natAbs m
    let a' : ℤ := a.tdiv (g : ℤ)
    let m' : ℕ := m / g
    evalModSymLoop N invTree psiTree (m' + 1) a' m' 1 0 true 0

/-- Standalone evaluator `evalModSym N arr a m = ψ({i∞, a / m}) ∈ ℤ`. -/
def evalModSym (N : ℕ) (arr : Array ℤ) (a : ℤ) (m : ℕ) : ℤ :=
  evalModSymWithTrees N (mkInvTree N) (FastTree.ofList 0 arr.toList) a m

@[simp]
theorem evalModSymWithTrees_zero_den (N : ℕ) (invTree : ℕ × FastTree ℕ)
    (psiTree : ℕ × FastTree ℤ) (a : ℤ) :
    evalModSymWithTrees N invTree psiTree a 0 = 0 := rfl

@[simp]
theorem evalModSym_zero_den (N : ℕ) (arr : Array ℤ) (a : ℤ) :
    evalModSym N arr a 0 = 0 := rfl

/-! ### 2. Structural Primitive Root Finder Modulo Prime `p` -/

/-- Structural multiplicative-order test: returns `true` iff `g` hits `1 mod p` for the
first time after exactly `p - 1` steps (`rem = p - 2` steps starting from `g mod p`). -/
def hasOrderLoop (g p : ℕ) : ℕ → ℕ → Bool
  | 0, cur => cur == 1
  | rem + 1, cur =>
    if cur == 1 then false
    else hasOrderLoop g p rem ((cur * g) % p)

/-- Decidable test whether `g` is a primitive root modulo prime `p`. -/
def isPrimitiveRoot (g p : ℕ) : Bool :=
  if p ≤ 2 then g == 1
  else hasOrderLoop g p (p - 2) (g % p)

def findPrimitiveRootAux (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel + 1, g =>
    if isPrimitiveRoot g p then g
    else findPrimitiveRootAux p fuel (g + 1)

/-- Smallest primitive root `g ∈ [2, p)` modulo odd prime `p` (`1` for `p ≤ 2`). -/
def primitiveRoot (p : ℕ) : ℕ :=
  if p ≤ 2 then 1 else findPrimitiveRootAux p p 2

/-! ### 3. Canonical Mazur--Tate Moments `(M₀, M₁, M̃₂)` on `ℤ[(ℤ / pℤ)^×]` -/

/-- Canonical augmentation-filtration moments of `θ_p(E) ∈ ℤ[(ℤ / pℤ)^×]`:
- `m0 = ∑_{a=1}^{p-1} ψ(a/p) ∈ ℤ` (`I⁰ / I¹`);
- `m1 = (∑ k · ψ(g^k/p)) mod (p - 1)` (`I¹ / I²`);
- `m2Tilde = (∑ C(k, 2) · ψ(g^k/p) - q₁ · C(p - 1, 2)) mod (p - 1)` (`I² / I³`). -/
structure MazurTateMoments where
  m0 : ℤ
  m1 : ℤ
  m2Tilde : ℤ
  deriving DecidableEq, Repr

/-- Structural accumulation loop stepping `a = g^k mod p` across `k = 0, 1, ..., p - 2`. -/
def canonicalMomentsLoop (N : ℕ) (invTree : ℕ × FastTree ℕ) (psiTree : ℕ × FastTree ℤ)
    (p g : ℕ) : ℕ → ℕ → ℕ → ℤ → ℤ → ℤ → (ℤ × ℤ × ℤ)
  | 0, _, _, m0, m1, m2 => (m0, m1, m2)
  | rem + 1, k, a, m0, m1, m2 =>
    let val : ℤ := evalModSymWithTrees N invTree psiTree (a : ℤ) p
    let kZ : ℤ := (k : ℤ)
    let binomK : ℤ := ((k * (k - 1) / 2 : ℕ) : ℤ)
    let aNext : ℕ := (a * g) % p
    canonicalMomentsLoop N invTree psiTree p g rem (k + 1) aNext
      (m0 + val) (m1 + kZ * val) (m2 + binomK * val)

/-- Compute canonical Mazur--Tate moments `(M₀, M₁, M̃₂)` using prebuilt `(invTree, psiTree)`. -/
def canonicalMomentsWithTrees (N : ℕ) (invTree : ℕ × FastTree ℕ) (psiTree : ℕ × FastTree ℤ)
    (p : ℕ) : MazurTateMoments :=
  if p < 3 then ⟨0, 0, 0⟩
  else
    let g : ℕ := primitiveRoot p
    let res := canonicalMomentsLoop N invTree psiTree p g (p - 1) 0 1 0 0 0
    let M0 : ℤ := res.1
    let M1 : ℤ := res.2.1
    let M2 : ℤ := res.2.2
    let d : ℤ := ((p - 1 : ℕ) : ℤ)
    let m1Mod : ℤ := M1.emod d
    let q1 : ℤ := M1.ediv d
    let binomP1 : ℤ := (((p - 1) * (p - 2) / 2 : ℕ) : ℤ)
    let m2Tilde : ℤ := (M2 - q1 * binomP1).emod d
    ⟨M0, m1Mod, m2Tilde⟩

/-- Standalone Mazur--Tate moment evaluator `canonicalMoments N arr p`. -/
def canonicalMoments (N : ℕ) (arr : Array ℤ) (p : ℕ) : MazurTateMoments :=
  canonicalMomentsWithTrees N (mkInvTree N) (FastTree.ofList 0 arr.toList) p

/-! ### 4. Pure-Kernel Sanity Certificates on Rank-0 Benchmark `11.a1` -/

theorem cert_11a1_mt_p5 :
    let mt := canonicalMoments 11 cocycle11a1Arr 5
    mt.m0 = -2 ∧ mt.m1 = 0 := by
  decide

theorem cert_11a1_mt_p7 :
    let mt := canonicalMoments 11 cocycle11a1Arr 7
    mt.m0 = -8 ∧ mt.m1 = 4 := by
  decide

end Elliptic

end ConstructiveContinuum
