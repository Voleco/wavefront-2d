/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Int.GCD
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Integral Weierstrass Models, Exact Group Law, and Weighted Triples (`WeierstrassModel`)

File path: `ConstructiveContinuum/Elliptic/WeierstrassModel.lean`

This file builds the purely constructive (`ℤ`/`ℚ`, `Real`-free, `noncomputable`-free) algebraic
foundation for elliptic curves over `ℚ`:
1. **Integral Generalized Models (`WeierstrassModel`)**: Exact Tate invariants
   `(b₂, b₄, b₆, b₈, c₄, c₆, Δ)` in `ℤ`, together with the syzygies `4 b₈ = b₂ b₆ - b₄²` and
   `1728 Δ = c₄³ - c₆²`.
2. **Exact Rational Group Law (`Point`, `neg`, `add`, `zsmulPoint`)**: Complete chord-and-tangent
   addition on `y² + a₁ x y + a₃ y = x³ + a₂ x² + a₄ x + a₆` with machine-checked curve closure
   (`OnCurve.neg`, `OnCurve.add`) and binary fast scalar multiplication `[k]P`.
3. **Primitive Weighted Projective Triples (`WeightedTriple`, `(A : B : C)`)**: Canonical
   `O(1)` integer-sqrt clearing of denominators `x = A / C²`, `y = B / C³`, plus the direct
   height base `xHeightBaseNat P = max(|x.num|, x.den) ≥ 1` for `WavefrontHeight.lean`.
4. **Canonical BSD Benchmark Curves**: Minimal models `11.a1` (`r = 0`), `571.a1`
   (`r = 0, |Ш| = 4, Δ = -571`), `37.a1` (`r = 1`), and `389.a1` (`r = 2, Δ = +389`), with
   verified torsion and rank-2 generator relations (`P₁ + P₂ = (1, 0)` on `389.a1`).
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

theorem int_natCast_nonneg (n : ℕ) : (0 : ℤ) ≤ (n : ℤ) := by
  omega

/-! ### 1. Integral Generalized Weierstrass Models and Tate Invariants -/

/-- An integral generalized Weierstrass equation
`y² + a₁ x y + a₃ y = x³ + a₂ x² + a₄ x + a₆` with coefficients in `ℤ`. -/
structure WeierstrassModel where
  a₁ : ℤ
  a₂ : ℤ
  a₃ : ℤ
  a₄ : ℤ
  a₆ : ℤ
  deriving DecidableEq, Repr

namespace WeierstrassModel

/-- Tate invariant `b₂ = a₁² + 4 a₂`. -/
def b₂ (E : WeierstrassModel) : ℤ :=
  E.a₁ ^ 2 + 4 * E.a₂

/-- Tate invariant `b₄ = 2 a₄ + a₁ a₃`. -/
def b₄ (E : WeierstrassModel) : ℤ :=
  2 * E.a₄ + E.a₁ * E.a₃

/-- Tate invariant `b₆ = a₃² + 4 a₆`. -/
def b₆ (E : WeierstrassModel) : ℤ :=
  E.a₃ ^ 2 + 4 * E.a₆

/-- Tate invariant `b₈ = a₁² a₆ + 4 a₂ a₆ - a₁ a₃ a₄ + a₂ a₃² - a₄²`. -/
def b₈ (E : WeierstrassModel) : ℤ :=
  E.a₁ ^ 2 * E.a₆ + 4 * E.a₂ * E.a₆ - E.a₁ * E.a₃ * E.a₄ + E.a₂ * E.a₃ ^ 2 - E.a₄ ^ 2

/-- Tate invariant `c₄ = b₂² - 24 b₄`. -/
def c₄ (E : WeierstrassModel) : ℤ :=
  E.b₂ ^ 2 - 24 * E.b₄

/-- Tate invariant `c₆ = -b₂³ + 36 b₂ b₄ - 216 b₆`. -/
def c₆ (E : WeierstrassModel) : ℤ :=
  -E.b₂ ^ 3 + 36 * E.b₂ * E.b₄ - 216 * E.b₆

/-- Discriminant `Δ = -b₂² b₈ - 8 b₄³ - 27 b₆² + 9 b₂ b₄ b₆`. -/
def disc (E : WeierstrassModel) : ℤ :=
  -E.b₂ ^ 2 * E.b₈ - 8 * E.b₄ ^ 3 - 27 * E.b₆ ^ 2 + 9 * E.b₂ * E.b₄ * E.b₆

/-- Proposition that `E` is non-singular (`Δ ≠ 0`), i.e., defines a genuine elliptic curve. -/
def IsElliptic (E : WeierstrassModel) : Prop :=
  E.disc ≠ 0

instance (E : WeierstrassModel) : Decidable E.IsElliptic :=
  inferInstanceAs (Decidable (E.disc ≠ 0))

/-- Exact polynomial syzygy `4 b₈ = b₂ b₆ - b₄²`. -/
theorem four_mul_b₈ (E : WeierstrassModel) :
    4 * E.b₈ = E.b₂ * E.b₆ - E.b₄ ^ 2 := by
  unfold b₈ b₂ b₆ b₄
  ring

/-- Exact discriminant syzygy `1728 Δ = c₄³ - c₆²`. -/
theorem c₄_cube_sub_c₆_sq (E : WeierstrassModel) :
    E.c₄ ^ 3 - E.c₆ ^ 2 = 1728 * E.disc := by
  unfold c₄ c₆ disc b₂ b₄ b₆ b₈
  ring

/-- Rational j-invariant `j(E) = c₄³ / Δ ∈ ℚ` (returns `0` if `Δ = 0`). -/
def jInvariant (E : WeierstrassModel) : ℚ :=
  (E.c₄ : ℚ) ^ 3 / (E.disc : ℚ)

/-! ### 2. Rational Points, Weierstrass Locus, and Exact Chord-Tangent Group Law -/

/-- A rational point on the projective Weierstrass plane: either the point at infinity `inf`
or an affine point `affine x y` with `(x, y) ∈ ℚ²`. -/
inductive Point : Type where
  | inf : Point
  | affine (x y : ℚ) : Point
  deriving DecidableEq, Repr

/-- Rational evaluation of the Weierstrass polynomial
`W(x, y) = (y² + a₁ x y + a₃ y) - (x³ + a₂ x² + a₄ x + a₆)`. -/
def evalPoly (E : WeierstrassModel) (x y : ℚ) : ℚ :=
  (y ^ 2 + (E.a₁ : ℚ) * x * y + (E.a₃ : ℚ) * y) -
    (x ^ 3 + (E.a₂ : ℚ) * x ^ 2 + (E.a₄ : ℚ) * x + (E.a₆ : ℚ))

/-- Predicate asserting that `P : Point` lies on the Weierstrass curve `E`. -/
def OnCurve (E : WeierstrassModel) : Point → Prop
  | .inf => True
  | .affine x y => E.evalPoly x y = 0

instance (E : WeierstrassModel) (P : Point) : Decidable (E.OnCurve P) := by
  cases P with
  | inf => exact isTrue trivial
  | affine x y => exact inferInstanceAs (Decidable (E.evalPoly x y = 0))

/-- Hyperelliptic involution / group negation `-P`:
`-(x, y) = (x, -y - a₁ x - a₃)`. -/
def neg (E : WeierstrassModel) : Point → Point
  | .inf => .inf
  | .affine x y => .affine x (-y - (E.a₁ : ℚ) * x - (E.a₃ : ℚ))

@[simp] theorem neg_inf (E : WeierstrassModel) : E.neg .inf = .inf := rfl

/-- Negation is an exact involution: `-(-P) = P`. -/
theorem neg_neg (E : WeierstrassModel) (P : Point) : E.neg (E.neg P) = P := by
  cases P with
  | inf => rfl
  | affine x y =>
    simp only [neg, Point.affine.injEq, true_and]
    ring

/-- Negation preserves the curve locus `E(ℚ)`. -/
theorem OnCurve.neg {E : WeierstrassModel} {P : Point} (hP : E.OnCurve P) :
    E.OnCurve (E.neg P) := by
  cases P with
  | inf => trivial
  | affine x y =>
    change E.evalPoly x (-y - (E.a₁ : ℚ) * x - (E.a₃ : ℚ)) = 0
    change E.evalPoly x y = 0 at hP
    have hid : E.evalPoly x (-y - (E.a₁ : ℚ) * x - (E.a₃ : ℚ)) = E.evalPoly x y := by
      unfold evalPoly
      ring
    rw [hid]
    exact hP

/-- Exact chord-and-tangent addition `P + Q` on `E(ℚ)`. -/
def add (E : WeierstrassModel) (P Q : Point) : Point :=
  match P, Q with
  | .inf, R => R
  | R, .inf => R
  | .affine x₁ y₁, .affine x₂ y₂ =>
    if x₁ = x₂ then
      if y₁ + y₂ + (E.a₁ : ℚ) * x₁ + (E.a₃ : ℚ) = 0 then
        .inf
      else
        let lam : ℚ :=
          (3 * x₁ ^ 2 + 2 * (E.a₂ : ℚ) * x₁ + (E.a₄ : ℚ) - (E.a₁ : ℚ) * y₁) /
            (2 * y₁ + (E.a₁ : ℚ) * x₁ + (E.a₃ : ℚ))
        let x₃ : ℚ := lam ^ 2 + (E.a₁ : ℚ) * lam - (E.a₂ : ℚ) - 2 * x₁
        let y₃ : ℚ := -(lam * (x₃ - x₁) + y₁ + (E.a₁ : ℚ) * x₃ + (E.a₃ : ℚ))
        .affine x₃ y₃
    else
      let lam : ℚ := (y₂ - y₁) / (x₂ - x₁)
      let x₃ : ℚ := lam ^ 2 + (E.a₁ : ℚ) * lam - (E.a₂ : ℚ) - x₁ - x₂
      let y₃ : ℚ := -(lam * (x₃ - x₁) + y₁ + (E.a₁ : ℚ) * x₃ + (E.a₃ : ℚ))
      .affine x₃ y₃

/-- Point doubling `[2]P = P + P`. -/
def dbl (E : WeierstrassModel) (P : Point) : Point :=
  E.add P P

@[simp] theorem inf_add (E : WeierstrassModel) (P : Point) : E.add .inf P = P := rfl

@[simp] theorem add_inf (E : WeierstrassModel) (P : Point) : E.add P .inf = P := by
  cases P <;> rfl

/-- Adding the hyperelliptic inverse yields the identity `inf`: `P + (-P) = inf`. -/
theorem add_neg_self (E : WeierstrassModel) (P : Point) : E.add P (E.neg P) = .inf := by
  cases P with
  | inf => rfl
  | affine x y =>
    dsimp only [add, neg]
    rw [cond_pos rfl]
    have hsum : y + (-y - (E.a₁ : ℚ) * x - (E.a₃ : ℚ)) + (E.a₁ : ℚ) * x + (E.a₃ : ℚ) = 0 := by
      ring
    rw [cond_pos hsum]

/-- Pure algebraic closure for chord addition when `x₁ ≠ x₂`. -/
private theorem onCurve_chord {E : WeierstrassModel} {x₁ y₁ x₂ y₂ : ℚ}
    (hP : E.evalPoly x₁ y₁ = 0) (hQ : E.evalPoly x₂ y₂ = 0) (hne : x₁ ≠ x₂) :
    let lam : ℚ := (y₂ - y₁) / (x₂ - x₁)
    let x₃ : ℚ := lam ^ 2 + (E.a₁ : ℚ) * lam - (E.a₂ : ℚ) - x₁ - x₂
    let y₃ : ℚ := -(lam * (x₃ - x₁) + y₁ + (E.a₁ : ℚ) * x₃ + (E.a₃ : ℚ))
    E.evalPoly x₃ y₃ = 0 := by
  intro lam x₃ y₃
  have hdx : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hlam : lam * (x₂ - x₁) = y₂ - y₁ := div_mul_cancel₀ (y₂ - y₁) hdx
  have hy₂ : y₂ = y₁ + lam * (x₂ - x₁) := by linarith [hlam]
  have hdiff : E.evalPoly x₂ y₂ - E.evalPoly x₁ y₁ = 0 := by
    rw [hQ, hP, sub_self]
  let S : ℚ :=
    lam * (2 * y₁ + (E.a₁ : ℚ) * x₁ + (E.a₃ : ℚ)) +
      lam ^ 2 * (x₂ - x₁) + (E.a₁ : ℚ) * lam * (x₂ - x₁) +
      (E.a₁ : ℚ) * y₁ - (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2) -
      (E.a₂ : ℚ) * (x₁ + x₂) - (E.a₄ : ℚ)
  have hsecant : E.evalPoly x₂ (y₁ + lam * (x₂ - x₁)) - E.evalPoly x₁ y₁ = (x₂ - x₁) * S := by
    dsimp only [evalPoly, S]
    ring
  rw [hy₂, hsecant] at hdiff
  have hS : S = 0 := (mul_eq_zero.mp hdiff).resolve_left hdx
  have hfinal :
      E.evalPoly x₃ y₃ =
        E.evalPoly x₁ y₁ + (lam ^ 2 + (E.a₁ : ℚ) * lam - (E.a₂ : ℚ) - 2 * x₁ - x₂) * S := by
    dsimp only [evalPoly, x₃, y₃, S]
    ring
  rw [hfinal, hP, hS, mul_zero, add_zero]

/-- Pure algebraic closure for tangent doubling when `x₁ = x₂` and `2 y₁ + a₁ x₁ + a₃ ≠ 0`. -/
private theorem onCurve_tangent {E : WeierstrassModel} {x₁ y₁ : ℚ}
    (hP : E.evalPoly x₁ y₁ = 0)
    (hden : 2 * y₁ + (E.a₁ : ℚ) * x₁ + (E.a₃ : ℚ) ≠ 0) :
    let lam : ℚ :=
      (3 * x₁ ^ 2 + 2 * (E.a₂ : ℚ) * x₁ + (E.a₄ : ℚ) - (E.a₁ : ℚ) * y₁) /
        (2 * y₁ + (E.a₁ : ℚ) * x₁ + (E.a₃ : ℚ))
    let x₃ : ℚ := lam ^ 2 + (E.a₁ : ℚ) * lam - (E.a₂ : ℚ) - 2 * x₁
    let y₃ : ℚ := -(lam * (x₃ - x₁) + y₁ + (E.a₁ : ℚ) * x₃ + (E.a₃ : ℚ))
    E.evalPoly x₃ y₃ = 0 := by
  intro lam x₃ y₃
  let T : ℚ :=
    lam * (2 * y₁ + (E.a₁ : ℚ) * x₁ + (E.a₃ : ℚ)) -
      (3 * x₁ ^ 2 + 2 * (E.a₂ : ℚ) * x₁ + (E.a₄ : ℚ) - (E.a₁ : ℚ) * y₁)
  have hT : T = 0 := by
    dsimp only [T]
    have hmul :
        lam * (2 * y₁ + (E.a₁ : ℚ) * x₁ + (E.a₃ : ℚ)) =
          3 * x₁ ^ 2 + 2 * (E.a₂ : ℚ) * x₁ + (E.a₄ : ℚ) - (E.a₁ : ℚ) * y₁ :=
      div_mul_cancel₀ _ hden
    linarith [hmul]
  have hfinal :
      E.evalPoly x₃ y₃ =
        E.evalPoly x₁ y₁ + (lam ^ 2 + (E.a₁ : ℚ) * lam - (E.a₂ : ℚ) - 3 * x₁) * T := by
    dsimp only [evalPoly, x₃, y₃, T]
    ring
  rw [hfinal, hP, hT, mul_zero, add_zero]

/-- **Exact Curve Closure of Addition**:
If `P, Q ∈ E(ℚ)`, then `P + Q ∈ E(ℚ)`. -/
theorem OnCurve.add {E : WeierstrassModel} {P Q : Point}
    (hP : E.OnCurve P) (hQ : E.OnCurve Q) : E.OnCurve (E.add P Q) := by
  cases P with
  | inf => exact hQ
  | affine x₁ y₁ =>
    cases Q with
    | inf => exact hP
    | affine x₂ y₂ =>
      dsimp only [WeierstrassModel.add]
      change E.evalPoly x₁ y₁ = 0 at hP
      change E.evalPoly x₂ y₂ = 0 at hQ
      by_cases hx : x₁ = x₂
      · rw [cond_pos hx]
        subst hx
        by_cases hinv : y₁ + y₂ + (E.a₁ : ℚ) * x₁ + (E.a₃ : ℚ) = 0
        · rw [cond_pos hinv]
          trivial
        · rw [cond_neg hinv]
          have hdiff : E.evalPoly x₁ y₁ - E.evalPoly x₁ y₂ = 0 := by
            rw [hP, hQ, sub_self]
          have hfac :
              E.evalPoly x₁ y₁ - E.evalPoly x₁ y₂ =
                (y₁ - y₂) * (y₁ + y₂ + (E.a₁ : ℚ) * x₁ + (E.a₃ : ℚ)) := by
            unfold evalPoly
            ring
          rw [hfac] at hdiff
          have hy_eq : y₁ = y₂ := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hinv)
          subst hy_eq
          have hden : 2 * y₁ + (E.a₁ : ℚ) * x₁ + (E.a₃ : ℚ) ≠ 0 := by
            intro h0
            apply hinv
            linarith [h0]
          exact onCurve_tangent hP hden
      · rw [cond_neg hx]
        exact onCurve_chord hP hQ hx

/-- Addition is commutative: `P + Q = Q + P` whenever `P, Q ∈ E(ℚ)`. -/
theorem add_comm_of_onCurve {E : WeierstrassModel} {P Q : Point}
    (hP : E.OnCurve P) (hQ : E.OnCurve Q) : E.add P Q = E.add Q P := by
  cases P with
  | inf => simp
  | affine x₁ y₁ =>
    cases Q with
    | inf => simp
    | affine x₂ y₂ =>
      dsimp only [add]
      change E.evalPoly x₁ y₁ = 0 at hP
      change E.evalPoly x₂ y₂ = 0 at hQ
      by_cases hx : x₁ = x₂
      · have hx' : x₂ = x₁ := hx.symm
        rw [cond_pos hx, cond_pos hx']
        subst hx
        have hsum_eq :
            (y₂ + y₁ + (E.a₁ : ℚ) * x₁ + (E.a₃ : ℚ) = 0) ↔
              (y₁ + y₂ + (E.a₁ : ℚ) * x₁ + (E.a₃ : ℚ) = 0) := by
          constructor <;> intro h <;> linarith
        by_cases hinv : y₁ + y₂ + (E.a₁ : ℚ) * x₁ + (E.a₃ : ℚ) = 0
        · rw [cond_pos hinv, cond_pos (hsum_eq.mpr hinv)]
        · rw [cond_neg hinv, cond_neg (mt hsum_eq.mp hinv)]
          have hdiff : E.evalPoly x₁ y₁ - E.evalPoly x₁ y₂ = 0 := by
            rw [hP, hQ, sub_self]
          have hfac :
              E.evalPoly x₁ y₁ - E.evalPoly x₁ y₂ =
                (y₁ - y₂) * (y₁ + y₂ + (E.a₁ : ℚ) * x₁ + (E.a₃ : ℚ)) := by
            unfold evalPoly
            ring
          rw [hfac] at hdiff
          have hy : y₁ = y₂ := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hinv)
          subst hy
          rfl
      · have hx' : x₂ ≠ x₁ := Ne.symm hx
        rw [cond_neg hx, cond_neg hx']
        have hdx₁ : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hx'
        have hdx₂ : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
        have hlam_eq : (y₂ - y₁) / (x₂ - x₁) = (y₁ - y₂) / (x₁ - x₂) := by
          rw [div_eq_div_iff hdx₁ hdx₂]
          ring
        rw [hlam_eq]
        let lam : ℚ := (y₁ - y₂) / (x₁ - x₂)
        have hlam_mul : lam * (x₁ - x₂) = y₁ - y₂ := div_mul_cancel₀ (y₁ - y₂) hdx₂
        have hy₁_eq : y₁ = y₂ + lam * (x₁ - x₂) := by linarith [hlam_mul]
        simp only [Point.affine.injEq]
        refine ⟨by ring, ?_⟩
        change -((lam : ℚ) * (lam ^ 2 + (E.a₁ : ℚ) * lam - (E.a₂ : ℚ) - x₁ - x₂ - x₁) + y₁ +
            (E.a₁ : ℚ) * (lam ^ 2 + (E.a₁ : ℚ) * lam - (E.a₂ : ℚ) - x₁ - x₂) + (E.a₃ : ℚ)) =
          -((lam : ℚ) * (lam ^ 2 + (E.a₁ : ℚ) * lam - (E.a₂ : ℚ) - x₂ - x₁ - x₂) + y₂ +
            (E.a₁ : ℚ) * (lam ^ 2 + (E.a₁ : ℚ) * lam - (E.a₂ : ℚ) - x₂ - x₁) + (E.a₃ : ℚ))
        rw [hy₁_eq]
        ring

/-- Fast binary scalar multiplication `[n]P` for `n : ℕ` (`O(log n)` group operations). -/
def nsmulPoint (E : WeierstrassModel) (n : ℕ) (P : Point) : Point :=
  if n = 0 then
    .inf
  else
    let half := E.nsmulPoint (n / 2) P
    let doubled := E.dbl half
    if n % 2 = 1 then E.add doubled P else doubled
termination_by n
decreasing_by
  rename_i hn
  exact Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)

/-- Fast integer scalar multiplication `[k]P` for `k : ℤ`. -/
def zsmulPoint (E : WeierstrassModel) (k : ℤ) (P : Point) : Point :=
  if k ≥ 0 then
    E.nsmulPoint k.natAbs P
  else
    E.neg (E.nsmulPoint k.natAbs P)

/-- Scalar multiplication `[n]P` preserves `E(ℚ)`. -/
theorem OnCurve.nsmulPoint {E : WeierstrassModel} (n : ℕ) {P : Point}
    (hP : E.OnCurve P) : E.OnCurve (E.nsmulPoint n P) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold WeierstrassModel.nsmulPoint
    by_cases hn : n = 0
    · rw [cond_pos hn]
      trivial
    · rw [cond_neg hn]
      have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
      have hhalf : E.OnCurve (E.nsmulPoint (n / 2) P) := ih (n / 2) hlt
      have hdbl : E.OnCurve (E.dbl (E.nsmulPoint (n / 2) P)) := hhalf.add hhalf
      dsimp only
      split
      · exact hdbl.add hP
      · exact hdbl

/-- Signed scalar multiplication `[k]P` preserves `E(ℚ)`. -/
theorem OnCurve.zsmulPoint {E : WeierstrassModel} (k : ℤ) {P : Point}
    (hP : E.OnCurve P) : E.OnCurve (E.zsmulPoint k P) := by
  unfold WeierstrassModel.zsmulPoint
  split
  · exact hP.nsmulPoint k.natAbs
  · exact (hP.nsmulPoint k.natAbs).neg

end WeierstrassModel

/-! ### 3. Primitive Weighted Projective Triples `(A : B : C)` for `PrimeVec` Heights -/

/-- Weighted projective `(2, 3, 1)` integer coordinates `(A, B, C) ∈ ℤ³` representing
`inf = (1, 1, 0)` when `C = 0`, or the affine point `(A / C², B / C³)` when `C > 0`. -/
structure WeightedTriple where
  A : ℤ
  B : ℤ
  C : ℤ
  hC_nonneg : 0 ≤ C
  deriving DecidableEq, Repr

namespace WeightedTriple

/-- Canonical weighted triple `(1, 1, 0)` for the point at infinity `𝒪`. -/
def inf : WeightedTriple :=
  ⟨1, 1, 0, by omega⟩

/-- Project a weighted integer triple back to `WeierstrassModel.Point`. -/
def toPoint (T : WeightedTriple) : WeierstrassModel.Point :=
  if T.C = 0 then
    .inf
  else
    .affine ((T.A : ℚ) / (T.C : ℚ) ^ 2) ((T.B : ℚ) / (T.C : ℚ) ^ 3)

/-- Primitive coprimality predicate: either `T = (1, 1, 0)` or `C > 0 ∧ gcd(|A|, C) = 1`. -/
def IsPrimitive (T : WeightedTriple) : Prop :=
  if T.C = 0 then
    T.A = 1 ∧ T.B = 1
  else
    Nat.Coprime T.A.natAbs T.C.natAbs

/-- Weighted homogeneous degree-`6` integer Weierstrass polynomial:
`B² + a₁ A B C + a₃ B C³ - (A³ + a₂ A² C² + a₄ A C⁴ + a₆ C⁶) ∈ ℤ`. -/
def evalHomogeneous (E : WeierstrassModel) (T : WeightedTriple) : ℤ :=
  (T.B ^ 2 + E.a₁ * T.A * T.B * T.C + E.a₃ * T.B * T.C ^ 3) -
    (T.A ^ 3 + E.a₂ * T.A ^ 2 * T.C ^ 2 + E.a₄ * T.A * T.C ^ 4 + E.a₆ * T.C ^ 6)

/-- Exact equivalence between the integral homogeneous equation and affine `OnCurve`. -/
theorem onCurve_toPoint_iff (E : WeierstrassModel) (T : WeightedTriple) :
    E.OnCurve T.toPoint ↔ (T.C = 0 ∨ T.evalHomogeneous E = 0) := by
  unfold toPoint
  by_cases hC : T.C = 0
  · rw [cond_pos hC]
    simp [WeierstrassModel.OnCurve, hC]
  · rw [cond_neg hC]
    dsimp only [WeierstrassModel.OnCurve]
    have hCq : (T.C : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hC
    have hC6 : (T.C : ℚ) ^ 6 ≠ 0 := pow_ne_zero 6 hCq
    have hscale :
        E.evalPoly ((T.A : ℚ) / (T.C : ℚ) ^ 2) ((T.B : ℚ) / (T.C : ℚ) ^ 3) *
          (T.C : ℚ) ^ 6 = (T.evalHomogeneous E : ℚ) := by
      unfold WeierstrassModel.evalPoly evalHomogeneous
      push_cast
      field_simp [hCq]
    constructor
    · intro h0
      right
      rw [h0, zero_mul] at hscale
      exact_mod_cast hscale.symm
    · rintro (h0 | hhom)
      · exact absurd h0 hC
      · rw [hhom, Int.cast_zero] at hscale
        exact (mul_eq_zero.mp hscale).resolve_right hC6

/-- **Positive Integer Naive Height Base** `H_0(T) = max(|A|, C²) ∈ ℕ`:
equals `1` at `inf = (1, 1, 0)` (`dLog B 1 = 0`) and `max(|A|, C²) ≥ 1` at finite points. -/
def heightBaseNat (T : WeightedTriple) : ℕ :=
  max T.A.natAbs (T.C.natAbs ^ 2)

theorem heightBaseNat_pos (T : WeightedTriple) (hprim : T.IsPrimitive) :
    0 < T.heightBaseNat := by
  unfold heightBaseNat IsPrimitive at *
  by_cases hC : T.C = 0
  · rw [cond_pos hC] at hprim
    have hA1 : T.A.natAbs = 1 := by rw [hprim.1]; rfl
    rw [hA1]
    omega
  · have hC_pos : 0 < T.C.natAbs := Int.natAbs_pos.mpr hC
    have hsq_pos : 0 < T.C.natAbs ^ 2 := pow_pos hC_pos 2
    exact lt_of_lt_of_le hsq_pos (Nat.le_max_right _ _)

end WeightedTriple

namespace WeierstrassModel.Point

/-- Fast `O(1)` integer square-root cover: returns `s = Nat.sqrt d` when `d = s²` (`d ≥ 2`),
`1` when `d ≤ 1`, and `d` otherwise. For any rational point `(x, y)` on an integral Weierstrass
curve, `x.den = c²` is a perfect square, so `squareRootCover x.den = c` in hardware GMP time. -/
def squareRootCover (d : ℕ) : ℕ :=
  if d ≤ 1 then
    1
  else
    let s := Nat.sqrt d
    if s * s = d then s else d

theorem squareRootCover_pos (d : ℕ) : 0 < squareRootCover d := by
  unfold squareRootCover
  by_cases hd : d ≤ 1
  · rw [cond_pos hd]
    omega
  · rw [cond_neg hd]
    dsimp only
    by_cases hsq : Nat.sqrt d * Nat.sqrt d = d
    · rw [cond_pos hsq]
      rcases Nat.eq_zero_or_pos (Nat.sqrt d) with hs0 | hpos
      · rw [hs0] at hsq
        omega
      · exact hpos
    · rw [cond_neg hsq]
      omega

theorem dvd_sq_squareRootCover {d : ℕ} (hd_pos : 0 < d) :
    d ∣ squareRootCover d ^ 2 := by
  unfold squareRootCover
  by_cases hd : d ≤ 1
  · rw [cond_pos hd]
    have hd1 : d = 1 := by omega
    rw [hd1]
    exact ⟨1, rfl⟩
  · rw [cond_neg hd]
    dsimp only
    by_cases hsq : Nat.sqrt d * Nat.sqrt d = d
    · rw [cond_pos hsq]
      refine ⟨1, ?_⟩
      calc
        Nat.sqrt d ^ 2 = Nat.sqrt d * Nat.sqrt d := by ring
        _ = d := hsq
        _ = d * 1 := (Nat.mul_one d).symm
    · rw [cond_neg hsq]
      exact ⟨d, by ring⟩

/-- Extract a canonical `WeightedTriple` `(A, B, C)` representing a curve point `P = (x, y)`
so that `x * C²` and `y * C³` clear denominators into `ℤ`. -/
def toWeightedTriple : WeierstrassModel.Point → WeightedTriple
  | .inf => WeightedTriple.inf
  | .affine x y =>
    let cₓ : ℕ := squareRootCover x.den
    let rem_y : ℕ := y.den / Nat.gcd y.den (cₓ ^ 3)
    let C_nat : ℕ := cₓ * rem_y
    let A : ℤ := (x * ((C_nat : ℤ) : ℚ) ^ 2).num
    let B : ℤ := (y * ((C_nat : ℤ) : ℚ) ^ 3).num
    ⟨A, B, (C_nat : ℤ), int_natCast_nonneg C_nat⟩

/-- Direct naive height base `H_0(P) = max(|x.num|, x.den) ∈ ℕ` on the `x`-coordinate in lowest
terms: for every rational point `(x, y)` on an integral Weierstrass model, valuation balance
`2 v_p(y) = 3 v_p(x)` forces `x = A / C²` (`max(|A|, C²) = max(|x.num|, x.den)`). -/
def xHeightBaseNat : WeierstrassModel.Point → ℕ
  | .inf => 1
  | .affine x _ => max x.num.natAbs x.den

theorem xHeightBaseNat_pos (P : WeierstrassModel.Point) : 0 < P.xHeightBaseNat := by
  cases P with
  | inf => exact Nat.zero_lt_one
  | affine x _ =>
    unfold xHeightBaseNat
    exact lt_of_lt_of_le (Nat.pos_of_ne_zero x.den_nz) (Nat.le_max_right _ _)

end WeierstrassModel.Point

/-! ### 4. Canonical BSD Benchmark Curves & Machine-Checked Arithmetic Identities -/

/-- **LMFDB `11.a1`** (`r = 0`, `|E(ℚ)_tors| = 5`, `|Ш| = 1`, `N = 11`):
`y² + y = x³ - x² - 10 x - 20`. -/
def curve11a1 : WeierstrassModel :=
  { a₁ := 0, a₂ := -1, a₃ := 1, a₄ := -10, a₆ := -20 }

/-- Generator `T = (5, 5)` of the `ℤ/5ℤ` torsion subgroup on `11.a1`. -/
def pt11a1_tors : WeierstrassModel.Point := .affine 5 5

/-- **LMFDB `571.a1`** (`r = 0`, `|E(ℚ)_tors| = 1`, **`|Ш| = 4`**, `N = 571`, `Δ = -571`):
`y² + y = x³ - x² - 929 x - 10595` (canonical phantom-state / Tate-Shafarevich benchmark). -/
def curve571a1 : WeierstrassModel :=
  { a₁ := 0, a₂ := -1, a₃ := 1, a₄ := -929, a₆ := -10595 }

/-- **LMFDB `37.a1`** (`r = 1`, `|E(ℚ)_tors| = 1`, `|Ш| = 1`, `N = 37`):
`y² + y = x³ - x`. -/
def curve37a1 : WeierstrassModel :=
  { a₁ := 0, a₂ := 0, a₃ := 1, a₄ := -1, a₆ := 0 }

/-- Canonical infinite-order generator `P = (0, 0)` on `37.a1`. -/
def pt37a1_gen : WeierstrassModel.Point := .affine 0 0

/-- **LMFDB `389.a1`** (**`r = 2`**, `|E(ℚ)_tors| = 1`, `|Ш| = 1`, `N = 389`, `Δ = +389`):
`y² + y = x³ + x² - 2 x` (smallest-conductor rank-`2` elliptic curve over `ℚ`). -/
def curve389a1 : WeierstrassModel :=
  { a₁ := 0, a₂ := 1, a₃ := 1, a₄ := -2, a₆ := 0 }

/-- First independent generator `P₁ = (0, 0)` of `389.a1`. -/
def pt389a1_gen1 : WeierstrassModel.Point := .affine 0 0

/-- Second independent generator `P₂ = (-1, 1)` of `389.a1`. -/
def pt389a1_gen2 : WeierstrassModel.Point := .affine (-1) 1

/-- Third integral point `P₃ = (1, 0)` on `389.a1`, satisfying `P₁ + P₂ = P₃`! -/
def pt389a1_sum : WeierstrassModel.Point := .affine 1 0

/-! #### Kernel & Norm-Num Verified Certificates -/

theorem curve11a1_disc : curve11a1.disc = -161051 := by decide
theorem curve571a1_disc : curve571a1.disc = -571 := by decide
theorem curve37a1_disc : curve37a1.disc = 37 := by decide
theorem curve389a1_disc : curve389a1.disc = 389 := by decide

theorem curve11a1_isElliptic : curve11a1.IsElliptic := by decide
theorem curve571a1_isElliptic : curve571a1.IsElliptic := by decide
theorem curve37a1_isElliptic : curve37a1.IsElliptic := by decide
theorem curve389a1_isElliptic : curve389a1.IsElliptic := by decide

theorem pt11a1_tors_onCurve : curve11a1.OnCurve pt11a1_tors := by
  unfold WeierstrassModel.OnCurve WeierstrassModel.evalPoly curve11a1 pt11a1_tors
  norm_num

theorem pt37a1_gen_onCurve : curve37a1.OnCurve pt37a1_gen := by
  unfold WeierstrassModel.OnCurve WeierstrassModel.evalPoly curve37a1 pt37a1_gen
  norm_num

theorem pt389a1_gen1_onCurve : curve389a1.OnCurve pt389a1_gen1 := by
  unfold WeierstrassModel.OnCurve WeierstrassModel.evalPoly curve389a1 pt389a1_gen1
  norm_num

theorem pt389a1_gen2_onCurve : curve389a1.OnCurve pt389a1_gen2 := by
  unfold WeierstrassModel.OnCurve WeierstrassModel.evalPoly curve389a1 pt389a1_gen2
  norm_num

theorem pt389a1_sum_onCurve : curve389a1.OnCurve pt389a1_sum := by
  unfold WeierstrassModel.OnCurve WeierstrassModel.evalPoly curve389a1 pt389a1_sum
  norm_num

/-- Exact `[2]T = (16, -61)` and `[4]T = (5, -6) = -T`, proving `[5]T = inf` on `11.a1`. -/
theorem pt11a1_tors_dbl :
    curve11a1.dbl pt11a1_tors = .affine 16 (-61) := by
  unfold WeierstrassModel.dbl WeierstrassModel.add curve11a1 pt11a1_tors
  norm_num

theorem pt11a1_tors_order5 :
    curve11a1.nsmulPoint 5 pt11a1_tors = .inf := by
  have h2 : curve11a1.add pt11a1_tors pt11a1_tors = .affine 16 (-61) :=
    pt11a1_tors_dbl
  have h4 : curve11a1.add (.affine 16 (-61)) (.affine 16 (-61)) = .affine 5 (-6) := by
    unfold WeierstrassModel.add curve11a1
    norm_num
  have h5 : curve11a1.add (.affine 5 (-6)) pt11a1_tors = .inf := by
    unfold WeierstrassModel.add curve11a1 pt11a1_tors
    norm_num
  unfold WeierstrassModel.nsmulPoint
  norm_num
  unfold WeierstrassModel.nsmulPoint
  norm_num
  unfold WeierstrassModel.nsmulPoint
  norm_num
  unfold WeierstrassModel.nsmulPoint
  norm_num [WeierstrassModel.dbl]
  rw [h2, h4, h5]

/-- Rank-`2` benchmark `389.a1`: exact integral linear dependence `P₁ + P₂ = P₃ = (1, 0)`. -/
theorem pt389a1_gen1_add_gen2 :
    curve389a1.add pt389a1_gen1 pt389a1_gen2 = pt389a1_sum := by
  unfold WeierstrassModel.add curve389a1 pt389a1_gen1 pt389a1_gen2 pt389a1_sum
  norm_num

end Elliptic

end ConstructiveContinuum
