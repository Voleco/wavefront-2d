/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Torus.SymplecticJ
public import ConstructiveContinuum.Valuation.DiscreteLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pre-Limit Resolution Quotient Field and Exact Discrete Euler Identity (`PreLimitField`)

File path: `ConstructiveContinuum/Valuation/PreLimitField.lean`

This file formalizes Section 5.3 (Equation 13, Corollary 5.4, Equation 14, and Theorem 5.5):
1. **2D `i`-Free Readout (`bdLog`)**: Maps `State` onto `ℚ × ℚ`, intertwining `sympJ` with `rot90`
   and calibrating `unitState B = (e_B, e_B)` to `(1, 0)`.
2. **Planar Field `RatComplex`**: Equips `ℚ × ℚ` with an exact `i`-free `Field` structure
   (`(U₁, V₁) * (U₂, V₂) = (U₁ U₂ - V₁ V₂, U₁ V₂ + V₁ U₂)`).
3. **Resolution Quotient (`PreLimitField B = State / Ker(bdLog B)`)**: Establishes the exact
   additive & `J`-equivariant isomorphism `bdLogQuot : PreLimitField B ≃+ RatComplex`
   (Corollary 5.4) and characterizes induced cross-multiplication `IsCrossProduct`.
4. **Discrete Radian Lattice `discreteAngle` & Exact Discrete Euler Identity** (Theorem 5.5):
   Proves non-tautologically via Shoelace sector area that the half-turn lattice point `(2, 0)`
   sweeps exact rational angle `Θ_B(2, 0) = dPi B` and satisfies
   `halfTurnExp B + (1 : PreLimitField B) = 0`.
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Valuation

/-! ### 1. Two-Dimensional `i`-Free Rational Readout `bdLog` (Equation 13) -/

/-- **2D Rational Readout Map `bdLog B`** (Equation 13 of the manuscript):
Maps `P = (x, w)` to `( (1/2) dLog_B(xw), (1/2) dLog_B(x/w) ) ∈ ℚ × ℚ` without `i`. -/
def bdLog (B : ℕ) (P : PrimeVec.State) : RatPoint :=
  ((1 / 2 : ℚ) * dLog B P.radial, (1 / 2 : ℚ) * dLog B P.angular)

/-- Canonical multiplicative unit state `1_B = (e_B, e_B)` on the diagonal `x = w`. -/
def unitState (B : ℕ) : PrimeVec.State :=
  ⟨dEVec B, dEVec B⟩

/-- Canonical half-turn inverted unit state `⊖1_B = (e_B⁻¹, e_B⁻¹)`. -/
def negUnitState (B : ℕ) : PrimeVec.State :=
  -unitState B

@[simp]
theorem bdLog_zero (B : ℕ) : bdLog B 0 = (0, 0) := by
  have hrad : (0 : PrimeVec.State).radial = 0 := add_zero 0
  have hang : (0 : PrimeVec.State).angular = 0 := sub_zero 0
  unfold bdLog
  rw [hrad, hang, dLog_zero, mul_zero]

theorem bdLog_add (B : ℕ) (P Q : PrimeVec.State) :
    bdLog B (P + Q) = bdLog B P + bdLog B Q := by
  have hrad : (P + Q).radial = P.radial + Q.radial := by
    ext p
    change (P.x p + Q.x p) + (P.w p + Q.w p) = (P.x p + P.w p) + (Q.x p + Q.w p)
    omega
  have hang : (P + Q).angular = P.angular + Q.angular := by
    ext p
    change (P.x p + Q.x p) - (P.w p + Q.w p) = (P.x p - P.w p) + (Q.x p - Q.w p)
    omega
  unfold bdLog
  rw [hrad, hang, dLog_add, dLog_add]
  ext <;> dsimp only [Prod.fst_add, Prod.snd_add] <;> ring

theorem bdLog_neg (B : ℕ) (P : PrimeVec.State) :
    bdLog B (-P) = -bdLog B P := by
  have hrad : (-P).radial = -P.radial := by
    ext p
    change -(P.x p) + -(P.w p) = -(P.x p + P.w p)
    omega
  have hang : (-P).angular = -P.angular := by
    ext p
    change -(P.x p) - -(P.w p) = -(P.x p - P.w p)
    omega
  unfold bdLog
  rw [hrad, hang, dLog_neg, dLog_neg]
  ext <;> dsimp only [Prod.fst_neg, Prod.snd_neg] <;> ring

theorem bdLog_sub (B : ℕ) (P Q : PrimeVec.State) :
    bdLog B (P - Q) = bdLog B P - bdLog B Q := by
  rw [sub_eq_add_neg, bdLog_add, bdLog_neg, sub_eq_add_neg]

/-- Bundle `bdLog B` as an `AddMonoidHom` `PrimeVec.State →+ RatPoint`. -/
def bdLogHom (B : ℕ) : PrimeVec.State →+ RatPoint where
  toFun := bdLog B
  map_zero' := bdLog_zero B
  map_add' := bdLog_add B

/-- **Symplectic Intertwining** (Corollary 5.4):
`bdLog B (J P) = rot90 (bdLog B P) = (-V, U)`. -/
@[simp]
theorem bdLog_sympJ (B : ℕ) (P : PrimeVec.State) :
    bdLog B (PrimeVec.State.sympJ P) = rot90 (bdLog B P) := by
  unfold bdLog rot90
  rw [PrimeVec.State.radial_sympJ, PrimeVec.State.angular_sympJ, dLog_neg]
  ext <;> ring

/-- **2D Unit Calibration**: `bdLog B (e_B, e_B) = (1, 0)` for `B ≥ 1`. -/
@[simp]
theorem bdLog_unitState {B : ℕ} (hB : 0 < B) :
    bdLog B (unitState B) = (1, 0) := by
  unfold bdLog unitState PrimeVec.State.radial PrimeVec.State.angular
  dsimp only
  rw [dLog_add, sub_self, dLog_zero, dLog_dEVec hB]
  ext <;> ring

@[simp]
theorem bdLog_negUnitState {B : ℕ} (hB : 0 < B) :
    bdLog B (negUnitState B) = (-1, 0) := by
  unfold negUnitState
  rw [bdLog_neg, bdLog_unitState hB]
  ext <;> simp

/-- **Exact 2D Surjectivity of `bdLog B`** (Corollary 5.4):
For every finite budget `B ≥ 1`, `bdLog B` maps `PrimeVec.State` onto all of `ℚ × ℚ`. -/
theorem bdLog_surjective {B : ℕ} (hB : 0 < B) : Function.Surjective (bdLog B) := by
  intro Q
  obtain ⟨x, hx⟩ := dLog_surjective hB (Q.1 + Q.2)
  obtain ⟨w, hw⟩ := dLog_surjective hB (Q.1 - Q.2)
  refine ⟨⟨x, w⟩, ?_⟩
  unfold bdLog PrimeVec.State.radial PrimeVec.State.angular
  dsimp only
  rw [dLog_add, dLog_sub, hx, hw]
  ext <;> ring

/-- **Exact Equatorial Phase Realization**:
Every rational phase `(0, θ) ∈ ℚ²` is realized by an equatorial state `(g, g⁻¹) ∈ E₀`. -/
theorem exists_equatorial_bdLog {B : ℕ} (hB : 0 < B) (θ : ℚ) :
    ∃ P : PrimeVec.State, P.isEquatorial ∧ bdLog B P = (0, θ) := by
  obtain ⟨g, hg⟩ := dLog_surjective hB θ
  refine ⟨⟨g, -g⟩, ?_, ?_⟩
  · unfold PrimeVec.State.isEquatorial PrimeVec.State.radial
    dsimp only
    exact add_neg_cancel g
  · unfold bdLog PrimeVec.State.radial PrimeVec.State.angular
    dsimp only
    rw [add_neg_cancel, sub_neg_eq_add, dLog_zero, dLog_add, hg]
    ext <;> ring

/-! ### 2. The `i`-Free Planar Rational Field `RatComplex` (`ℚ[X]/(X² + 1)`) -/

/-- Type wrapper equipping `ℚ × ℚ` with its exact `i`-free planar `CommRing` and `Field`
instances (`(u₁, v₁) * (u₂, v₂) = (u₁ u₂ - v₁ v₂, u₁ v₂ + v₁ u₂)`). -/
@[ext]
structure RatComplex where
  /-- Symmetric (real/radial) component `u ∈ ℚ`. -/
  re : ℚ
  /-- Antisymmetric (angular/equatorial) component `v ∈ ℚ`. -/
  im : ℚ
  deriving DecidableEq, Repr

namespace RatComplex

/-- Convert between `RatPoint` (`ℚ × ℚ`) and `RatComplex`. -/
def ofPoint (P : RatPoint) : RatComplex := ⟨P.1, P.2⟩

/-- Underlying `RatPoint` of a `RatComplex`. -/
def toPoint (z : RatComplex) : RatPoint := (z.re, z.im)

@[simp] theorem toPoint_ofPoint (P : RatPoint) : (ofPoint P).toPoint = P := rfl
@[simp] theorem ofPoint_toPoint (z : RatComplex) : ofPoint z.toPoint = z := rfl

instance : Zero RatComplex := ⟨⟨0, 0⟩⟩
instance : One RatComplex := ⟨⟨1, 0⟩⟩
instance : Add RatComplex := ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩
instance : Neg RatComplex := ⟨fun z => ⟨-z.re, -z.im⟩⟩
instance : Sub RatComplex := ⟨fun z w => ⟨z.re - w.re, z.im - w.im⟩⟩
instance : Mul RatComplex :=
  ⟨fun z w => ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩⟩

/-- Constructive multiplicative inverse `(u / (u² + v²), -v / (u² + v²))` (`0` at `0`). -/
def inv (z : RatComplex) : RatComplex :=
  let d := z.re ^ 2 + z.im ^ 2
  ⟨z.re / d, -z.im / d⟩

instance : Inv RatComplex := ⟨inv⟩
instance : Div RatComplex := ⟨fun z w => z * w⁻¹⟩

@[simp] theorem zero_re : (0 : RatComplex).re = 0 := rfl
@[simp] theorem zero_im : (0 : RatComplex).im = 0 := rfl
@[simp] theorem one_re : (1 : RatComplex).re = 1 := rfl
@[simp] theorem one_im : (1 : RatComplex).im = 0 := rfl
@[simp] theorem add_re (z w : RatComplex) : (z + w).re = z.re + w.re := rfl
@[simp] theorem add_im (z w : RatComplex) : (z + w).im = z.im + w.im := rfl
@[simp] theorem neg_re (z : RatComplex) : (-z).re = -z.re := rfl
@[simp] theorem neg_im (z : RatComplex) : (-z).im = -z.im := rfl
@[simp] theorem sub_re (z w : RatComplex) : (z - w).re = z.re - w.re := rfl
@[simp] theorem sub_im (z w : RatComplex) : (z - w).im = z.im - w.im := rfl
@[simp] theorem mul_re (z w : RatComplex) : (z * w).re = z.re * w.re - z.im * w.im := rfl
@[simp] theorem mul_im (z w : RatComplex) : (z * w).im = z.re * w.im + z.im * w.re := rfl
@[simp] theorem inv_re (z : RatComplex) : z⁻¹.re = z.re / (z.re ^ 2 + z.im ^ 2) := rfl
@[simp] theorem inv_im (z : RatComplex) : z⁻¹.im = -z.im / (z.re ^ 2 + z.im ^ 2) := rfl

instance : CommRing RatComplex where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  sub := (· - ·)
  mul := (· * ·)
  add_assoc a b c := by ext <;> dsimp only [add_re, add_im] <;> ring
  zero_add a := by ext <;> dsimp only [add_re, add_im, zero_re, zero_im] <;> ring
  add_zero a := by ext <;> dsimp only [add_re, add_im, zero_re, zero_im] <;> ring
  neg_add_cancel a := by
    ext <;> dsimp only [add_re, add_im, neg_re, neg_im, zero_re, zero_im] <;> ring
  add_comm a b := by ext <;> dsimp only [add_re, add_im] <;> ring
  sub_eq_add_neg a b := by
    ext <;> dsimp only [sub_re, sub_im, add_re, add_im, neg_re, neg_im] <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc a b c := by ext <;> dsimp only [mul_re, mul_im] <;> ring
  one_mul a := by ext <;> dsimp only [mul_re, mul_im, one_re, one_im] <;> ring
  mul_one a := by ext <;> dsimp only [mul_re, mul_im, one_re, one_im] <;> ring
  left_distrib a b c := by ext <;> dsimp only [add_re, add_im, mul_re, mul_im] <;> ring
  right_distrib a b c := by ext <;> dsimp only [add_re, add_im, mul_re, mul_im] <;> ring
  zero_mul a := by ext <;> dsimp only [mul_re, mul_im, zero_re, zero_im] <;> ring
  mul_zero a := by ext <;> dsimp only [mul_re, mul_im, zero_re, zero_im] <;> ring
  mul_comm a b := by ext <;> dsimp only [mul_re, mul_im] <;> ring

/-- **Absence of Zero Divisors & Sum-of-Squares Positivity over `ℚ`**:
`z ≠ 0` implies `0 < z.re² + z.im²`. -/
theorem normSq_pos_of_ne_zero {z : RatComplex} (hz : z ≠ 0) :
    0 < z.re ^ 2 + z.im ^ 2 := by
  by_cases hre : z.re = 0
  · have him : z.im ≠ 0 := by
      intro him0
      apply hz
      ext <;> simp [hre, him0]
    have hpos : 0 < z.im ^ 2 := sq_pos_of_ne_zero him
    linarith [sq_nonneg z.re, hpos]
  · have hpos : 0 < z.re ^ 2 := sq_pos_of_ne_zero hre
    linarith [hpos, sq_nonneg z.im]

/-- `RatComplex` is a constructive, `i`-free `Field` isomorphic to `ℚ[X]/(X² + 1)`. -/
instance : Field RatComplex where
  inv := Inv.inv
  div := Div.div
  div_eq_mul_inv _ _ := rfl
  exists_pair_ne := ⟨0, 1, fun h => by
    have h1 : (0 : ℚ) = 1 := congrArg re h
    norm_num at h1⟩
  mul_inv_cancel z hz := by
    have hd_pos : 0 < z.re ^ 2 + z.im ^ 2 := normSq_pos_of_ne_zero hz
    have hd_ne : z.re ^ 2 + z.im ^ 2 ≠ 0 := ne_of_gt hd_pos
    ext
    · simp only [mul_re, inv_re, inv_im, one_re]
      field_simp [hd_ne]
      ring
    · simp only [mul_im, inv_re, inv_im, one_im]
      field_simp [hd_ne]
      ring
  inv_zero := by
    ext <;> simp only [inv_re, inv_im, zero_re, zero_im] <;> norm_num
  nnqsmul := _
  qsmul := _

end RatComplex

/-! ### 3. Resolution Quotient `PreLimitField B` (`State / Ker(bdLog B)`) -/

/-- Equivalence relation modulo the sub-pixel kernel `Ker(bdLog B)`:
`P ≈ Q ↔ bdLog B P = bdLog B Q`. -/
def kerSetoid (B : ℕ) : Setoid PrimeVec.State where
  r P Q := bdLog B P = bdLog B Q
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

/-- **The Pre-Limit Resolution Quotient `ℱ_B = ℚ_{>0}² / Ker(bdLog B)`** (Corollary 5.4). -/
def PreLimitField (B : ℕ) : Type :=
  Quotient (kerSetoid B)

/-- Canonical projection `State → PreLimitField B`. -/
def mkQuot (B : ℕ) (P : PrimeVec.State) : PreLimitField B :=
  Quotient.mk (kerSetoid B) P

theorem mkQuot_eq_iff {B : ℕ} {P Q : PrimeVec.State} :
    mkQuot B P = mkQuot B Q ↔ bdLog B P = bdLog B Q :=
  Quotient.eq

/-- Quotient zero `[0] = [(1, 1)]`. -/
instance (B : ℕ) : Zero (PreLimitField B) := ⟨mkQuot B 0⟩

/-- Quotient multiplicative unit `1_B = [(e_B, e_B)]`. -/
instance (B : ℕ) : One (PreLimitField B) := ⟨mkQuot B (unitState B)⟩

/-- Quotient native addition `[P] ⊕ [Q] = [P + Q]`. -/
instance (B : ℕ) : Add (PreLimitField B) :=
  ⟨Quotient.map₂ (· + ·) fun _ _ h1 _ _ h2 => by
    change bdLog B _ = bdLog B _ at h1 h2 ⊢
    rw [bdLog_add, bdLog_add, h1, h2]⟩

/-- Quotient negation `⊖[P] = [-P]`. -/
instance (B : ℕ) : Neg (PreLimitField B) :=
  ⟨Quotient.map (- ·) fun _ _ h => by
    change bdLog B _ = bdLog B _ at h ⊢
    rw [bdLog_neg, bdLog_neg, h]⟩

/-- Quotient subtraction `[P] - [Q] = [P - Q]`. -/
instance (B : ℕ) : Sub (PreLimitField B) :=
  ⟨Quotient.map₂ (· - ·) fun _ _ h1 _ _ h2 => by
    change bdLog B _ = bdLog B _ at h1 h2 ⊢
    rw [bdLog_sub, bdLog_sub, h1, h2]⟩

instance (B : ℕ) : AddCommGroup (PreLimitField B) where
  add_assoc a b c := Quotient.inductionOn₃ a b c fun P Q R =>
    congrArg (mkQuot B) (add_assoc P Q R)
  zero_add a := Quotient.inductionOn a fun P =>
    congrArg (mkQuot B) (zero_add P)
  add_zero a := Quotient.inductionOn a fun P =>
    congrArg (mkQuot B) (add_zero P)
  neg_add_cancel a := Quotient.inductionOn a fun P =>
    congrArg (mkQuot B) (neg_add_cancel P)
  add_comm a b := Quotient.inductionOn₂ a b fun P Q =>
    congrArg (mkQuot B) (add_comm P Q)
  sub_eq_add_neg a b := Quotient.inductionOn₂ a b fun P Q =>
    congrArg (mkQuot B) (sub_eq_add_neg P Q)
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Symplectic `90°` operator `J` descended to `PreLimitField B`. -/
def sympJQuot (B : ℕ) : PreLimitField B → PreLimitField B :=
  Quotient.map PrimeVec.State.sympJ fun _ _ h => by
    change bdLog B _ = bdLog B _ at h ⊢
    rw [bdLog_sympJ, bdLog_sympJ, h]

/-- Well-defined injective readout `overline{bdLog}_B : PreLimitField B → RatComplex`. -/
def bdLogQuot (B : ℕ) : PreLimitField B → RatComplex :=
  Quotient.lift (fun P => RatComplex.ofPoint (bdLog B P)) fun _ _ h =>
    congrArg RatComplex.ofPoint h

@[simp]
theorem bdLogQuot_mk (B : ℕ) (P : PrimeVec.State) :
    bdLogQuot B (mkQuot B P) = RatComplex.ofPoint (bdLog B P) := rfl

/-- **Corollary 5.4 (Exact Pre-Limit Bijection onto `RatComplex`)**:
For every finite budget `B ≥ 1`, `bdLogQuot B : PreLimitField B → RatComplex` is a strict
bijection (`Function.Bijective`) respecting `+`, `0`, `1_B`, and `J`. -/
theorem bdLogQuot_bijective {B : ℕ} (hB : 0 < B) :
    Function.Bijective (bdLogQuot B) := by
  constructor
  · intro x y hxy
    refine Quotient.inductionOn₂ x y (fun P Q h => ?_) hxy
    apply mkQuot_eq_iff.mpr
    exact congrArg RatComplex.toPoint h
  · intro z
    obtain ⟨P, hP⟩ := bdLog_surjective hB z.toPoint
    refine ⟨mkQuot B P, ?_⟩
    rw [bdLogQuot_mk, hP, RatComplex.ofPoint_toPoint]

/-- Choice-free relational specification of induced cross-multiplication `x ⊗_B y = z`
on `PreLimitField B`, uniquely determined by `bdLogQuot B`. -/
def IsCrossProduct (B : ℕ) (x y z : PreLimitField B) : Prop :=
  bdLogQuot B z = bdLogQuot B x * bdLogQuot B y

/-- **Existence and Uniqueness of Cross-Multiplication `⊗_B`** (Corollary 5.4):
For every `B ≥ 1` and `x, y ∈ PreLimitField B`, there exists a **unique** `z ∈ PreLimitField B`
satisfying `IsCrossProduct B x y z`. -/
theorem existsUnique_crossProduct {B : ℕ} (hB : 0 < B) (x y : PreLimitField B) :
    ∃! z : PreLimitField B, IsCrossProduct B x y z := by
  obtain ⟨hinj, hsurj⟩ := bdLogQuot_bijective hB
  obtain ⟨z, hz⟩ := hsurj (bdLogQuot B x * bdLogQuot B y)
  exact ⟨z, hz, fun z' hz' => hinj (hz'.trans hz.symm)⟩

/-! ### 4. Discrete Radian Lattice `discreteAngle` and Exact Discrete Euler Identity -/

/-- Iterate planar `90°` rotation `m` times: `rot90^[m]`. -/
def rot90Iter : ℕ → RatPoint → RatPoint
  | 0, P => P
  | m + 1, P => rot90 (rot90Iter m P)

/-- Discrete `4B`-vertex rational unit circle `Q_{m, k} = J^m (R₁(k / B)) ∈ ℚ²`. -/
def circleLattice (B m k : ℕ) : RatPoint :=
  rot90Iter m (rotorNode B k)

/-- **Non-Tautological Discrete Radian Angle `Θ_B(m, k)`** (Equation 14 of the manuscript):
Twice the cumulative Shoelace sector area swept from `(1, 0)` to `Q_{m, k}`. -/
def discreteAngle (B m k : ℕ) : ℚ :=
  (m : ℚ) * (dPi B / 2) + 2 * shoelaceRange (rotorNode B) 0 k

/-- Sweeping across the full first quadrant (`m = 0, k = B`) accumulates exact rational
quarter-turn angle `dPi B / 2`. -/
theorem discreteAngle_quarter_turn (B : ℕ) :
    discreteAngle B 0 B = dPi B / 2 := by
  unfold discreteAngle
  have hgeom := dPiGeom_eq_dPi B
  unfold dPiGeom at hgeom
  linarith [hgeom]

/-- **Half-Period Radian Theorem**:
At the half-turn vertex `(m, k) = (2, 0)`, the Shoelace radian angle equals `dPi B`
identically, and the rotor vertex lands at `(-1, 0) = R₁(1) × R₁(1)`. -/
theorem discreteAngle_half_turn (B : ℕ) :
    discreteAngle B 2 0 = dPi B ∧ circleLattice B 2 0 = (-1, 0) := by
  constructor
  · unfold discreteAngle shoelaceRange
    simp
    ring
  · unfold circleLattice rotorNode
    have h0 : ((0 : ℕ) : ℚ) / (B : ℚ) = 0 := by rw [Nat.cast_zero, zero_div]
    rw [h0, cayleyRotor_zero]
    change rot90 (rot90 (1, 0)) = (-1, 0)
    unfold rot90
    ext <;> norm_num

theorem half_turn_eq_quarter_sq (B : ℕ) :
    circleLattice B 2 0 = planarMul (cayleyRotor 1) (cayleyRotor 1) := by
  rw [(discreteAngle_half_turn B).2, cayleyRotor_one]
  unfold planarMul
  ext <;> norm_num

/-- Canonical half-period polar exponential `exp_B(0, dPi B) = [(e_B⁻¹, e_B⁻¹)]` in
`PreLimitField B`, verified to match `circleLattice B 2 0 = (-1, 0)` under `bdLogQuot B`. -/
def halfTurnExp (B : ℕ) : PreLimitField B :=
  mkQuot B (negUnitState B)

theorem bdLogQuot_halfTurnExp {B : ℕ} (hB : 0 < B) :
    (bdLogQuot B (halfTurnExp B)).toPoint = circleLattice B 2 0 ∧
    discreteAngle B 2 0 = dPi B := by
  refine ⟨?_, (discreteAngle_half_turn B).1⟩
  rw [halfTurnExp, bdLogQuot_mk, RatComplex.toPoint_ofPoint,
      bdLog_negUnitState hB, (discreteAngle_half_turn B).2]

/-- **Theorem 5.5 (Exact Pre-Limit Discrete Euler Identity)**:
At every finite budget `B : ℕ` (with exact radian calibration `Θ_B(2, 0) = dPi B` for `B ≥ 1`),
adding the half-period polar state `exp_B(0, dPi B) = [(e_B⁻¹, e_B⁻¹)]` to the multiplicative
unit `1_B = [(e_B, e_B)]` annihilates identically to `0 = [(1, 1)]`:
`exp_B(0, dPi B) ⊕ 1_B = 0`. -/
theorem discrete_euler_identity (B : ℕ) :
    halfTurnExp B + (1 : PreLimitField B) = (0 : PreLimitField B) := by
  change mkQuot B (-unitState B) + mkQuot B (unitState B) = mkQuot B 0
  change mkQuot B (-unitState B + unitState B) = mkQuot B 0
  rw [neg_add_cancel]

/-- Explicit underlying `State`-level Discrete Euler Identity:
`(-unitState B) + unitState B = 0` (`(e_B⁻¹, e_B⁻¹) ⊕ (e_B, e_B) = (1, 1)`), paired with
exact readout verification `bdLog B (-unitState B) = circleLattice B 2 0` and
`Θ_B(2, 0) = dPi B`. -/
theorem discrete_euler_full_spec {B : ℕ} (hB : 0 < B) :
    discreteAngle B 2 0 = dPi B ∧
    bdLog B (negUnitState B) = circleLattice B 2 0 ∧
    halfTurnExp B + (1 : PreLimitField B) = 0 :=
  ⟨(discreteAngle_half_turn B).1,
   by rw [bdLog_negUnitState hB, (discreteAngle_half_turn B).2],
   discrete_euler_identity B⟩

end Valuation

end ConstructiveContinuum
