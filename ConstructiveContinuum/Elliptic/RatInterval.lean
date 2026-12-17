/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Verified Rational Interval Arithmetic, Coarsening, and Bisection (`RatInterval`)

File path: `ConstructiveContinuum/Elliptic/RatInterval.lean`

Purely rational (`ℚ`-valued, `Real`-free, `noncomputable`-free) interval arithmetic engine:
1. **Closed Rational Brackets (`RatInterval`)**: Exact monotone enclosures for addition,
   subtraction, signed scaling, squaring, positive/non-negative/general multiplication,
   and positive division.
2. **Dyadic Outward Coarsening (`coarsen`, `coarsenPos`)**: Caps endpoint denominators at `2^b`
   while strictly preserving `I.Subinterval (I.coarsen b)` (and `PosValid` for `coarsenPos`).
3. **Positive Floor Clamping (`clampPos`)**: Total `ℚ_{>0}`-preserving clamp.
4. **Fuel-Driven Rational Bisection (`bisectIncreasing`, `bisectDecreasing`)**: Sign-invariant
   interval contraction for monotone zero crossings over `ℚ`.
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

/-! ### 1. Verified Rational Interval Arithmetic (`RatInterval`) -/

/-- Closed rational Dedekind bracket `[lo, hi] ⊂ ℚ`. -/
structure RatInterval where
  lo : ℚ
  hi : ℚ
  deriving DecidableEq, Repr

namespace RatInterval

/-- Interval validity `lo ≤ hi`. -/
def Valid (I : RatInterval) : Prop :=
  I.lo ≤ I.hi

/-- Strictly positive valid interval `0 < lo ≤ hi`. -/
def PosValid (I : RatInterval) : Prop :=
  0 < I.lo ∧ I.lo ≤ I.hi

/-- Rational point membership `x ∈ [lo, hi]`. -/
def Contains (I : RatInterval) (x : ℚ) : Prop :=
  I.lo ≤ x ∧ x ≤ I.hi

/-- Interval nesting `I ⊆ J` (`J.lo ≤ I.lo ∧ I.hi ≤ J.hi`). -/
def Subinterval (I J : RatInterval) : Prop :=
  J.lo ≤ I.lo ∧ I.hi ≤ J.hi

/-- Width `hi - lo ∈ ℚ`. -/
def width (I : RatInterval) : ℚ :=
  I.hi - I.lo

/-- Midpoint `(lo + hi) / 2 ∈ ℚ`. -/
def midpoint (I : RatInterval) : ℚ :=
  (I.lo + I.hi) / 2

/-- Degenerate singleton interval `[q, q]`. -/
def point (q : ℚ) : RatInterval :=
  ⟨q, q⟩

/-- Convex hull `[min I.lo J.lo, max I.hi J.hi]` enclosing two intervals. -/
def hull (I J : RatInterval) : RatInterval :=
  ⟨min I.lo J.lo, max I.hi J.hi⟩

/-- Interval addition `[a, b] + [c, d] = [a + c, b + d]`. -/
def add (I J : RatInterval) : RatInterval :=
  ⟨I.lo + J.lo, I.hi + J.hi⟩

/-- Interval subtraction `[a, b] - [c, d] = [a - d, b - c]`. -/
def sub (I J : RatInterval) : RatInterval :=
  ⟨I.lo - J.hi, I.hi - J.lo⟩

/-- Non-negative scalar multiplication `c · [a, b] = [c a, c b]` (`c ≥ 0`). -/
def scalePos (c : ℚ) (I : RatInterval) : RatInterval :=
  ⟨c * I.lo, c * I.hi⟩

/-- Signed scalar multiplication `c · [a, b]`. -/
def scale (c : ℚ) (I : RatInterval) : RatInterval :=
  if 0 ≤ c then ⟨c * I.lo, c * I.hi⟩ else ⟨c * I.hi, c * I.lo⟩

/-- Interval squaring `[a, b]²` handling positive, negative, and zero-straddling brackets. -/
def sq (I : RatInterval) : RatInterval :=
  if 0 ≤ I.lo then
    ⟨I.lo ^ 2, I.hi ^ 2⟩
  else if I.hi ≤ 0 then
    ⟨I.hi ^ 2, I.lo ^ 2⟩
  else
    ⟨0, max (I.lo ^ 2) (I.hi ^ 2)⟩

/-- Positive interval multiplication `[a, b] * [c, d] = [a c, b d]` (`a, c > 0`). -/
def mulPos (I J : RatInterval) : RatInterval :=
  ⟨I.lo * J.lo, I.hi * J.hi⟩

/-- Interval multiplication for two non-negative valid intervals (`0 ≤ I.lo`, `0 ≤ J.lo`). -/
def mulNonneg (I J : RatInterval) : RatInterval :=
  let a := max I.lo 0
  let b := max I.hi a
  let c := max J.lo 0
  let d := max J.hi c
  ⟨a * c, b * d⟩

/-- Full general interval multiplication `[a, b] * [c, d]` covering arbitrary signs. -/
def mulGen (I J : RatInterval) : RatInterval :=
  let p1 := I.lo * J.lo
  let p2 := I.lo * J.hi
  let p3 := I.hi * J.lo
  let p4 := I.hi * J.hi
  ⟨min (min p1 p2) (min p3 p4), max (max p1 p2) (max p3 p4)⟩

/-- Positive interval division `[a, b] / [c, d] = [a / d, b / c]` (`a, c > 0`). -/
def divPos (I J : RatInterval) : RatInterval :=
  ⟨I.lo / J.hi, I.hi / J.lo⟩

/-- Outward dyadic coarsening `[⌊lo * 2^b⌋ / 2^b, ⌈hi * 2^b⌉ / 2^b]`:
strictly encloses `I` while keeping both endpoint denominators bounded by `2^b`. -/
def coarsen (bits : ℕ) (I : RatInterval) : RatInterval :=
  let S : ℚ := (2 : ℚ) ^ bits
  let lo_num : ℤ := ⌊I.lo * S⌋
  let hi_num : ℤ := -⌊-(I.hi * S)⌋
  ⟨(lo_num : ℚ) / S, (hi_num : ℚ) / S⟩

/-- Outward dyadic coarsening that unconditionally preserves `PosValid`:
uses `⌊lo * 2^b⌋ / 2^b` whenever strictly positive, and keeps `I.lo` otherwise. -/
def coarsenPos (bits : ℕ) (I : RatInterval) : RatInterval :=
  let S : ℚ := (2 : ℚ) ^ bits
  let lo_num : ℤ := ⌊I.lo * S⌋
  let hi_num : ℤ := -⌊-(I.hi * S)⌋
  let lo' : ℚ := if 0 < lo_num then (lo_num : ℚ) / S else I.lo
  ⟨lo', (hi_num : ℚ) / S⟩

theorem PosValid.valid {I : RatInterval} (h : I.PosValid) : I.Valid :=
  h.2

theorem PosValid.hi_pos {I : RatInterval} (h : I.PosValid) : 0 < I.hi :=
  lt_of_lt_of_le h.1 h.2

theorem width_nonneg {I : RatInterval} (h : I.Valid) : 0 ≤ I.width := by
  unfold width
  unfold Valid at h
  linarith

theorem valid_point (q : ℚ) : (point q).Valid :=
  le_refl q

theorem contains_point (q : ℚ) : (point q).Contains q :=
  ⟨le_refl q, le_refl q⟩

theorem Subinterval.trans {I J K : RatInterval}
    (hIJ : I.Subinterval J) (hJK : J.Subinterval K) : I.Subinterval K :=
  ⟨le_trans hJK.1 hIJ.1, le_trans hIJ.2 hJK.2⟩

theorem Subinterval.contains {I J : RatInterval} {x : ℚ}
    (hIJ : I.Subinterval J) (hx : I.Contains x) : J.Contains x :=
  ⟨le_trans hIJ.1 hx.1, le_trans hx.2 hIJ.2⟩

theorem PosValid.hull {I J : RatInterval} (hI : I.PosValid) (hJ : J.PosValid) :
    (I.hull J).PosValid := by
  unfold RatInterval.hull PosValid at *
  refine ⟨lt_min hI.1 hJ.1, ?_⟩
  exact le_trans (min_le_left _ _) (le_trans hI.2 (le_max_left _ _))

theorem Valid.add {I J : RatInterval} (hI : I.Valid) (hJ : J.Valid) :
    (I.add J).Valid := by
  unfold RatInterval.add Valid at *
  linarith

theorem Contains.add {I J : RatInterval} {x y : ℚ}
    (hx : I.Contains x) (hy : J.Contains y) : (I.add J).Contains (x + y) := by
  unfold RatInterval.add Contains at *
  exact ⟨by linarith, by linarith⟩

theorem Valid.sub {I J : RatInterval} (hI : I.Valid) (hJ : J.Valid) :
    (I.sub J).Valid := by
  unfold RatInterval.sub Valid at *
  linarith

theorem Contains.sub {I J : RatInterval} {x y : ℚ}
    (hx : I.Contains x) (hy : J.Contains y) : (I.sub J).Contains (x - y) := by
  unfold RatInterval.sub Contains at *
  exact ⟨by linarith, by linarith⟩

theorem PosValid.scalePos {c : ℚ} (hc : 0 < c) {I : RatInterval} (hI : I.PosValid) :
    (I.scalePos c).PosValid := by
  unfold RatInterval.scalePos PosValid at *
  exact ⟨mul_pos hc hI.1, mul_le_mul_of_nonneg_left hI.2 (le_of_lt hc)⟩

theorem Valid.scale (c : ℚ) {I : RatInterval} (hI : I.Valid) :
    (I.scale c).Valid := by
  unfold RatInterval.scale Valid at *
  by_cases hc : 0 ≤ c
  · rw [cond_pos hc]
    exact mul_le_mul_of_nonneg_left hI hc
  · rw [cond_neg hc]
    have hneg : 0 ≤ -c := by linarith
    have hm := mul_le_mul_of_nonneg_left hI hneg
    linarith

theorem Contains.scale (c : ℚ) {I : RatInterval} {x : ℚ} (hx : I.Contains x) :
    (I.scale c).Contains (c * x) := by
  unfold RatInterval.scale Contains at *
  by_cases hc : 0 ≤ c
  · rw [cond_pos hc]
    exact ⟨mul_le_mul_of_nonneg_left hx.1 hc, mul_le_mul_of_nonneg_left hx.2 hc⟩
  · rw [cond_neg hc]
    have hneg : 0 ≤ -c := by linarith
    have h1 := mul_le_mul_of_nonneg_left hx.2 hneg
    have h2 := mul_le_mul_of_nonneg_left hx.1 hneg
    exact ⟨by linarith, by linarith⟩

theorem Valid.sq {I : RatInterval} (hI : I.Valid) : I.sq.Valid := by
  unfold RatInterval.sq Valid at *
  by_cases h1 : 0 ≤ I.lo
  · rw [cond_pos h1]
    have hdiff : I.hi ^ 2 - I.lo ^ 2 = (I.hi - I.lo) * (I.hi + I.lo) := by ring
    have hnn : 0 ≤ (I.hi - I.lo) * (I.hi + I.lo) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  · rw [cond_neg h1]
    by_cases h2 : I.hi ≤ 0
    · rw [cond_pos h2]
      have hdiff : I.lo ^ 2 - I.hi ^ 2 = (I.hi - I.lo) * (-I.lo - I.hi) := by ring
      have hnn : 0 ≤ (I.hi - I.lo) * (-I.lo - I.hi) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    · rw [cond_neg h2]
      exact le_trans (sq_nonneg I.lo) (le_max_left _ _)

theorem Contains.sq {I : RatInterval} {x : ℚ} (hx : I.Contains x) :
    I.sq.Contains (x ^ 2) := by
  unfold RatInterval.sq Contains at *
  by_cases h1 : 0 ≤ I.lo
  · rw [cond_pos h1]
    have hd1 : x ^ 2 - I.lo ^ 2 = (x - I.lo) * (x + I.lo) := by ring
    have hd2 : I.hi ^ 2 - x ^ 2 = (I.hi - x) * (I.hi + x) := by ring
    have hn1 : 0 ≤ (x - I.lo) * (x + I.lo) := mul_nonneg (by linarith) (by linarith)
    have hn2 : 0 ≤ (I.hi - x) * (I.hi + x) := mul_nonneg (by linarith) (by linarith)
    exact ⟨by linarith, by linarith⟩
  · rw [cond_neg h1]
    by_cases h2 : I.hi ≤ 0
    · rw [cond_pos h2]
      have hd1 : x ^ 2 - I.hi ^ 2 = (I.hi - x) * (-x - I.hi) := by ring
      have hd2 : I.lo ^ 2 - x ^ 2 = (x - I.lo) * (-I.lo - x) := by ring
      have hn1 : 0 ≤ (I.hi - x) * (-x - I.hi) := mul_nonneg (by linarith) (by linarith)
      have hn2 : 0 ≤ (x - I.lo) * (-I.lo - x) := mul_nonneg (by linarith) (by linarith)
      exact ⟨by linarith, by linarith⟩
    · rw [cond_neg h2]
      refine ⟨sq_nonneg x, ?_⟩
      by_cases hx0 : 0 ≤ x
      · have hd : I.hi ^ 2 - x ^ 2 = (I.hi - x) * (I.hi + x) := by ring
        have hn : 0 ≤ (I.hi - x) * (I.hi + x) := mul_nonneg (by linarith) (by linarith)
        exact le_trans (by linarith) (le_max_right _ _)
      · have hd : I.lo ^ 2 - x ^ 2 = (x - I.lo) * (-I.lo - x) := by ring
        have hn : 0 ≤ (x - I.lo) * (-I.lo - x) := mul_nonneg (by linarith) (by linarith)
        exact le_trans (by linarith) (le_max_left _ _)

theorem PosValid.mulPos {I J : RatInterval} (hI : I.PosValid) (hJ : J.PosValid) :
    (I.mulPos J).PosValid := by
  unfold RatInterval.mulPos PosValid at *
  refine ⟨mul_pos hI.1 hJ.1, ?_⟩
  have hd : I.hi * J.hi - I.lo * J.lo =
      (I.hi - I.lo) * J.hi + I.lo * (J.hi - J.lo) := by ring
  have hn : 0 ≤ (I.hi - I.lo) * J.hi + I.lo * (J.hi - J.lo) :=
    add_nonneg (mul_nonneg (by linarith) (by linarith))
      (mul_nonneg (le_of_lt hI.1) (by linarith))
  linarith

theorem Contains.mulPos {I J : RatInterval} {x y : ℚ}
    (hI : I.PosValid) (hJ : J.PosValid) (hx : I.Contains x) (hy : J.Contains y) :
    (I.mulPos J).Contains (x * y) := by
  unfold RatInterval.mulPos Contains PosValid at *
  have hd1 : x * y - I.lo * J.lo = (x - I.lo) * y + I.lo * (y - J.lo) := by ring
  have hd2 : I.hi * J.hi - x * y = (I.hi - x) * J.hi + x * (J.hi - y) := by ring
  have hn1 : 0 ≤ (x - I.lo) * y + I.lo * (y - J.lo) :=
    add_nonneg (mul_nonneg (by linarith) (by linarith))
      (mul_nonneg (le_of_lt hI.1) (by linarith))
  have hn2 : 0 ≤ (I.hi - x) * J.hi + x * (J.hi - y) :=
    add_nonneg (mul_nonneg (by linarith) (by linarith))
      (mul_nonneg (by linarith) (by linarith))
  exact ⟨by linarith, by linarith⟩

theorem Valid.mulNonneg (I J : RatInterval) :
    (I.mulNonneg J).Valid ∧ 0 ≤ (I.mulNonneg J).lo := by
  unfold RatInterval.mulNonneg Valid
  dsimp only
  set a := max I.lo 0
  set b := max I.hi a
  set c := max J.lo 0
  set d := max J.hi c
  have ha : 0 ≤ a := le_max_right _ _
  have hab : a ≤ b := le_max_right _ _
  have hc : 0 ≤ c := le_max_right _ _
  have hcd : c ≤ d := le_max_right _ _
  have hd_nn : 0 ≤ d := le_trans hc hcd
  have hdiff : b * d - a * c = (b - a) * d + a * (d - c) := by ring
  have hnn : 0 ≤ (b - a) * d + a * (d - c) :=
    add_nonneg (mul_nonneg (by linarith) hd_nn) (mul_nonneg ha (by linarith))
  exact ⟨by linarith, mul_nonneg ha hc⟩

theorem Valid.mulGen (I J : RatInterval) : (I.mulGen J).Valid := by
  unfold RatInterval.mulGen Valid
  dsimp only
  exact le_trans (min_le_left _ _)
    (le_trans (min_le_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))

theorem PosValid.divPos {I J : RatInterval} (hI : I.PosValid) (hJ : J.PosValid) :
    (I.divPos J).PosValid := by
  have hJ_hi : 0 < J.hi := hJ.hi_pos
  unfold RatInterval.divPos PosValid at *
  refine ⟨div_pos hI.1 hJ_hi, ?_⟩
  rw [div_le_div_iff₀ hJ_hi hJ.1]
  have hd : I.hi * J.hi - I.lo * J.lo =
      (I.hi - I.lo) * J.hi + I.lo * (J.hi - J.lo) := by ring
  have hn : 0 ≤ (I.hi - I.lo) * J.hi + I.lo * (J.hi - J.lo) :=
    add_nonneg (mul_nonneg (by linarith) (le_of_lt hJ_hi))
      (mul_nonneg (le_of_lt hI.1) (by linarith))
  linarith

theorem Contains.divPos {I J : RatInterval} {x y : ℚ}
    (hI : I.PosValid) (hJ : J.PosValid) (hx : I.Contains x) (hy : J.Contains y) :
    (I.divPos J).Contains (x / y) := by
  have hJ_hi : 0 < J.hi := hJ.hi_pos
  have hy_pos : 0 < y := lt_of_lt_of_le hJ.1 hy.1
  unfold RatInterval.divPos Contains PosValid at *
  refine ⟨?_, ?_⟩
  · rw [div_le_div_iff₀ hJ_hi hy_pos]
    have hd : x * J.hi - I.lo * y = (x - I.lo) * J.hi + I.lo * (J.hi - y) := by ring
    have hn : 0 ≤ (x - I.lo) * J.hi + I.lo * (J.hi - y) :=
      add_nonneg (mul_nonneg (by linarith) (le_of_lt hJ_hi))
        (mul_nonneg (le_of_lt hI.1) (by linarith))
    linarith
  · rw [div_le_div_iff₀ hy_pos hJ.1]
    have hd : I.hi * y - x * J.lo = (I.hi - x) * y + x * (y - J.lo) := by ring
    have hn : 0 ≤ (I.hi - x) * y + x * (y - J.lo) :=
      add_nonneg (mul_nonneg (by linarith) (le_of_lt hy_pos))
        (mul_nonneg (by linarith) (by linarith))
    linarith

/-- `I` is unconditionally a subinterval of `I.coarsen bits`. -/
theorem subinterval_coarsen (bits : ℕ) (I : RatInterval) :
    I.Subinterval (I.coarsen bits) := by
  unfold coarsen Subinterval
  dsimp only
  set S : ℚ := (2 : ℚ) ^ bits
  have hS_pos : 0 < S := by positivity
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ hS_pos]
    exact Int.floor_le (I.lo * S)
  · rw [le_div_iff₀ hS_pos]
    have hfl : (⌊-(I.hi * S)⌋ : ℚ) ≤ -(I.hi * S) := Int.floor_le (-(I.hi * S))
    push_cast
    linarith

theorem Valid.coarsen (bits : ℕ) {I : RatInterval} (hI : I.Valid) :
    (I.coarsen bits).Valid := by
  have hsub := subinterval_coarsen bits I
  unfold Subinterval Valid at *
  linarith

theorem PosValid.coarsen_of_pos (bits : ℕ) {I : RatInterval} (hI : I.Valid)
    (hlo : 0 < (I.coarsen bits).lo) : (I.coarsen bits).PosValid :=
  ⟨hlo, hI.coarsen bits⟩

/-- `I` is unconditionally a subinterval of `I.coarsenPos bits`. -/
theorem subinterval_coarsenPos (bits : ℕ) (I : RatInterval) :
    I.Subinterval (I.coarsenPos bits) := by
  unfold coarsenPos Subinterval
  dsimp only
  set S : ℚ := (2 : ℚ) ^ bits
  have hS_pos : 0 < S := by positivity
  refine ⟨?_, ?_⟩
  · by_cases h : (0 : ℤ) < ⌊I.lo * S⌋
    · rw [cond_pos h, div_le_iff₀ hS_pos]
      exact Int.floor_le (I.lo * S)
    · rw [cond_neg h]
  · rw [le_div_iff₀ hS_pos]
    have hfl : (⌊-(I.hi * S)⌋ : ℚ) ≤ -(I.hi * S) := Int.floor_le (-(I.hi * S))
    push_cast
    linarith

theorem PosValid.coarsenPos (bits : ℕ) {I : RatInterval} (hI : I.PosValid) :
    (I.coarsenPos bits).PosValid := by
  have hsub := subinterval_coarsenPos bits I
  unfold PosValid Subinterval at *
  refine ⟨?_, le_trans hsub.1 (le_trans hI.2 hsub.2)⟩
  unfold RatInterval.coarsenPos
  dsimp only
  set S : ℚ := (2 : ℚ) ^ bits
  have hS_pos : 0 < S := by positivity
  by_cases h : (0 : ℤ) < ⌊I.lo * S⌋
  · rw [cond_pos h]
    have hq : (0 : ℚ) < (⌊I.lo * S⌋ : ℚ) := by exact_mod_cast h
    exact div_pos hq hS_pos
  · rw [cond_neg h]
    exact hI.1

end RatInterval

/-! ### 2. Positive Floor Clamping (`clampPos`) -/

/-- Clamp an interval safely into `ℚ_{>0}` with floor `ε > 0` (acting as identity whenever
the underlying mathematical invariant is strictly above `ε`, while keeping total functions). -/
def clampPos (ε : ℚ) (I : RatInterval) : RatInterval :=
  ⟨max I.lo ε, max I.hi (max I.lo ε)⟩

theorem clampPos_posValid {ε : ℚ} (hε : 0 < ε) (I : RatInterval) :
    (clampPos ε I).PosValid := by
  unfold clampPos RatInterval.PosValid
  exact ⟨lt_of_lt_of_le hε (le_max_right _ _), le_max_right _ _⟩

theorem clampPos_eq_self {ε : ℚ} {I : RatInterval} (hI : I.Valid) (hlo : ε ≤ I.lo) :
    clampPos ε I = I := by
  unfold clampPos
  unfold RatInterval.Valid at hI
  have h1 : max I.lo ε = I.lo := max_eq_left hlo
  have h2 : max I.hi I.lo = I.hi := max_eq_left hI
  cases I
  simp only [RatInterval.mk.injEq] at *
  rw [h1, h2]
  exact ⟨rfl, rfl⟩

/-! ### 3. Fuel-Driven Rational Bisection (`bisectIncreasing`, `bisectDecreasing`) -/

/-- Fuel-driven rational bisection for a monotonically increasing crossing (`f(lo) ≤ 0 ≤ f(hi)`). -/
def bisectIncreasing (f : ℚ → ℚ) : ℕ → RatInterval → RatInterval
  | 0, I => I
  | steps + 1, I =>
    let mid := I.midpoint
    if f mid ≤ 0 then
      bisectIncreasing f steps ⟨mid, I.hi⟩
    else
      bisectIncreasing f steps ⟨I.lo, mid⟩

/-- Fuel-driven rational bisection for a monotonically decreasing crossing (`f(lo) ≥ 0 ≥ f(hi)`). -/
def bisectDecreasing (f : ℚ → ℚ) : ℕ → RatInterval → RatInterval
  | 0, I => I
  | steps + 1, I =>
    let mid := I.midpoint
    if 0 ≤ f mid then
      bisectDecreasing f steps ⟨mid, I.hi⟩
    else
      bisectDecreasing f steps ⟨I.lo, mid⟩

theorem bisectIncreasing_valid_and_sub (f : ℚ → ℚ) :
    ∀ (steps : ℕ) {I : RatInterval}, I.Valid →
      (bisectIncreasing f steps I).Valid ∧ (bisectIncreasing f steps I).Subinterval I
  | 0, I, hI => ⟨hI, ⟨le_refl _, le_refl _⟩⟩
  | steps + 1, I, hI => by
    unfold bisectIncreasing
    dsimp only
    have hmid_lo : I.lo ≤ I.midpoint := by
      unfold RatInterval.midpoint
      unfold RatInterval.Valid at hI
      linarith
    have hmid_hi : I.midpoint ≤ I.hi := by
      unfold RatInterval.midpoint
      unfold RatInterval.Valid at hI
      linarith
    by_cases hm : f I.midpoint ≤ 0
    · rw [cond_pos hm]
      obtain ⟨hv, hsub⟩ :=
        bisectIncreasing_valid_and_sub f steps
          (show RatInterval.Valid ⟨I.midpoint, I.hi⟩ from hmid_hi)
      exact ⟨hv, hsub.trans ⟨hmid_lo, le_refl _⟩⟩
    · rw [cond_neg hm]
      obtain ⟨hv, hsub⟩ :=
        bisectIncreasing_valid_and_sub f steps
          (show RatInterval.Valid ⟨I.lo, I.midpoint⟩ from hmid_lo)
      exact ⟨hv, hsub.trans ⟨le_refl _, hmid_hi⟩⟩

theorem bisectIncreasing_sign_inv (f : ℚ → ℚ) :
    ∀ (steps : ℕ) {I : RatInterval}, f I.lo ≤ 0 → 0 ≤ f I.hi →
      f (bisectIncreasing f steps I).lo ≤ 0 ∧ 0 ≤ f (bisectIncreasing f steps I).hi
  | 0, _, hlo, hhi => ⟨hlo, hhi⟩
  | steps + 1, I, hlo, hhi => by
    unfold bisectIncreasing
    by_cases hm : f I.midpoint ≤ 0
    · rw [cond_pos hm]
      exact bisectIncreasing_sign_inv f steps hm hhi
    · rw [cond_neg hm]
      exact bisectIncreasing_sign_inv f steps hlo (le_of_lt (lt_of_not_ge hm))

theorem bisectDecreasing_valid_and_sub (f : ℚ → ℚ) :
    ∀ (steps : ℕ) {I : RatInterval}, I.Valid →
      (bisectDecreasing f steps I).Valid ∧ (bisectDecreasing f steps I).Subinterval I
  | 0, I, hI => ⟨hI, ⟨le_refl _, le_refl _⟩⟩
  | steps + 1, I, hI => by
    unfold bisectDecreasing
    dsimp only
    have hmid_lo : I.lo ≤ I.midpoint := by
      unfold RatInterval.midpoint
      unfold RatInterval.Valid at hI
      linarith
    have hmid_hi : I.midpoint ≤ I.hi := by
      unfold RatInterval.midpoint
      unfold RatInterval.Valid at hI
      linarith
    by_cases hm : 0 ≤ f I.midpoint
    · rw [cond_pos hm]
      obtain ⟨hv, hsub⟩ :=
        bisectDecreasing_valid_and_sub f steps
          (show RatInterval.Valid ⟨I.midpoint, I.hi⟩ from hmid_hi)
      exact ⟨hv, hsub.trans ⟨hmid_lo, le_refl _⟩⟩
    · rw [cond_neg hm]
      obtain ⟨hv, hsub⟩ :=
        bisectDecreasing_valid_and_sub f steps
          (show RatInterval.Valid ⟨I.lo, I.midpoint⟩ from hmid_lo)
      exact ⟨hv, hsub.trans ⟨le_refl _, hmid_hi⟩⟩

theorem bisectDecreasing_sign_inv (f : ℚ → ℚ) :
    ∀ (steps : ℕ) {I : RatInterval}, 0 ≤ f I.lo → f I.hi ≤ 0 →
      0 ≤ f (bisectDecreasing f steps I).lo ∧ f (bisectDecreasing f steps I).hi ≤ 0
  | 0, _, hlo, hhi => ⟨hlo, hhi⟩
  | steps + 1, I, hlo, hhi => by
    unfold bisectDecreasing
    by_cases hm : 0 ≤ f I.midpoint
    · rw [cond_pos hm]
      exact bisectDecreasing_sign_inv f steps hm hhi
    · rw [cond_neg hm]
      exact bisectDecreasing_sign_inv f steps hlo (le_of_lt (lt_of_not_ge hm))

end Elliptic

end ConstructiveContinuum
