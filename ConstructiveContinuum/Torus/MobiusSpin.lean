/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Torus.OddModular

/-!
# Möbius Horizon Twist and Fermionic `4π` Spinor Holonomy (`MobiusSpin`)

File path: `ConstructiveContinuum/Torus/MobiusSpin.lean`

This file formalizes Section 4.3(3) and Section 9.1(2) of the manuscript:
1. **Balanced Minimal-Word Representative**: Every `a ∈ OddCircle B` corresponds bijectively
   to a unique signed exponent `toBalanced a ∈ [-B, B] ⊂ ℤ` minimizing word length `|z| ≤ B`.
2. **Horizon Crossing Sign Flip**: At the positive horizon boundary `+B`, advancing one step
   yields `toBalanced (+B + 1) = -B` (`p^B · p = p^(B+1) ≡ p^(-B)`), preserving minimal word
   norm `|-B| = |+B| = B` while reversing signed orientation.
3. **Spinor Double-Cover (`4π` Periodicity)**: Tracking orientation parity across the horizon
   cut equips `OddCircle B` with a nontrivial `ℤ₂`-spin bundle `SpinState B` where one full
   circuit (`2B + 1` steps, `2π` phase) flips spin parity, and two full circuits (`4B + 2`
   steps, `4π` phase) restore the identity.
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Torus

namespace OddCircle

/-- Map a residue `a ∈ OddCircle B` (`{0, ..., 2B}`) to its unique minimal-word signed
representative in `[-B, B]`: values `0 .. B` remain positive, while `B + 1 .. 2B` wrap to
`(a.val : ℤ) - (2B + 1) ∈ [-B, -1]`. -/
def toBalanced {B : ℕ} (a : OddCircle B) : ℤ :=
  if a.val ≤ B then (a.val : ℤ) else (a.val : ℤ) - (2 * (B : ℤ) + 1)

/-- Inverse map reconstructing `OddCircle B` from a balanced integer `z ∈ [-B, B]`. -/
def ofBalanced (B : ℕ) (z : ℤ) (hz : -(B : ℤ) ≤ z ∧ z ≤ (B : ℤ)) : OddCircle B :=
  ⟨if 0 ≤ z then z.toNat else (z + (2 * (B : ℤ) + 1)).toNat, by
    unfold oddMod
    split <;> omega⟩

/-- Minimal modular word norm `|toBalanced a| ∈ {0, ..., B}`. -/
def minWordNorm {B : ℕ} (a : OddCircle B) : ℕ :=
  (toBalanced a).natAbs

theorem toBalanced_of_le {B : ℕ} {a : OddCircle B} (hle : a.val ≤ B) :
    toBalanced a = (a.val : ℤ) := by
  unfold toBalanced
  split
  · rfl
  · next hn => exact absurd hle hn

theorem toBalanced_of_gt {B : ℕ} {a : OddCircle B} (hgt : ¬a.val ≤ B) :
    toBalanced a = (a.val : ℤ) - (2 * (B : ℤ) + 1) := by
  unfold toBalanced
  split
  · next hy => exact absurd hy hgt
  · rfl

theorem val_ofBalanced_of_nonneg {B : ℕ} {z : ℤ} (hz : -(B : ℤ) ≤ z ∧ z ≤ (B : ℤ))
    (h0 : 0 ≤ z) : (ofBalanced B z hz).val = z.toNat := by
  change (if 0 ≤ z then z.toNat else (z + (2 * (B : ℤ) + 1)).toNat) = z.toNat
  split
  · rfl
  · next hn => exact absurd h0 hn

theorem val_ofBalanced_of_neg {B : ℕ} {z : ℤ} (hz : -(B : ℤ) ≤ z ∧ z ≤ (B : ℤ))
    (h0 : ¬0 ≤ z) : (ofBalanced B z hz).val = (z + (2 * (B : ℤ) + 1)).toNat := by
  change (if 0 ≤ z then z.toNat else (z + (2 * (B : ℤ) + 1)).toNat) =
    (z + (2 * (B : ℤ) + 1)).toNat
  split
  · next hy => exact absurd hy h0
  · rfl

/-- Every balanced representative lies strictly inside the horizon interval `[-B, B]`. -/
theorem toBalanced_bounds {B : ℕ} (a : OddCircle B) :
    -(B : ℤ) ≤ toBalanced a ∧ toBalanced a ≤ (B : ℤ) := by
  have hlt := a.val_lt
  unfold toBalanced
  split <;> omega

/-- Consequently, the minimal word norm never exceeds `B`. -/
theorem minWordNorm_le {B : ℕ} (a : OddCircle B) : minWordNorm a ≤ B := by
  have hb := toBalanced_bounds a
  unfold minWordNorm
  omega

/-- `toBalanced` and `ofBalanced` form an exact bijection between `OddCircle B` and `[-B, B]`. -/
@[simp]
theorem ofBalanced_toBalanced {B : ℕ} (a : OddCircle B) :
    ofBalanced B (toBalanced a) (toBalanced_bounds a) = a := by
  have hlt := a.val_lt
  ext
  by_cases hle : a.val ≤ B
  · have h0 : 0 ≤ toBalanced a := by
      rw [toBalanced_of_le hle]
      omega
    rw [val_ofBalanced_of_nonneg _ h0, toBalanced_of_le hle]
    omega
  · have h0 : ¬0 ≤ toBalanced a := by
      rw [toBalanced_of_gt hle]
      omega
    rw [val_ofBalanced_of_neg _ h0, toBalanced_of_gt hle]
    omega

@[simp]
theorem toBalanced_ofBalanced {B : ℕ} (z : ℤ) (hz : -(B : ℤ) ≤ z ∧ z ≤ (B : ℤ)) :
    toBalanced (ofBalanced B z hz) = z := by
  by_cases h0 : 0 ≤ z
  · have hle : (ofBalanced B z hz).val ≤ B := by
      rw [val_ofBalanced_of_nonneg hz h0]
      omega
    rw [toBalanced_of_le hle, val_ofBalanced_of_nonneg hz h0]
    omega
  · have hgt : ¬(ofBalanced B z hz).val ≤ B := by
      rw [val_ofBalanced_of_neg hz h0]
      omega
    rw [toBalanced_of_gt hgt, val_ofBalanced_of_neg hz h0]
    omega

/-- The positive horizon boundary state `+B` in `OddCircle B`. -/
def posHorizon (B : ℕ) : OddCircle B := ⟨B, by unfold oddMod; omega⟩

/-- The negative horizon boundary state `-B` (`= -posHorizon B`, equal to `B + 1` for `B > 0`). -/
def negHorizon (B : ℕ) : OddCircle B := -posHorizon B

@[simp]
theorem val_posHorizon (B : ℕ) : (posHorizon B).val = B := rfl

theorem val_negHorizon_zero : (negHorizon 0).val = 0 := rfl

theorem val_negHorizon_of_pos {B : ℕ} (hB : 0 < B) : (negHorizon B).val = B + 1 := by
  unfold negHorizon
  rw [val_neg, val_posHorizon]
  split <;> omega

@[simp]
theorem toBalanced_posHorizon (B : ℕ) : toBalanced (posHorizon B) = (B : ℤ) := by
  have hle : (posHorizon B).val ≤ B := Nat.le_refl B
  rw [toBalanced_of_le hle, val_posHorizon]

@[simp]
theorem toBalanced_negHorizon (B : ℕ) : toBalanced (negHorizon B) = -(B : ℤ) := by
  by_cases hB0 : B = 0
  · subst hB0
    have hle : (negHorizon 0).val ≤ 0 := by rw [val_negHorizon_zero]
    rw [toBalanced_of_le hle, val_negHorizon_zero]
    omega
  · have hBpos : 0 < B := by omega
    have hgt : ¬(negHorizon B).val ≤ B := by
      rw [val_negHorizon_of_pos hBpos]
      omega
    rw [toBalanced_of_gt hgt, val_negHorizon_of_pos hBpos]
    omega

/-- **Möbius Horizon Crossing Theorem** (Section 4.3(3)):
Stepping forward by `+1` from the positive horizon `+B` wraps directly onto the negative
horizon `-B` (`p^B · p = p^(B+1) ≡ p^(-B)`). -/
theorem posHorizon_step_eq_negHorizon (B : ℕ) :
    posHorizon B + oneStep B = negHorizon B := by
  ext
  by_cases hB0 : B = 0
  · subst hB0
    rfl
  · have hBpos : 0 < B := by omega
    rw [val_add, val_posHorizon, val_negHorizon_of_pos hBpos]
    change (B + 1 % (2 * B + 1)) % (2 * B + 1) = B + 1
    have h1 : 1 % (2 * B + 1) = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    exact Nat.mod_eq_of_lt (by omega)

/-- **Word-Norm Conservation with Orientation Reversal across the Horizon**:
Crossing from `+B` to `+B + 1` preserves minimal word norm (`B = B`) while negating the
balanced exponent (`-(+B) = -B`). -/
theorem horizon_crossing_norm_and_sign (B : ℕ) :
    minWordNorm (posHorizon B + oneStep B) = minWordNorm (posHorizon B) ∧
    toBalanced (posHorizon B + oneStep B) = -toBalanced (posHorizon B) := by
  rw [posHorizon_step_eq_negHorizon]
  unfold minWordNorm
  rw [toBalanced_negHorizon, toBalanced_posHorizon]
  constructor <;> omega

end OddCircle

/-! ### Spinor Double-Cover and `4π` Fermionic Periodicity -/

/-- Spinor state on the `ℤ₂` double cover of `OddCircle B`: pairs a base position `pos` on the
discrete circle with a boolean spinor sheet `sheet` that flips
whenever stepping across `+B → -B`. -/
@[ext]
structure SpinState (B : ℕ) where
  /-- Base position on `OddCircle B`. -/
  pos : OddCircle B
  /-- Spinor parity sheet (`false` = `+1` sheet, `true` = `-1` flipped sheet). -/
  sheet : Bool
  deriving DecidableEq, Repr

/-- Canonical origin spinor state `(pos = 0, sheet = b)` at budget `B`. -/
def SpinState.origin (B : ℕ) (b : Bool) : SpinState B where
  pos := 0
  sheet := b

/-- Advance a `SpinState` by `+1` step along the circle: if `pos` crosses the horizon cut `B`,
the spinor sheet undergoes a Möbius sign flip (`!s.sheet`). -/
def spinStep {B : ℕ} (s : SpinState B) : SpinState B where
  pos := s.pos + OddCircle.oneStep B
  sheet := if s.pos.val = B then !s.sheet else s.sheet

@[simp]
theorem spinStep_pos {B : ℕ} (s : SpinState B) :
    (spinStep s).pos = s.pos + OddCircle.oneStep B := rfl

@[simp]
theorem spinStep_sheet {B : ℕ} (s : SpinState B) :
    (spinStep s).sheet = if s.pos.val = B then !s.sheet else s.sheet := rfl

/-- Iterate `spinStep` `n` times. -/
def spinIter {B : ℕ} : ℕ → SpinState B → SpinState B
  | 0, s => s
  | n + 1, s => spinIter n (spinStep s)

theorem val_oneStep_of_pos {B : ℕ} (hB : 0 < B) : (OddCircle.oneStep B).val = 1 :=
  Nat.mod_eq_of_lt (by unfold oddMod; omega)

/-- Auxiliary lemma tracking exact position and sheet when stepping `r` remaining steps
to complete the circle `2B + 1` (for `B > 0`). -/
theorem spinIter_from_val {B : ℕ} (hB : 0 < B) (r : ℕ) (hr : r ≤ 2 * B + 1) (b : Bool)
    (hpos : (2 * B + 1) - r < 2 * B + 1) :
    spinIter r (⟨⟨(2 * B + 1) - r, hpos⟩, b⟩ : SpinState B) =
      SpinState.origin B (if B < r then !b else b) := by
  induction r generalizing b with
  | zero => omega
  | succ m ih =>
    unfold spinIter
    by_cases hm0 : m = 0
    · subst hm0
      unfold spinIter
      apply SpinState.ext
      · apply OddCircle.ext
        rw [spinStep_pos, OddCircle.val_add, val_oneStep_of_pos hB]
        change ((2 * B + 1 - 1) + 1) % (2 * B + 1) = 0
        have hsum : (2 * B + 1 - 1) + 1 = 2 * B + 1 := by omega
        rw [hsum, Nat.mod_self]
      · rw [spinStep_sheet]
        change (if 2 * B + 1 - 1 = B then !b else b) = (if B < 1 then !b else b)
        split <;> split <;> first | rfl | omega
    · have hm_lt : (2 * B + 1) - m < 2 * B + 1 := by omega
      have hstep : spinStep (⟨⟨(2 * B + 1) - (m + 1), hpos⟩, b⟩ : SpinState B) =
          (⟨⟨(2 * B + 1) - m, hm_lt⟩,
            if (2 * B + 1) - (m + 1) = B then !b else b⟩ : SpinState B) := by
        apply SpinState.ext
        · apply OddCircle.ext
          rw [spinStep_pos, OddCircle.val_add, val_oneStep_of_pos hB]
          change ((2 * B + 1 - (m + 1)) + 1) % (2 * B + 1) = 2 * B + 1 - m
          have hadd : (2 * B + 1 - (m + 1)) + 1 = 2 * B + 1 - m := by omega
          rw [hadd]
          exact Nat.mod_eq_of_lt hm_lt
        · rfl
      rw [hstep, ih (by omega) _ hm_lt]
      apply SpinState.ext
      · rfl
      · change (if B < m then !(if 2 * B + 1 - (m + 1) = B then !b else b)
            else (if 2 * B + 1 - (m + 1) = B then !b else b)) =
          (if B < m + 1 then !b else b)
        split <;> split <;> split <;> cases b <;> first | rfl | omega

/-- **Single-Circuit (`2π`) Spinor Inversion Theorem**:
Starting from `SpinState.origin B b`, traversing one complete circuit of `2B + 1` steps
returns to `pos = 0` on the **inverted** spinor sheet `!b` (Fermionic `-1` holonomy). -/
theorem spinIter_one_circuit (B : ℕ) (b : Bool) :
    spinIter (2 * B + 1) (SpinState.origin B b) = SpinState.origin B (!b) := by
  by_cases hB0 : B = 0
  · subst hB0
    change spinStep (SpinState.origin 0 b) = SpinState.origin 0 (!b)
    apply SpinState.ext
    · apply OddCircle.ext
      rfl
    · change (if (0 : OddCircle 0).val = 0 then !b else b) = !b
      rfl
  · have hBpos : 0 < B := by omega
    have hpos : (2 * B + 1) - (2 * B + 1) < 2 * B + 1 := by omega
    have hmain := spinIter_from_val hBpos (2 * B + 1) (Nat.le_refl _) b hpos
    have horig : (⟨⟨(2 * B + 1) - (2 * B + 1), hpos⟩, b⟩ : SpinState B) =
        SpinState.origin B b := by
      apply SpinState.ext
      · apply OddCircle.ext
        change (2 * B + 1) - (2 * B + 1) = 0
        omega
      · rfl
    rw [horig] at hmain
    rw [hmain]
    apply SpinState.ext
    · rfl
    · change (if B < 2 * B + 1 then !b else b) = !b
      split <;> first | rfl | omega

theorem spinIter_add {B : ℕ} (m n : ℕ) (s : SpinState B) :
    spinIter (m + n) s = spinIter n (spinIter m s) := by
  induction m generalizing s with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ k ih =>
    rw [Nat.succ_add]
    exact ih (spinStep s)

/-- **Double-Circuit (`4π`) Fermionic Identity Restoration Theorem**:
Traversing two complete circuits (`2 * (2B + 1) = 4B + 2` steps) restores both the base
position `0` and the original spinor sheet `b` (`!(!b) = b`). -/
theorem spinIter_two_circuits (B : ℕ) (b : Bool) :
    spinIter (2 * (2 * B + 1)) (SpinState.origin B b) = SpinState.origin B b := by
  rw [Nat.two_mul, spinIter_add, spinIter_one_circuit, spinIter_one_circuit, Bool.not_not]

end Torus

end ConstructiveContinuum
