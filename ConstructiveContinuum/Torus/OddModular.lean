/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Core.PrimeVec

/-!
# Odd-Order Modular Circle and Exact Integer Square Roots (`OddModular`)

File path: `ConstructiveContinuum/Torus/OddModular.lean`

This file formalizes Section 4.3 of the manuscript: imposing odd-order modular periodicity
`p^(2B + 1) ≡ 1` on each prime fiber resolves the Pinched Torus singularity into a flat
**Discrete Cayley--Clifford Torus** `ℤ_{2B+1} × ℤ_{2B+1}`:
1. **Absence of 2-Torsion**: In `OddCircle B = Fin (2B + 1)`, `a + a = 0 ↔ a = 0`.
2. **Exact Integer Square Roots**: Multiplication by `B + 1` (`half`) is the exact inverse of
   doubling (`half a + half a = a`), eliminating irrational square roots and branch cuts.
3. **Orthogonal Bijection `(x, w) ↔ [q, u]`**: Exact invertible decomposition into radial
   symmetric `q = (x + w)/2` and equatorial antisymmetric `u = (x - w)/2` coordinates.
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Torus

/-- The odd modulus `M(B) = 2B + 1`, strictly positive and odd for every budget `B : ℕ`. -/
abbrev oddMod (B : ℕ) : ℕ := 2 * B + 1

theorem oddMod_pos (B : ℕ) : 0 < oddMod B := by
  unfold oddMod
  omega

/-- Single-branch discrete circle `ℤ_{2B+1}` represented constructively as `Fin (2 * B + 1)`. -/
def OddCircle (B : ℕ) : Type := Fin (oddMod B)

namespace OddCircle

instance (B : ℕ) : DecidableEq (OddCircle B) :=
  inferInstanceAs (DecidableEq (Fin (oddMod B)))

instance (B : ℕ) : Repr (OddCircle B) :=
  inferInstanceAs (Repr (Fin (oddMod B)))

/-- Underlying canonical residue in `{0, 1, ..., 2B}`. -/
def val {B : ℕ} (a : OddCircle B) : ℕ := Fin.val a

theorem val_lt {B : ℕ} (a : OddCircle B) : a.val < 2 * B + 1 := a.isLt

@[ext]
theorem ext {B : ℕ} {a b : OddCircle B} (h : a.val = b.val) : a = b :=
  Fin.ext h

/-- Additive identity `0` on `OddCircle B`. -/
def zero (B : ℕ) : OddCircle B := ⟨0, oddMod_pos B⟩

/-- Elementary generator `+1 mod (2B + 1)` on `OddCircle B`. -/
def oneStep (B : ℕ) : OddCircle B := ⟨1 % oddMod B, Nat.mod_lt 1 (oddMod_pos B)⟩

/-- Modular addition on `OddCircle B`. -/
def add {B : ℕ} (a b : OddCircle B) : OddCircle B :=
  ⟨(a.val + b.val) % oddMod B, Nat.mod_lt _ (oddMod_pos B)⟩

/-- Modular negation on `OddCircle B`. -/
def neg {B : ℕ} (a : OddCircle B) : OddCircle B :=
  ⟨if a.val = 0 then 0 else oddMod B - a.val, by
    have hlt := a.val_lt
    unfold oddMod
    split <;> omega⟩

/-- Modular subtraction on `OddCircle B`. -/
def sub {B : ℕ} (a b : OddCircle B) : OddCircle B := add a (neg b)

instance (B : ℕ) : Zero (OddCircle B) := ⟨zero B⟩
instance (B : ℕ) : Add (OddCircle B) := ⟨add⟩
instance (B : ℕ) : Neg (OddCircle B) := ⟨neg⟩
instance (B : ℕ) : Sub (OddCircle B) := ⟨sub⟩

@[simp]
theorem val_zero (B : ℕ) : (0 : OddCircle B).val = 0 := rfl

@[simp]
theorem val_add {B : ℕ} (a b : OddCircle B) :
    (a + b).val = (a.val + b.val) % (2 * B + 1) := rfl

@[simp]
theorem val_neg {B : ℕ} (a : OddCircle B) :
    (-a).val = if a.val = 0 then 0 else (2 * B + 1) - a.val := rfl

theorem add_assoc_circle {B : ℕ} (a b c : OddCircle B) : a + b + c = a + (b + c) := by
  ext
  simp only [val_add]
  rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]

theorem zero_add_circle {B : ℕ} (a : OddCircle B) : 0 + a = a := by
  ext
  have hlt := a.val_lt
  simp only [val_add, val_zero, Nat.zero_add]
  exact Nat.mod_eq_of_lt hlt

theorem add_zero_circle {B : ℕ} (a : OddCircle B) : a + 0 = a := by
  ext
  have hlt := a.val_lt
  simp only [val_add, val_zero, Nat.add_zero]
  exact Nat.mod_eq_of_lt hlt

theorem neg_add_cancel_circle {B : ℕ} (a : OddCircle B) : -a + a = 0 := by
  ext
  have hlt := a.val_lt
  simp only [val_add, val_neg, val_zero]
  split
  · next h0 => simp [h0]
  · next _ =>
    have hsum : 2 * B + 1 - a.val + a.val = 2 * B + 1 := by omega
    rw [hsum, Nat.mod_self]

theorem add_comm_circle {B : ℕ} (a b : OddCircle B) : a + b = b + a := by
  ext
  simp only [val_add, Nat.add_comm]

/-- `OddCircle B` is a constructive finite abelian group of odd order `2B + 1`. -/
instance (B : ℕ) : AddCommGroup (OddCircle B) where
  add_assoc := add_assoc_circle
  zero_add := zero_add_circle
  add_zero := add_zero_circle
  neg_add_cancel := neg_add_cancel_circle
  add_comm := add_comm_circle
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := zsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl

/-- Canonical modular projection `ℤ → OddCircle B` via integer scalar action on `oneStep B`. -/
def ofInt (B : ℕ) (z : ℤ) : OddCircle B :=
  z • oneStep B

/-! ### 1. Absence of 2-Torsion and Exact Integer Square Roots -/

/-- **Absence of 2-Torsion**: In the odd-order circle `ℤ_{2B+1}`, doubling has trivial kernel:
`a + a = 0 ↔ a = 0`. -/
theorem add_self_eq_zero_iff {B : ℕ} (a : OddCircle B) : a + a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have hval : (a.val + a.val) % (2 * B + 1) = 0 := congrArg val h
    have hlt := a.val_lt
    ext
    change a.val = 0
    by_cases ha0 : a.val = 0
    · exact ha0
    · exfalso
      by_cases hle : a.val ≤ B
      · have hmod : (a.val + a.val) % (2 * B + 1) = a.val + a.val :=
          Nat.mod_eq_of_lt (by omega)
        omega
      · have hdecomp : a.val + a.val = (a.val + a.val - (2 * B + 1)) + (2 * B + 1) := by omega
        rw [hdecomp, Nat.add_mod_right] at hval
        have hmod : (a.val + a.val - (2 * B + 1)) % (2 * B + 1) =
            a.val + a.val - (2 * B + 1) :=
          Nat.mod_eq_of_lt (by omega)
        omega
  · intro h
    rw [h]
    exact zero_add_circle 0

/-- **Exact Integer Square Root (`half`)**:
Multiplying by `B + 1` in `ℤ_{2B+1}` (corresponding to the integer power `x^(B+1)`
modulo `p^(2B+1) = 1`). -/
def half {B : ℕ} (a : OddCircle B) : OddCircle B :=
  ⟨((B + 1) * a.val) % (2 * B + 1), Nat.mod_lt _ (oddMod_pos B)⟩

/-- **Unique Square Root Theorem** (Section 4.3(1)):
`half a + half a = a` holds identically for all `a ∈ OddCircle B`. -/
@[simp]
theorem half_add_half {B : ℕ} (a : OddCircle B) : half a + half a = a := by
  ext
  have hlt := a.val_lt
  change (((B + 1) * a.val) % (2 * B + 1) + ((B + 1) * a.val) % (2 * B + 1)) %
    (2 * B + 1) = a.val
  rw [← Nat.add_mod]
  have hmul : (B + 1) * a.val + (B + 1) * a.val = a.val * (2 * B + 1) + a.val := by
    calc
      (B + 1) * a.val + (B + 1) * a.val = ((B + 1) + (B + 1)) * a.val :=
        (Nat.add_mul (B + 1) (B + 1) a.val).symm
      _ = (2 * B + 1 + 1) * a.val := by congr 1; omega
      _ = (2 * B + 1) * a.val + 1 * a.val := Nat.add_mul (2 * B + 1) 1 a.val
      _ = a.val * (2 * B + 1) + a.val := by rw [Nat.one_mul, Nat.mul_comm (2 * B + 1) a.val]
  rw [hmul, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]

@[simp]
theorem half_double {B : ℕ} (a : OddCircle B) : half (a + a) = a := by
  ext
  have hlt := a.val_lt
  change ((B + 1) * ((a.val + a.val) % (2 * B + 1))) % (2 * B + 1) = a.val
  rw [Nat.mul_mod_mod]
  have hmul : (B + 1) * (a.val + a.val) = a.val * (2 * B + 1) + a.val := by
    calc
      (B + 1) * (a.val + a.val) = (B + 1) * (2 * a.val) := by congr 1; omega
      _ = ((B + 1) * 2) * a.val := (Nat.mul_assoc (B + 1) 2 a.val).symm
      _ = (2 * B + 1 + 1) * a.val := by congr 1; omega
      _ = (2 * B + 1) * a.val + 1 * a.val := Nat.add_mul (2 * B + 1) 1 a.val
      _ = a.val * (2 * B + 1) + a.val := by rw [Nat.one_mul, Nat.mul_comm (2 * B + 1) a.val]
  rw [hmul, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]

theorem half_add {B : ℕ} (a b : OddCircle B) : half (a + b) = half a + half b := by
  ext
  change ((B + 1) * ((a.val + b.val) % (2 * B + 1))) % (2 * B + 1) =
    (((B + 1) * a.val) % (2 * B + 1) + ((B + 1) * b.val) % (2 * B + 1)) % (2 * B + 1)
  rw [Nat.mul_mod_mod, ← Nat.add_mod, ← Nat.mul_add]

theorem half_neg {B : ℕ} (a : OddCircle B) : half (-a) = -(half a) := by
  have h0 : half a + half (-a) = 0 := by
    rw [← half_add, add_neg_cancel]
    rfl
  exact eq_neg_of_add_eq_zero_right h0

theorem half_sub {B : ℕ} (a b : OddCircle B) : half (a - b) = half a - half b := by
  rw [sub_eq_add_neg, half_add, half_neg, ← sub_eq_add_neg]

end OddCircle

/-! ### 2. Single-Fiber Clifford Torus and Symmetric Coordinates `[q, u]` -/

/-- Auxiliary identity in any additive commutative group: `(a + b) + (a - b) = a + a`. -/
theorem add_add_sub_cancel {G : Type*} [AddCommGroup G] (a b : G) :
    (a + b) + (a - b) = a + a := by
  rw [sub_eq_add_neg, add_assoc, ← add_assoc b a (-b), add_comm b a, add_assoc a b (-b),
      add_neg_cancel, add_zero]

/-- Auxiliary identity in any additive commutative group: `(a + b) - (a - b) = b + b`. -/
theorem add_sub_sub_cancel {G : Type*} [AddCommGroup G] (a b : G) :
    (a + b) - (a - b) = b + b := by
  have h0 : (a - b) + (-a + b) = 0 := by
    rw [sub_eq_add_neg, add_assoc, add_comm (-a) b, ← add_assoc (-b) b (-a),
        neg_add_cancel, zero_add, add_neg_cancel]
  have hneg : -(a - b) = -a + b := (eq_neg_of_add_eq_zero_right h0).symm
  rw [sub_eq_add_neg, hneg, add_comm a b, add_assoc b a (-a + b),
      ← add_assoc a (-a) b, add_neg_cancel, zero_add]

/-- Single-prime Discrete Cayley--Clifford Torus `ℤ_{2B+1} × ℤ_{2B+1}` in branch coordinates. -/
@[ext]
structure FiberTorus (B : ℕ) where
  /-- First modular branch exponent `x mod (2B + 1)`. -/
  x : OddCircle B
  /-- Second modular branch exponent `w mod (2B + 1)`. -/
  w : OddCircle B
  deriving DecidableEq, Repr

/-- Orthogonal symmetric/antisymmetric coordinates `[q, u]` on the Discrete Clifford Torus,
where `q ≡ (xw)^(B+1)` (radial diagonal) and `u ≡ (x/w)^(B+1)` (equatorial phase). -/
@[ext]
structure SymCoords (B : ℕ) where
  /-- Symmetric radial component `q = half(x + w)`. -/
  q : OddCircle B
  /-- Antisymmetric equatorial component `u = half(x - w)`. -/
  u : OddCircle B
  deriving DecidableEq, Repr

/-- Forward orthogonal decomposition `(x, w) ↦ [q, u]` without irrational square roots. -/
def toSymCoords {B : ℕ} (T : FiberTorus B) : SymCoords B where
  q := OddCircle.half (T.x + T.w)
  u := OddCircle.half (T.x - T.w)

/-- Inverse reconstruction `[q, u] ↦ (q + u, q - u)`. -/
def ofSymCoords {B : ℕ} (S : SymCoords B) : FiberTorus B where
  x := S.q + S.u
  w := S.q - S.u

/-- **Exact Bijection Theorem (Left Inverse)**: `ofSymCoords (toSymCoords T) = T`. -/
@[simp]
theorem ofSymCoords_toSymCoords {B : ℕ} (T : FiberTorus B) :
    ofSymCoords (toSymCoords T) = T := by
  apply FiberTorus.ext
  · change OddCircle.half (T.x + T.w) + OddCircle.half (T.x - T.w) = T.x
    rw [← OddCircle.half_add, add_add_sub_cancel, OddCircle.half_double]
  · change OddCircle.half (T.x + T.w) - OddCircle.half (T.x - T.w) = T.w
    rw [← OddCircle.half_sub, add_sub_sub_cancel, OddCircle.half_double]

/-- **Exact Bijection Theorem (Right Inverse)**: `toSymCoords (ofSymCoords S) = S`. -/
@[simp]
theorem toSymCoords_ofSymCoords {B : ℕ} (S : SymCoords B) :
    toSymCoords (ofSymCoords S) = S := by
  apply SymCoords.ext
  · change OddCircle.half ((S.q + S.u) + (S.q - S.u)) = S.q
    rw [add_add_sub_cancel, OddCircle.half_double]
  · change OddCircle.half ((S.q + S.u) - (S.q - S.u)) = S.u
    rw [add_sub_sub_cancel, OddCircle.half_double]

/-- Project a global `PrimeVec.State` onto the `p`-th prime's `FiberTorus B`. -/
def projectState (B : ℕ) (p : Primes) (P : PrimeVec.State) : FiberTorus B where
  x := OddCircle.ofInt B (P.x p)
  w := OddCircle.ofInt B (P.w p)

end Torus

end ConstructiveContinuum
