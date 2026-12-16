/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Core.SharedBudget

/-!
# Native `i`-Free Symplectic Involution `J`

File path: `ConstructiveContinuum/Torus/SymplecticJ.lean`

This file constructs the native 90-degree symplectic rotation `J(x, w) = (w, x⁻¹)` on `State`
purely within prime-exponent arithmetic, completely without any formal imaginary unit `i`:
1. **Additive Automorphism**: `J (P + Q) = J P + J Q`.
2. **Multiplicative Origin of `-1`**: `J (J P) = -P` (`J² = ⊖Id`).
3. **Budget Conservation & Sector Duality**: `(J P).budget = P.budget`, mapping `Ω^{(k, l)}`
   bijectively onto `Ω^{(l, k)}` (Proposition 4.1).
4. **Full Equivalence with Perfect Cancellation** (Theorem 7.2):
   A sector `Ω^{(k, l)}` is `J`-invariant iff `k = l` iff it admits Perfect Cancellation.
-/

@[expose] public section

namespace ConstructiveContinuum

namespace PrimeVec

namespace State

/-- The native 90-degree symplectic operator `J(x, w) = (w, -x)` (corresponding multiplicatively
to `(x, w) ↦ (w, x⁻¹)` on `ℚ_{>0}²`), constructed without any imaginary symbol `i`. -/
def sympJ (P : State) : State :=
  ⟨P.w, -P.x⟩

@[simp]
theorem sympJ_x (P : State) : (sympJ P).x = P.w := rfl

@[simp]
theorem sympJ_w (P : State) : (sympJ P).w = -P.x := rfl

@[simp]
theorem sympJ_zero : sympJ 0 = 0 := by
  apply State.ext <;> ext p <;> rfl

/-- **Proposition 4.1(i)**: `J` is an additive homomorphism (`J(P ⊕ Q) = J(P) ⊕ J(Q)`). -/
theorem sympJ_add (P Q : State) : sympJ (P + Q) = sympJ P + sympJ Q := by
  apply State.ext
  · rfl
  · ext p
    change -(P.x p + Q.x p) = -(P.x p) + -(Q.x p)
    omega

/-- **Proposition 4.1(ii) (Purely Multiplicative Origin of `-1`)**:
Applying `J` twice yields exact additive inversion: `J(J(P)) = -P` (`(x⁻¹, w⁻¹)`). -/
@[simp]
theorem sympJ_sympJ (P : State) : sympJ (sympJ P) = -P := by
  apply State.ext
  · rfl
  · rfl

/-- Four applications of `J` restore the exact original state (`J⁴ = Id`). -/
@[simp]
theorem sympJ_iter_four (P : State) : sympJ (sympJ (sympJ (sympJ P))) = P := by
  rw [sympJ_sympJ]
  apply State.ext <;> ext p
  · change -(-(P.x p)) = P.x p
    omega
  · change -(-(P.w p)) = P.w p
    omega

/-- Action of `J` on radial and angular components:
`radial (J P) = -angular P` and `angular (J P) = radial P`, corresponding to `(U, V) ↦ (-V, U)`. -/
theorem radial_sympJ (P : State) : (sympJ P).radial = -P.angular := by
  ext p
  change P.w p + -(P.x p) = -(P.x p - P.w p)
  omega

theorem angular_sympJ (P : State) : (sympJ P).angular = P.radial := by
  ext p
  change P.w p - -(P.x p) = P.x p + P.w p
  omega

/-- **Proposition 4.1(iii) (Exact Budget Conservation)**: `B(J(P)) = B(P)`. -/
@[simp]
theorem budget_sympJ (P : State) : (sympJ P).budget = P.budget := by
  unfold budget sympJ
  rw [wordLen_neg, Nat.add_comm]

/-- **Sector Duality**: `J` maps sector `(k, l)` into dual sector `(l, k)`. -/
theorem inSector_sympJ {k l : ℕ} {P : State} (hP : inSector k l P) :
    inSector l k (sympJ P) := by
  unfold inSector sympJ at *
  rw [wordLen_neg]
  exact ⟨hP.2, hP.1⟩

/-- A partition sector `(k, l)` is **`J`-invariant** if `J` maps every state in `(k, l)`
back into `(k, l)`. -/
def sectorJInvariant (k l : ℕ) : Prop :=
  ∀ P : State, inSector k l P → inSector k l (sympJ P)

/-- Construct a witness state `(2^k, 3^l)` belonging to arbitrary sector `(k, l)`. -/
def sectorWitness (k l : ℕ) : State :=
  ⟨single Primes.p2 (k : ℤ), single Primes.p3 (l : ℤ)⟩

theorem sectorWitness_inSector (k l : ℕ) : inSector k l (sectorWitness k l) := by
  unfold inSector sectorWitness
  simp only [wordLen_single]
  omega

/-- **Unique `J`-Invariant Sector** (Proposition 4.1(iii)):
Sector `(k, l)` is `J`-invariant if and only if `k = l`. -/
theorem sectorJInvariant_iff (k l : ℕ) : sectorJInvariant k l ↔ k = l := by
  constructor
  · intro hinv
    have hw := hinv (sectorWitness k l) (sectorWitness_inSector k l)
    have hdual := inSector_sympJ (sectorWitness_inSector k l)
    have hk : wordLen (sympJ (sectorWitness k l)).x = k := hw.1
    have hl : wordLen (sympJ (sectorWitness k l)).x = l := hdual.1
    omega
  · intro hkl P hP
    subst hkl
    exact inSector_sympJ hP

/-- **Master Equivalence Theorem** (Theorem 7.2 of the manuscript):
For any partition sector `(k, l)`, admitting Perfect Cancellation is strictly equivalent
to `J`-invariance, and both hold if and only if the shared budget is strictly halved (`k = l`). -/
theorem hasPerfectCancellation_iff_sectorJInvariant (k l : ℕ) :
    (∃ P : State, inSector k l P ∧ hasPerfectCancellation P) ↔ sectorJInvariant k l := by
  rw [exists_hasPerfectCancellation_iff, sectorJInvariant_iff]

end State

end PrimeVec

end ConstructiveContinuum
