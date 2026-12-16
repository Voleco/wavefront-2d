/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Core.WordMetric

/-!
# Shared Computational Budget, Partition Sectors, and Perfect Cancellation

File path: `ConstructiveContinuum/Core/SharedBudget.lean`

This file formalizes the two-branch entanglement induced by a shared computational budget `B`:
1. **Filtration & Horizon**: `inFiltration B P` (`V_B`) and `inHorizon B P` (`Ω_B`).
2. **Partition Sectors**: `inSector k l P` (`L(x) = k ∧ L(w) = l`, where `B = k + l`).
3. **Algebraic Equator & Perfect Cancellation**: `isEquatorial P` (`x + w = 0`, i.e., `xw = 1`).
4. **Residual Complexity Bound & Theorem of Perfect Cancellation** (Theorem 7.2):
   `(2 * k - B).natAbs ≤ wordLen (P.x + P.w)`, and a sector `(k, B - k)` admits a state with
   `wordLen (P.x + P.w) = 0` if and only if `k = B - k` (budget strictly halved, `σ = 1/2`).
-/

@[expose] public section

namespace ConstructiveContinuum

namespace PrimeVec

namespace State

/-! ### 1. Budget Filtration, Horizon Wavefronts, and Partition Sectors -/

/-- Predicate for cumulative filtration `V_B = { P = (x, w) : L(x) + L(w) ≤ B }`. -/
def inFiltration (B : ℕ) (P : State) : Prop :=
  P.budget ≤ B

/-- Predicate for exact horizon wavefront `Ω_B = { P = (x, w) : L(x) + L(w) = B }`. -/
def inHorizon (B : ℕ) (P : State) : Prop :=
  P.budget = B

/-- Predicate for partition sector `Ω^{(k, l)} = { P = (x, w) : L(x) = k ∧ L(w) = l }`. -/
def inSector (k l : ℕ) (P : State) : Prop :=
  wordLen P.x = k ∧ wordLen P.w = l

/-- Decidability of `inFiltration` for `#eval` filtering. -/
instance (B : ℕ) (P : State) : Decidable (inFiltration B P) :=
  Nat.decLe P.budget B

/-- Decidability of `inHorizon` for `#eval` filtering. -/
instance (B : ℕ) (P : State) : Decidable (inHorizon B P) :=
  Nat.decEq P.budget B

/-- Decidability of `inSector` for `#eval` filtering. -/
instance (k l : ℕ) (P : State) : Decidable (inSector k l P) :=
  instDecidableAnd

@[simp]
theorem budget_zero : (0 : State).budget = 0 :=
  rfl

@[simp]
theorem budget_neg (P : State) : (-P).budget = P.budget := by
  change wordLen (-P.x) + wordLen (-P.w) = wordLen P.x + wordLen P.w
  rw [wordLen_neg, wordLen_neg]

/-- Monotonicity of the ascending filtration `V_{B₁} ⊆ V_{B₂}` for `B₁ ≤ B₂`. -/
theorem inFiltration_mono {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂) {P : State}
    (hP : inFiltration B₁ P) : inFiltration B₂ P := by
  unfold inFiltration at *
  omega

/-- Every sector `(k, l)` lies on the horizon `Ω_{k + l}`. -/
theorem inSector_imp_inHorizon {k l : ℕ} {P : State} (hP : inSector k l P) :
    inHorizon (k + l) P := by
  unfold inHorizon budget
  rw [hP.1, hP.2]

/-- Horizon `V_B` is closed under negation `⊖P = (x⁻¹, w⁻¹)` (Remark 3.2). -/
theorem inFiltration_neg {B : ℕ} {P : State} (hP : inFiltration B P) :
    inFiltration B (-P) := by
  unfold inFiltration at *
  rwa [budget_neg]

/-! ### 2. The Algebraic Equator and Perfect Cancellation -/

/-- Radial product `x * w` represented additively in `PrimeVec` as `P.x + P.w`. -/
def radial (P : State) : PrimeVec :=
  P.x + P.w

/-- Angular ratio `x / w` represented additively in `PrimeVec` as `P.x - P.w`. -/
def angular (P : State) : PrimeVec :=
  P.x - P.w

/-- A state lies on the **Algebraic Equator** `E₀` (`xw = 1`) iff `P.x + P.w = 0`. -/
def isEquatorial (P : State) : Prop :=
  P.radial = 0

/-- A state achieves **Perfect Cancellation** iff its radial word length vanishes: `L(xw) = 0`. -/
def hasPerfectCancellation (P : State) : Prop :=
  wordLen P.radial = 0

instance (P : State) : Decidable (isEquatorial P) :=
  inferInstanceAs (Decidable (P.radial = 0))

instance (P : State) : Decidable (hasPerfectCancellation P) :=
  Nat.decEq (wordLen P.radial) 0

/-- Perfect Cancellation is strictly equivalent to lying on the Algebraic Equator. -/
theorem hasPerfectCancellation_iff_isEquatorial (P : State) :
    hasPerfectCancellation P ↔ isEquatorial P :=
  wordLen_eq_zero_iff

/-! ### 3. Residual Complexity Lower Bound and Theorem of Perfect Cancellation -/

/-- **Topological Residue Lower Bound** (Theorem 7.2, Equation 10):
For any state `P` in sector `(k, l)`, the uncancelled radial complexity satisfies
`|k - l| ≤ L(x + w)`. When `l = B - k` (`k ≤ B`), this reads `|2k - B| ≤ L(x + w)`. -/
theorem natAbs_sub_le_wordLen_radial {k l : ℕ} {P : State} (hP : inSector k l P) :
    ((k : ℤ) - (l : ℤ)).natAbs ≤ wordLen P.radial := by
  have heq := wordLen_add_add_two_mul_cancelFactor P.x P.w
  have hceil := cancelFactor_le_min P.x P.w
  rw [hP.1, hP.2] at heq hceil
  change ((k : ℤ) - (l : ℤ)).natAbs ≤ wordLen (P.x + P.w)
  omega

/-- **Necessity of Budget Halving**:
If `P ∈ Ω^{(k, l)}` achieves Perfect Cancellation (`L(xw) = 0`), then necessarily `k = l`. -/
theorem eq_of_inSector_of_hasPerfectCancellation {k l : ℕ} {P : State}
    (hsec : inSector k l P) (hcanc : hasPerfectCancellation P) : k = l := by
  have hres := natAbs_sub_le_wordLen_radial hsec
  unfold hasPerfectCancellation at hcanc
  omega

/-- Construct a canonical equatorial state `(2^m, 2⁻ᵐ)` of exact half-budget `m`. -/
def canonicalEquatorial (m : ℕ) : State :=
  ⟨single Primes.p2 (m : ℤ), single Primes.p2 (-(m : ℤ))⟩

theorem canonicalEquatorial_inSector (m : ℕ) :
    inSector m m (canonicalEquatorial m) := by
  unfold inSector canonicalEquatorial
  simp only [wordLen_single]
  omega

theorem canonicalEquatorial_hasPerfectCancellation (m : ℕ) :
    hasPerfectCancellation (canonicalEquatorial m) := by
  rw [hasPerfectCancellation_iff_isEquatorial]
  unfold isEquatorial radial canonicalEquatorial
  ext p
  simp only [add_apply, single_apply, zero_apply]
  split <;> omega

/-- **Theorem of Perfect Cancellation (Sector Characterization)** (Theorem 7.2 (i) ↔ (iii)):
A partition sector `Ω^{(k, l)}` admits a state achieving Perfect Cancellation if and only if
the two branches receive strictly equal budget `k = l` (so total budget `B = 2k` is even and
`σ = k / (k + l) = 1/2`). -/
theorem exists_hasPerfectCancellation_iff (k l : ℕ) :
    (∃ P : State, inSector k l P ∧ hasPerfectCancellation P) ↔ k = l := by
  constructor
  · rintro ⟨P, hsec, hcanc⟩
    exact eq_of_inSector_of_hasPerfectCancellation hsec hcanc
  · intro hkl
    subst hkl
    exact ⟨canonicalEquatorial k,
      canonicalEquatorial_inSector k,
      canonicalEquatorial_hasPerfectCancellation k⟩

end State

end PrimeVec

end ConstructiveContinuum
