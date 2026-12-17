/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Torus.OddModular
public import ConstructiveContinuum.Clifford.ExactUnitary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Budget Clifford Harmonic Oscillator and UV-Finite Zero-Point Energy (`CliffordOscillator`)

File path: `ConstructiveContinuum/Physics/CliffordOscillator.lean`

This file reconstructs the quantum harmonic oscillator on the odd-dimensional Fock space
`CVec (oddMod B)` (`dim = 2B + 1`, matching `OddCircle B`) strictly over `ℚ`---with zero
irrational square roots (`√n`), zero ultraviolet divergences, and zero `Classical.choice`:
1. **Bargmann--Fock Rational Ladder Algebra (`raiseOp`, `lowerOp`)**:
   `raiseOp` shifts `|k⟩ ↦ |k + 1⟩` (vanishing at the horizon `k = 2B`) and `lowerOp` maps
   `|k + 1⟩ ↦ (k + 1) |k⟩` without `√n`, yielding exact diagonal occupation operators
   `lowerOp * raiseOp = diag(1, ..., 2B, 0)` and `raiseOp * lowerOp = diag(0, 1, ..., 2B)`.
2. **Exact Horizon Commutator & Anomaly-Free Zero Trace**:
   `[lowerOp, raiseOp] = diag(1, ..., 1, -2B)` reproduces `[a, a†] = 1` on every interior state
   `k < 2B` while the horizon state `2B` absorbs `-2B` so `matTrace [a, a†] = 0` identically!
3. **Half-Integer Zero-Point Energy & UV-Finite Vacuum Trace**:
   The Weyl-symmetric Hamiltonian `oscHam B ω = (ω/2)(N⁺ + N⁻)` has exact rational spectrum
   `E_k = (k + 1/2) ω` for `k < 2B` (vacuum energy `E_0 = ω / 2 > 0`), strict spectral gap,
   and exact UV-finite total mode trace `matTrace (oscHam B ω) = ofRat ((2 * B² + B) * ω)`!
4. **Closed-Form Diagonal `cayleyUnitary` & Zero-Drift Coherent Dipole Precession**:
   `cayleyUnitary τ (diagReal E)` acts mode-by-mode via `rotorComplex (-τ E_k)`, conserving all
   mode occupation probabilities `|ψ_k|²` and total energy across arbitrary steps!
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Physics

open Torus Valuation Valuation.RatComplex Horizon Clifford

/-! ### 1. Diagonal Matrix Calculus, Matrix Trace, and Fock Basis on `CVec n` -/

/-- Construct an `n × n` diagonal matrix from a rational spectrum `d : Fin n → ℚ`. -/
def diagReal {n : ℕ} (d : Fin n → ℚ) : CMat n :=
  CMat.mk fun i j => if i = j then ofRat (d i) else 0

/-- Constructive matrix trace `Tr(A) = ∑_{i=0}^{n-1} A_{i, i} ∈ RatComplex`. -/
def matTrace {n : ℕ} (A : CMat n) : RatComplex :=
  finSum fun i => A i i

/-- Canonical `k`-th orthonormal Fock number state `|k⟩ ∈ CVec n`. -/
def fockKet {n : ℕ} (k : Fin n) : CVec n :=
  fun i => if i = k then 1 else 0

/-- Matrix commutator `[A, B] = A * B - B * A`. -/
def matComm {n : ℕ} (A B : CMat n) : CMat n :=
  A * B - B * A

@[simp]
theorem diagReal_apply {n : ℕ} (d : Fin n → ℚ) (i j : Fin n) :
    diagReal d i j = if i = j then ofRat (d i) else 0 := rfl

@[simp]
theorem diagReal_diag {n : ℕ} (d : Fin n → ℚ) (i : Fin n) :
    diagReal d i i = ofRat (d i) := by simp

theorem isHermitian_diagReal {n : ℕ} (d : Fin n → ℚ) :
    IsHermitian (diagReal d) := by
  apply CMat.ext
  intro i j
  simp only [matDag_apply, diagReal_apply]
  by_cases h : j = i
  · subst h; simp
  · have h' : i ≠ j := fun heq => h heq.symm
    simp [h, h']

theorem diagReal_add {n : ℕ} (d₁ d₂ : Fin n → ℚ) :
    diagReal d₁ + diagReal d₂ = diagReal (fun i => d₁ i + d₂ i) := by
  apply CMat.ext
  intro i j
  simp only [CMat.add_apply, diagReal_apply]
  split
  · exact (ofRat_add (d₁ i) (d₂ i)).symm
  · simp

theorem diagReal_sub {n : ℕ} (d₁ d₂ : Fin n → ℚ) :
    diagReal d₁ - diagReal d₂ = diagReal (fun i => d₁ i - d₂ i) := by
  apply CMat.ext
  intro i j
  simp only [CMat.sub_apply, diagReal_apply]
  split
  · ext <;> simp [ofRat]
  · simp

theorem diagReal_smul {n : ℕ} (c : ℚ) (d : Fin n → ℚ) :
    matSmul (ofRat c) (diagReal d) = diagReal (fun i => c * d i) := by
  apply CMat.ext
  intro i j
  simp only [matSmul_apply, diagReal_apply]
  split
  · exact (ofRat_mul c (d i)).symm
  · simp

theorem diagReal_mul {n : ℕ} (d₁ d₂ : Fin n → ℚ) :
    diagReal d₁ * diagReal d₂ = diagReal (fun i => d₁ i * d₂ i) := by
  apply CMat.ext
  intro i k
  simp only [CMat.mul_apply, diagReal_apply]
  have h : (fun j : Fin n =>
      (if i = j then ofRat (d₁ i) else 0) * (if j = k then ofRat (d₂ j) else 0)) =
      (fun j : Fin n => if j = k then (if i = k then ofRat (d₁ i * d₂ k) else 0) else 0) := by
    funext j
    by_cases hjk : j = k
    · subst hjk
      by_cases hik : i = j
      · subst hik; simp [ofRat_mul]
      · simp [hik]
    · simp [hjk]
  rw [h, finSum_ite_eq]
  by_cases hik : i = k <;> simp [hik]

/-- Any two diagonal matrices commute identically! -/
theorem diagReal_comm {n : ℕ} (d₁ d₂ : Fin n → ℚ) :
    diagReal d₁ * diagReal d₂ = diagReal d₂ * diagReal d₁ := by
  rw [diagReal_mul, diagReal_mul]
  congr 1
  funext i
  exact mul_comm (d₁ i) (d₂ i)

/-- Action of `diagReal d` on any vector `ψ : CVec n`: `(diagReal d ψ)_i = ofRat (d i) * ψ_i`. -/
theorem matVec_diagReal {n : ℕ} (d : Fin n → ℚ) (ψ : CVec n) (i : Fin n) :
    matVec (diagReal d) ψ i = ofRat (d i) * ψ i := by
  unfold matVec
  have h : (fun j : Fin n => diagReal d i j * ψ j) =
      (fun j : Fin n => if i = j then ofRat (d i) * ψ j else 0) := by
    funext j
    rw [diagReal_apply]
    split <;> simp
  rw [h, finSum_ite_eq']

/-- Exact eigenvalue equation on Fock basis states:
`diagReal d |k⟩ = d_k |k⟩`. -/
theorem matVec_diagReal_fockKet {n : ℕ} (d : Fin n → ℚ) (k : Fin n) :
    matVec (diagReal d) (fockKet k) = fun i => ofRat (d k) * fockKet k i := by
  funext i
  rw [matVec_diagReal]
  unfold fockKet
  by_cases hik : i = k
  · subst hik; simp
  · simp [hik]

@[simp]
theorem vecNormSq_fockKet {n : ℕ} (k : Fin n) :
    vecNormSq (fockKet k) = 1 := by
  unfold vecNormSq fockKet
  have h : (fun i : Fin n => (if i = k then (1 : RatComplex) else 0).normSq) =
      (fun i : Fin n => if i = k then 1 else 0) := by
    funext i
    split <;> simp
  rw [h, finSum_ite_eq]

/-- Expectation value of `diagReal d` in state `ψ` is the Born-weighted rational sum
`∑_i d_i |ψ_i|²`. -/
theorem expectRat_diagReal {n : ℕ} (d : Fin n → ℚ) (ψ : CVec n) :
    expectRat (diagReal d) ψ = finSum (fun i => d i * (ψ i).normSq) := by
  have hdot : vecDot ψ (matVec (diagReal d) ψ) =
      ofRat (finSum fun i => d i * (ψ i).normSq) := by
    unfold vecDot
    rw [← finSum_ofRat]
    apply finSum_congr
    intro i
    rw [matVec_diagReal, ← mul_assoc]
    have hcomm : (ψ i).conj * ofRat (d i) * ψ i = ofRat (d i) * ((ψ i).conj * ψ i) := by ring
    rw [hcomm, conj_mul_self, ← ofRat_mul]
  unfold expectRat
  rw [hdot, ofRat_re]

@[simp]
theorem expectRat_diagReal_fockKet {n : ℕ} (d : Fin n → ℚ) (k : Fin n) :
    expectRat (diagReal d) (fockKet k) = d k := by
  rw [expectRat_diagReal]
  have h : (fun i : Fin n => d i * (fockKet k i).normSq) =
      (fun i : Fin n => if i = k then d k else 0) := by
    funext i
    unfold fockKet
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik]
  rw [h, finSum_ite_eq]

/-- **Universal Zero-Trace Commutator Identity**:
In any finite-horizon Hilbert space `CVec n`, `Tr([A, B]) = 0` holds identically, forbidding
naive infinite-dimensional `[a, a†] = I` without a horizon boundary counterterm! -/
theorem matTrace_matComm_eq_zero {n : ℕ} (A B : CMat n) :
    matTrace (matComm A B) = 0 := by
  have hswap : matTrace (A * B) = matTrace (B * A) := by
    unfold matTrace
    simp only [CMat.mul_apply]
    rw [finSum_comm]
    apply finSum_congr
    intro j
    apply finSum_congr
    intro i
    exact mul_comm (A i j) (B j i)
  unfold matTrace matComm
  have hsub : (fun i : Fin n => (A * B - B * A) i i) =
      (fun i : Fin n => (A * B) i i + -((B * A) i i)) := by
    funext i
    simp [sub_eq_add_neg]
  rw [hsub, finSum_add, finSum_neg]
  change matTrace (A * B) + -matTrace (B * A) = 0
  rw [hswap, add_neg_cancel]

/-! ### 2. Bargmann--Fock Rational Ladder Operators on `CVec (2B + 1)` -/

/-- **Square-Root-Free Creation Operator `raiseOp B`** on `CVec (oddMod B)`:
Maps `|j⟩ ↦ |j + 1⟩` for `j < 2B` and annihilates the horizon top state `|2B⟩ ↦ 0`. -/
def raiseOp (B : ℕ) : CMat (oddMod B) :=
  CMat.mk fun i j => if i.val = j.val + 1 then 1 else 0

/-- **Square-Root-Free Annihilation Operator `lowerOp B`** on `CVec (oddMod B)`:
Maps `|0⟩ ↦ 0` and `|k + 1⟩ ↦ (k + 1) |k⟩` purely rationally without `√(k + 1)`! -/
def lowerOp (B : ℕ) : CMat (oddMod B) :=
  CMat.mk fun i j => if j.val = i.val + 1 then ofRat (j.val : ℚ) else 0

/-- Interior/lowered number spectrum `N⁺_k = k` (`0, 1, ..., 2B`). -/
def numSpecLower (B : ℕ) (k : Fin (oddMod B)) : ℚ :=
  (k.val : ℚ)

/-- Shifted/raised number spectrum `N⁻_k = k + 1` for `k < 2B`, and `0` at the horizon `k = 2B`. -/
def numSpecUpper (B : ℕ) (k : Fin (oddMod B)) : ℚ :=
  if k.val < 2 * B then ((k.val + 1 : ℕ) : ℚ) else 0

/-- Exact horizon commutator spectrum: `+1` on all interior states `k < 2B`, and `-2B` at the
horizon top state `k = 2B`! -/
def commSpec (B : ℕ) (k : Fin (oddMod B)) : ℚ :=
  if k.val < 2 * B then 1 else -(2 * (B : ℚ))

/-- **Exact Product `raiseOp * lowerOp = diagReal (0, 1, ..., 2B)`**. -/
theorem raiseOp_mul_lowerOp (B : ℕ) :
    raiseOp B * lowerOp B = diagReal (numSpecLower B) := by
  apply CMat.ext
  intro i k
  rw [CMat.mul_apply, diagReal_apply]
  rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
  · have hzero : finSum (fun j : Fin (oddMod B) => raiseOp B i j * lowerOp B j k) = 0 := by
      apply finSum_eq_zero
      intro j
      unfold raiseOp lowerOp
      have hne : i.val ≠ j.val + 1 := by omega
      simp [hne]
    rw [hzero]
    by_cases hik : i = k
    · subst hik; simp [numSpecLower, hi0]
    · simp [hik]
  · let j₀ : Fin (oddMod B) := ⟨i.val - 1, by have := i.isLt; omega⟩
    have hcollapse : (fun j : Fin (oddMod B) => raiseOp B i j * lowerOp B j k) =
        (fun j : Fin (oddMod B) =>
          if j = j₀ then (if k = i then ofRat (i.val : ℚ) else 0) else 0) := by
      funext j
      unfold raiseOp lowerOp
      by_cases hjj₀ : j = j₀
      · subst hjj₀
        have hij : i.val = j₀.val + 1 := by dsimp only [j₀]; omega
        by_cases hki : k = i
        · subst hki; simp [hij]
        · have hkne : k.val ≠ j₀.val + 1 := fun heq => hki (Fin.ext (by omega))
          simp [hij, hki, hkne]
      · have hij : i.val ≠ j.val + 1 := fun heq =>
          hjj₀ (Fin.ext (by dsimp only [j₀]; omega))
        simp [hij, hjj₀]
    rw [hcollapse, finSum_ite_eq]
    by_cases hik : i = k
    · subst hik; simp [numSpecLower]
    · have hki : k ≠ i := fun heq => hik heq.symm
      simp [hik, hki]

/-- **Exact Product `lowerOp * raiseOp = diagReal (1, 2, ..., 2B, 0)`**. -/
theorem lowerOp_mul_raiseOp (B : ℕ) :
    lowerOp B * raiseOp B = diagReal (numSpecUpper B) := by
  apply CMat.ext
  intro i k
  rw [CMat.mul_apply, diagReal_apply]
  by_cases hilt : i.val < 2 * B
  · let j₀ : Fin (oddMod B) := ⟨i.val + 1, by unfold oddMod; omega⟩
    have hcollapse : (fun j : Fin (oddMod B) => lowerOp B i j * raiseOp B j k) =
        (fun j : Fin (oddMod B) =>
          if j = j₀ then (if i = k then ofRat ((i.val + 1 : ℕ) : ℚ) else 0) else 0) := by
      funext j
      unfold lowerOp raiseOp
      by_cases hjj₀ : j = j₀
      · subst hjj₀
        have hji : j₀.val = i.val + 1 := rfl
        by_cases hik : i = k
        · subst hik; simp [hji]
        · have hik_val : i.val ≠ k.val := fun heq => hik (Fin.ext heq)
          simp [hji, hik, hik_val]
      · have hji : j.val ≠ i.val + 1 := fun heq => hjj₀ (Fin.ext heq)
        simp [hji, hjj₀]
    rw [hcollapse, finSum_ite_eq]
    by_cases hik : i = k
    · subst hik; simp [numSpecUpper, hilt]
    · simp [hik]
  · have hi_eq : i.val = 2 * B := by have := i.isLt; unfold oddMod at this; omega
    have hzero : finSum (fun j : Fin (oddMod B) => lowerOp B i j * raiseOp B j k) = 0 := by
      apply finSum_eq_zero
      intro j
      unfold lowerOp
      have hj_lt : j.val < 2 * B + 1 := j.isLt
      have hne : j.val ≠ i.val + 1 := by omega
      simp [hne]
    rw [hzero]
    by_cases hik : i = k
    · subst hik; simp [numSpecUpper, hilt]
    · simp [hik]

/-- **Canonical Commutation Relation with Horizon Regularization**:
`[lowerOp B, raiseOp B] = diagReal (commSpec B)`: strictly equal to `+1` on all `2B` interior
states `0 ≤ k < 2B`, and `-2B` on the horizon boundary `k = 2B` so `Tr([a, a†]) = 0`! -/
theorem comm_lower_raise_eq (B : ℕ) :
    matComm (lowerOp B) (raiseOp B) = diagReal (commSpec B) ∧
    matTrace (matComm (lowerOp B) (raiseOp B)) = 0 := by
  refine ⟨?_, matTrace_matComm_eq_zero _ _⟩
  unfold matComm
  rw [lowerOp_mul_raiseOp, raiseOp_mul_lowerOp, diagReal_sub]
  congr 1
  funext k
  unfold numSpecUpper numSpecLower commSpec
  by_cases hk : k.val < 2 * B
  · simp only [hk, ↓reduceIte]
    push_cast
    ring
  · have hk_eq : k.val = 2 * B := by have := k.isLt; unfold oddMod at this; omega
    simp only [hk_eq, Nat.lt_irrefl, ↓reduceIte]
    push_cast
    ring

/-! ### 3. Weyl-Symmetric Clifford Oscillator Hamiltonian, Zero-Point Gap, and UV-Finite Trace -/

/-- Rational energy spectrum `oscEigen B ω k` of the Weyl-ordered oscillator `(ω/2)(N⁺ + N⁻)`:
* Interior states `k < 2B`: exact half-integer levels `(k + 1/2) * ω`;
* Horizon boundary `k = 2B`: regularized top level `B * ω`. -/
def oscEigen (B : ℕ) (ω : ℚ) (k : Fin (oddMod B)) : ℚ :=
  if k.val < 2 * B then ((k.val : ℚ) + 1 / 2) * ω else (B : ℚ) * ω

/-- **Weyl-Symmetric Finite-Budget Oscillator Hamiltonian `oscHam B ω`**:
`H_B = (ω / 2) • (raiseOp B * lowerOp B + lowerOp B * raiseOp B) ∈ CMat (2B + 1)`. -/
def oscHam (B : ℕ) (ω : ℚ) : CMat (oddMod B) :=
  matSmul (ofRat (ω / 2)) (raiseOp B * lowerOp B + lowerOp B * raiseOp B)

theorem oscHam_eq_diagReal (B : ℕ) (ω : ℚ) :
    oscHam B ω = diagReal (oscEigen B ω) := by
  unfold oscHam
  rw [raiseOp_mul_lowerOp, lowerOp_mul_raiseOp, diagReal_add, diagReal_smul]
  congr 1
  funext k
  unfold numSpecLower numSpecUpper oscEigen
  by_cases hk : k.val < 2 * B
  · simp only [hk, ↓reduceIte]
    push_cast
    ring
  · have hk_eq : k.val = 2 * B := by have := k.isLt; unfold oddMod at this; omega
    simp only [hk_eq, Nat.lt_irrefl, ↓reduceIte]
    push_cast
    ring

/-- `oscHam B ω` is strictly Hermitian (`H_B† = H_B`) for every `B : ℕ` and `ω : ℚ`. -/
theorem isHermitian_oscHam (B : ℕ) (ω : ℚ) : IsHermitian (oscHam B ω) := by
  rw [oscHam_eq_diagReal]
  exact isHermitian_diagReal (oscEigen B ω)

/-- **Exact Interior Half-Integer Spectrum (`E_k = (k + 1/2) ω`)**:
Every interior Fock state `|k⟩` (`k < 2B`) is an exact eigenstate with half-integer energy,
and at `B ≥ 1` the vacuum `|0⟩` carries exact **Zero-Point Energy `E_0 = ω / 2`**! -/
theorem oscEigen_interior {B : ℕ} (ω : ℚ) {k : Fin (oddMod B)} (hk : k.val < 2 * B) :
    oscEigen B ω k = ((k.val : ℚ) + 1 / 2) * ω ∧
    expectRat (oscHam B ω) (fockKet k) = ((k.val : ℚ) + 1 / 2) * ω := by
  have heig : oscEigen B ω k = ((k.val : ℚ) + 1 / 2) * ω := by
    unfold oscEigen
    simp only [hk, ↓reduceIte]
  refine ⟨heig, ?_⟩
  rw [oscHam_eq_diagReal, expectRat_diagReal_fockKet, heig]

theorem vacuum_zero_point_energy {B : ℕ} (hB : 1 ≤ B) (ω : ℚ) :
    expectRat (oscHam B ω) (fockKet ⟨0, oddMod_pos B⟩) = ω / 2 := by
  have hk : (⟨0, oddMod_pos B⟩ : Fin (oddMod B)).val < 2 * B := by change 0 < 2 * B; omega
  rw [(oscEigen_interior ω hk).2]
  simp
  ring

/-- **Strict Zero-Point Spectral Gap Theorem**:
For `B ≥ 1` and `ω > 0`, **every** state `ψ` satisfies `(ω / 2) * ‖ψ‖² ≤ ⟨ψ, H_B ψ⟩`!
No quantum state can fall below the vacuum zero-point energy `ω / 2`. -/
theorem zero_point_spectral_gap {B : ℕ} (hB : 1 ≤ B) {ω : ℚ} (hω : 0 ≤ ω)
    (ψ : CVec (oddMod B)) :
    (ω / 2) * vecNormSq ψ ≤ expectRat (oscHam B ω) ψ := by
  have hpointwise : ∀ k : Fin (oddMod B), ω / 2 ≤ oscEigen B ω k := fun k => by
    unfold oscEigen
    by_cases hk : k.val < 2 * B
    · simp only [hk, ↓reduceIte]
      have hk0 : (0 : ℚ) ≤ (k.val : ℚ) := Nat.cast_nonneg k.val
      nlinarith [hk0, hω]
    · simp only [hk, ↓reduceIte]
      have hB1 : (1 : ℚ) ≤ (B : ℚ) := Nat.cast_le.mpr hB
      nlinarith [hB1, hω]
  rw [oscHam_eq_diagReal, expectRat_diagReal]
  unfold vecNormSq
  rw [← finSum_mul_left]
  have hdiff : (0 : ℚ) ≤ finSum (fun i : Fin (oddMod B) =>
      (oscEigen B ω i - ω / 2) * (ψ i).normSq) := by
    apply finSum_nonneg_rat
    intro i
    exact mul_nonneg (sub_nonneg.mpr (hpointwise i)) (normSq_nonneg (ψ i))
  have hident : finSum (fun i : Fin (oddMod B) =>
      (oscEigen B ω i - ω / 2) * (ψ i).normSq) =
      finSum (fun i => oscEigen B ω i * (ψ i).normSq) -
        finSum (fun i => ω / 2 * (ψ i).normSq) := by
    have h1 : (fun i : Fin (oddMod B) => (oscEigen B ω i - ω / 2) * (ψ i).normSq) =
        (fun i => oscEigen B ω i * (ψ i).normSq + -(ω / 2 * (ψ i).normSq)) := by
      funext i; ring
    rw [h1, finSum_add, finSum_neg, sub_eq_add_neg]
  linarith [hdiff, hident]

private theorem sum_range_succ_left (n : ℕ) (g : ℕ → ℚ) :
    (Finset.range (n + 1)).sum g =
      g 0 + (Finset.range n).sum (fun k => g (k + 1)) := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring

private theorem finSum_eq_range_sum_rat :
    {n : ℕ} → (f : Fin n → ℚ) → (g : ℕ → ℚ) → (∀ i : Fin n, f i = g i.val) →
    finSum f = (Finset.range n).sum g
  | 0, _, _, _ => by simp [finSum]
  | n + 1, f, g, hfg => by
    unfold finSum
    rw [sum_range_succ_left, hfg 0]
    congr 1
    exact finSum_eq_range_sum_rat (fun j => f j.succ) (fun k => g (k + 1)) (fun j => hfg j.succ)

private theorem sum_range_half_int (M : ℕ) (ω : ℚ) :
    (Finset.range M).sum (fun k => ((k : ℚ) + 1 / 2) * ω) =
      ((M : ℚ) ^ 2 / 2) * ω := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- **Exact UV-Finite Total Vacuum Mode Sum (No `∞ - ∞` Zeta Subtraction Needed!)**:
Whereas continuum QFT diverges as `∑_{k=0}^∞ (k + 1/2) ω = ∞`, at any finite budget `B : ℕ`
the total oscillator trace across `CVec (2B + 1)` equals the exact closed-form rational
`Tr(oscHam B ω) = ofRat ((2 * B² + B) * ω)`! -/
theorem matTrace_oscHam (B : ℕ) (ω : ℚ) :
    matTrace (oscHam B ω) = ofRat ((2 * ((B : ℚ) ^ 2) + (B : ℚ)) * ω) := by
  rw [oscHam_eq_diagReal]
  unfold matTrace
  have hdiag : (fun i : Fin (oddMod B) => diagReal (oscEigen B ω) i i) =
      (fun i : Fin (oddMod B) => ofRat (oscEigen B ω i)) := by
    funext i; simp
  rw [hdiag, finSum_ofRat]
  congr 1
  let g : ℕ → ℚ := fun k => if k < 2 * B then ((k : ℚ) + 1 / 2) * ω else (B : ℚ) * ω
  rw [finSum_eq_range_sum_rat (oscEigen B ω) g (fun _ => rfl)]
  unfold oddMod
  rw [Finset.sum_range_succ]
  have hinterior : (Finset.range (2 * B)).sum g =
      (Finset.range (2 * B)).sum (fun k => ((k : ℚ) + 1 / 2) * ω) := by
    apply Finset.sum_congr rfl
    intro k hk
    simp only [g, Finset.mem_range.mp hk, ↓reduceIte]
  rw [hinterior, sum_range_half_int (2 * B) ω]
  simp only [Nat.lt_irrefl, ↓reduceIte]
  push_cast
  ring

/-! ### 4. Closed-Form Diagonal `cayleyUnitary` & Exact Coherent Dipole Evolution -/

/-- Construct an `n × n` diagonal matrix directly from `z : Fin n → RatComplex`. -/
def diagComplex {n : ℕ} (z : Fin n → RatComplex) : CMat n :=
  CMat.mk fun i j => if i = j then z i else 0

theorem diagComplex_mul {n : ℕ} (z₁ z₂ : Fin n → RatComplex) :
    diagComplex z₁ * diagComplex z₂ = diagComplex (fun i => z₁ i * z₂ i) := by
  apply CMat.ext
  intro i k
  simp only [CMat.mul_apply, diagComplex, CMat.mk_apply]
  have h : (fun j : Fin n =>
      (if i = j then z₁ i else 0) * (if j = k then z₂ j else 0)) =
      (fun j : Fin n => if j = k then (if i = k then z₁ i * z₂ k else 0) else 0) := by
    funext j
    by_cases hjk : j = k
    · subst hjk
      by_cases hik : i = j
      · subst hik; simp
      · simp [hik]
    · simp [hjk]
  rw [h, finSum_ite_eq]
  by_cases hik : i = k <;> simp [hik]

theorem matVec_diagComplex {n : ℕ} (z : Fin n → RatComplex) (ψ : CVec n) (i : Fin n) :
    matVec (diagComplex z) ψ i = z i * ψ i := by
  unfold matVec
  have h : (fun j : Fin n => diagComplex z i j * ψ j) =
      (fun j : Fin n => if i = j then z i * ψ j else 0) := by
    funext j
    simp only [diagComplex, CMat.mk_apply]
    split <;> simp
  rw [h, finSum_ite_eq']

/-- **Exact Closed-Form Diagonal Cayley Propagator**:
For any diagonal Hamiltonian `diagReal d` (in particular `oscHam B ω`), `cayleyUnitary τ`
avoids all inter-mode mixing and acts mode-by-mode via `rotorComplex (-τ * d_i)`! -/
theorem cayleyUnitary_diagReal {n : ℕ} (τ : ℚ) (d : Fin n → ℚ) :
    cayleyUnitary τ (diagReal d) =
      diagComplex (fun i => rotorComplex (-(τ * d i))) := by
  let A := skewGen τ (diagReal d)
  have hskew : IsSkewHermitian A := isSkewHermitian_skewGen τ (isHermitian_diagReal d)
  have h1_sub : 1 - A = diagComplex (fun i => (1 : RatComplex) - ofRat (τ * d i) * sympUnit) := by
    apply CMat.ext
    intro i j
    simp only [A, skewGen, CMat.sub_apply, CMat.one_apply, matSmul_apply, diagReal_apply,
      diagComplex, CMat.mk_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      congr 1
      rw [mul_comm (ofRat τ) sympUnit, mul_assoc, ← ofRat_mul, mul_comm sympUnit]
    · simp [hij]
  have h1_add : 1 + A = diagComplex (fun i => (1 : RatComplex) + ofRat (τ * d i) * sympUnit) := by
    apply CMat.ext
    intro i j
    simp only [A, skewGen, CMat.add_apply, CMat.one_apply, matSmul_apply, diagReal_apply,
      diagComplex, CMat.mk_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      congr 1
      rw [mul_comm (ofRat τ) sympUnit, mul_assoc, ← ofRat_mul, mul_comm sympUnit]
    · simp [hij]
  let invDiag := diagComplex (fun i => ((1 : RatComplex) + ofRat (τ * d i) * sympUnit)⁻¹)
  have hL : invDiag * (1 + A) = 1 := by
    rw [h1_add, diagComplex_mul]
    apply CMat.ext
    intro i j
    simp only [diagComplex, CMat.mk_apply, CMat.one_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hne : (1 : RatComplex) + ofRat (τ * d i) * sympUnit ≠ 0 := by
        intro h0
        have h1 := congrArg RatComplex.re h0
        simp [ofRat, sympUnit] at h1
      exact inv_mul_cancel₀ hne
    · simp [hij]
  have hR : (1 + A) * schurInv (1 + A) = 1 := (schurInv_one_add_skew hskew).1
  have hinv_eq : schurInv (1 + A) = invDiag := (cmat_inv_unique hL hR).symm
  change (1 - A) * schurInv (1 + A) = _
  rw [hinv_eq, h1_sub, diagComplex_mul]
  congr 1
  funext i
  exact rotorComplex_eq_cayley_neg (τ * d i)

/-- **Mode-by-Mode Occupation & Energy Conservation Across Arbitrary Steps**:
Evolving any initial superposition `ψ : CVec (oddMod B)` under `oscHam B ω` for `m : ℕ` steps:
1. Acts on each Fock amplitude `k` by exact `m`-th power rotor phase `(rotorComplex (-τ E_k))^m`;
2. Preserves **every individual Fock occupation probability** `|(ψ_m)_k|² = |ψ_k|²` (zero leakage!);
3. Conserves total probability `vecNormSq` and oscillator energy `expectRat (oscHam B ω)`! -/
theorem oscHam_evolve_exact (B : ℕ) (ω τ : ℚ) (m : ℕ) (ψ : CVec (oddMod B)) :
    let ψ_m := evolveUnitary τ (oscHam B ω) m ψ
    (∀ k : Fin (oddMod B), ψ_m k = (rotorComplex (-(τ * oscEigen B ω k))) ^ m * ψ k) ∧
    (∀ k : Fin (oddMod B), (ψ_m k).normSq = (ψ k).normSq) ∧
    vecNormSq ψ_m = vecNormSq ψ ∧
    expectRat (oscHam B ω) ψ_m = expectRat (oscHam B ω) ψ := by
  intro ψ_m
  have hH : IsHermitian (oscHam B ω) := isHermitian_oscHam B ω
  have hstep_amp : ∀ (n_step : ℕ) (φ : CVec (oddMod B)) (k : Fin (oddMod B)),
      evolveSteps (cayleyUnitary τ (oscHam B ω)) n_step φ k =
        (rotorComplex (-(τ * oscEigen B ω k))) ^ n_step * φ k := by
    intro n_step
    induction n_step with
    | zero =>
      intro φ k
      simp
    | succ s ih =>
      intro φ k
      rw [evolveSteps_succ, ih (matVec (cayleyUnitary τ (oscHam B ω)) φ) k]
      have hdiag : cayleyUnitary τ (oscHam B ω) =
          diagComplex (fun i => rotorComplex (-(τ * oscEigen B ω i))) := by
        rw [oscHam_eq_diagReal]
        exact cayleyUnitary_diagReal τ (oscEigen B ω)
      rw [hdiag, matVec_diagComplex, pow_succ, mul_assoc]
  have hamp : ∀ k : Fin (oddMod B),
      ψ_m k = (rotorComplex (-(τ * oscEigen B ω k))) ^ m * ψ k := by
    intro k
    dsimp only [ψ_m]
    rw [evolveUnitary_eq]
    exact hstep_amp m ψ k
  refine ⟨hamp, fun k => ?_, vecNormSq_evolveUnitary τ hH m ψ,
    energy_evolveUnitary_conserved τ hH m ψ⟩
  rw [hamp k, normSq_mul, normSq_pow, normSq_rotorComplex, one_pow, one_mul]

end Physics

end ConstructiveContinuum
