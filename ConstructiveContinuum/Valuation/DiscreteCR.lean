/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Core.PrimeVec
public import ConstructiveContinuum.Valuation.Shoelace
public import Mathlib.Algebra.Group.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Generic Discrete Cauchy--Riemann Operators and Green--Shoelace SOS Identities (`DiscreteCR`)

File path: `ConstructiveContinuum/Valuation/DiscreteCR.lean`

This file formalizes Stage 0.1 of the constructive wavefront program strictly over `ℚ × ℚ`
(`RatPoint`) without `ℝ`, `ℂ`, `i`, or `noncomputable` definitions:
1. **Generic Plaquette Operators**: Parameterized over any state space `α` and forward step
   `s : α → α`, defines radial difference `radDiff`, horizon/angular difference `angDiff`,
   discrete Cauchy--Riemann operator `dbar` (`∂̄_s`), and conjugate partner `dpar` (`∂_s`),
   together with `PrimeVec` single-prime specializations (`primeStep`, `dbarState`).
2. **Inversion-Free Diagonal 4-Neighbor Laplacian**: Defines the same-parity diagonal Laplacian
   `diagLaplacian` centered at `(s x, s w)` (requiring neither invertibility of `s` nor
   divisibility), proves the exact operator factorization
   `diagLaplacian s F x w = dpar s (dbar s F) x w = dbar s (dpar s F) x w`, and deduces
   discrete harmonicity from four adjacent holomorphic plaquettes.
3. **Pure `ℚ` Green--Shoelace SOS Identities**: Proves the single-plaquette exact sum-of-squares
   identity `‖Δ_ang F‖² + ‖Δ_rad F‖² = ‖∂̄_s F‖² + 4 𝒜(F(∂□_s))`, general finite-region directed
   boundary cancellation (`exposedBoundaryEdges`), and iterated `m × n` rectangular / punctured
   Cauchy residue telescoping formulas.
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Valuation

/-! ### 1. Planar Inner Product, Scaling, and Symplectic--Wedge Duality -/

/-- Rational scalar multiplication on `RatPoint = ℚ × ℚ`: `c • (U, V) = (c * U, c * V)`. -/
def scalePoint (c : ℚ) (P : RatPoint) : RatPoint :=
  (c * P.1, c * P.2)

/-- Canonical Euclidean inner product `⟨P, Q⟩ = P.1 * Q.1 + P.2 * Q.2 ∈ ℚ`. -/
def dotPoint (P Q : RatPoint) : ℚ :=
  P.1 * Q.1 + P.2 * Q.2

@[simp] theorem scalePoint_fst (c : ℚ) (P : RatPoint) : (scalePoint c P).1 = c * P.1 := rfl
@[simp] theorem scalePoint_snd (c : ℚ) (P : RatPoint) : (scalePoint c P).2 = c * P.2 := rfl
@[simp] theorem rot90_fst (P : RatPoint) : (rot90 P).1 = -P.2 := rfl
@[simp] theorem rot90_snd (P : RatPoint) : (rot90 P).2 = P.1 := rfl

theorem rot90_add (P Q : RatPoint) : rot90 (P + Q) = rot90 P + rot90 Q := by
  ext
  · change -(P.2 + Q.2) = -P.2 + -Q.2
    ring
  · rfl

theorem rot90_sub (P Q : RatPoint) : rot90 (P - Q) = rot90 P - rot90 Q := by
  ext
  · change -(P.2 - Q.2) = -P.2 - -Q.2
    ring
  · rfl

theorem rot90_neg (P : RatPoint) : rot90 (-P) = -rot90 P := rfl

theorem nsmul_four_eq_scalePoint (P : RatPoint) : (4 : ℕ) • P = scalePoint 4 P := by
  rw [succ_nsmul, succ_nsmul, succ_nsmul, succ_nsmul, zero_nsmul]
  ext
  · change (((0 + P.1) + P.1) + P.1) + P.1 = 4 * P.1
    ring
  · change (((0 + P.2) + P.2) + P.2) + P.2 = 4 * P.2
    ring

@[simp]
theorem dotPoint_self (P : RatPoint) : dotPoint P P = normSq P := by
  unfold dotPoint normSq
  ring

theorem dotPoint_comm (P Q : RatPoint) : dotPoint P Q = dotPoint Q P := by
  unfold dotPoint
  ring

@[simp]
theorem normSq_rot90 (P : RatPoint) : normSq (rot90 P) = normSq P := by
  unfold normSq rot90
  ring

/-- Symplectic--wedge duality: `⟨P, J Q⟩ = Q ∧ P`. -/
theorem dotPoint_rot90_right (P Q : RatPoint) : dotPoint P (rot90 Q) = wedge Q P := by
  unfold dotPoint rot90 wedge
  ring

theorem normSq_sub_rot90 (G R : RatPoint) :
    normSq (G - rot90 R) = normSq G + normSq R - 2 * wedge R G := by
  unfold normSq rot90 wedge
  change (G.1 - -R.2) ^ 2 + (G.2 - R.1) ^ 2 =
    (G.1 ^ 2 + G.2 ^ 2) + (R.1 ^ 2 + R.2 ^ 2) - 2 * (R.1 * G.2 - G.1 * R.2)
  ring

theorem normSq_add_rot90 (G R : RatPoint) :
    normSq (G + rot90 R) = normSq G + normSq R + 2 * wedge R G := by
  unfold normSq rot90 wedge
  change (G.1 + -R.2) ^ 2 + (G.2 + R.1) ^ 2 =
    (G.1 ^ 2 + G.2 ^ 2) + (R.1 ^ 2 + R.2 ^ 2) + 2 * (R.1 * G.2 - G.1 * R.2)
  ring

/-- Choice-free non-negativity of `normSq P` over `ℚ`. -/
theorem normSq_nonneg (P : RatPoint) : 0 ≤ normSq P :=
  add_nonneg (rat_sq_nonneg P.1) (rat_sq_nonneg P.2)

/-- Choice-free positive-definiteness of `normSq` over `ℚ`: `normSq P = 0 ↔ P = (0, 0)`. -/
theorem normSq_eq_zero_iff (P : RatPoint) : normSq P = 0 ↔ P = (0, 0) := by
  constructor
  · intro h
    unfold normSq at h
    have h1_nonneg : 0 ≤ P.1 ^ 2 := rat_sq_nonneg P.1
    have h2_nonneg : 0 ≤ P.2 ^ 2 := rat_sq_nonneg P.2
    have h1_le : P.1 ^ 2 ≤ 0 := by
      rw [← h]
      exact le_add_of_nonneg_right h2_nonneg
    have h2_le : P.2 ^ 2 ≤ 0 := by
      rw [← h]
      exact le_add_of_nonneg_left h1_nonneg
    have h1_zero : P.1 ^ 2 = 0 := le_antisymm h1_le h1_nonneg
    have h2_zero : P.2 ^ 2 = 0 := le_antisymm h2_le h2_nonneg
    have hp1 : P.1 = 0 := by
      by_cases hp : P.1 = 0
      · exact hp
      · exact absurd h1_zero (rat_sq_ne_zero hp)
    have hp2 : P.2 = 0 := by
      by_cases hp : P.2 = 0
      · exact hp
      · exact absurd h2_zero (rat_sq_ne_zero hp)
    exact Prod.ext hp1 hp2
  · rintro rfl
    unfold normSq
    ring

@[simp]
theorem sectorStep_self (P : RatPoint) : sectorStep P P = 0 := by
  unfold sectorStep
  rw [wedge_self, mul_zero]

theorem sectorStep_skew (P Q : RatPoint) : sectorStep P Q = -sectorStep Q P := by
  unfold sectorStep
  rw [wedge_skew]
  ring

/-! ### 2. Generic Plaquette Operators (`radDiff`, `angDiff`, `dbar`, `dpar`) -/

/-- Radial diagonal difference across plaquette `□_s(x, w)`:
`Δ_{rad, s} F(x, w) = F(s x, s w) - F(x, w)`. -/
def radDiff {α : Type*} (s : α → α) (F : α → α → RatPoint) (x w : α) : RatPoint :=
  F (s x) (s w) - F x w

/-- Angular (equatorial/horizon) diagonal difference across plaquette `□_s(x, w)`:
`Δ_{ang, s} F(x, w) = F(s x, w) - F(x, s w)`. -/
def angDiff {α : Type*} (s : α → α) (F : α → α → RatPoint) (x w : α) : RatPoint :=
  F (s x) w - F x (s w)

/-- **Discrete Cauchy--Riemann (`∂̄_s`) Operator** on plaquette `□_s(x, w)`:
`∂̄_s F(x, w) = Δ_{ang, s} F(x, w) - J(Δ_{rad, s} F(x, w))`. -/
def dbar {α : Type*} (s : α → α) (F : α → α → RatPoint) (x w : α) : RatPoint :=
  angDiff s F x w - rot90 (radDiff s F x w)

/-- Conjugate discrete holomorphic partner (`∂_s`) on plaquette `□_s(x, w)`:
`∂_s F(x, w) = Δ_{ang, s} F(x, w) + J(Δ_{rad, s} F(x, w))`. -/
def dpar {α : Type*} (s : α → α) (F : α → α → RatPoint) (x w : α) : RatPoint :=
  angDiff s F x w + rot90 (radDiff s F x w)

/-- Local discrete holomorphicity on a single plaquette `□_s(x, w)`. -/
def IsDiscreteHolomorphicAt {α : Type*} (s : α → α) (F : α → α → RatPoint) (x w : α) : Prop :=
  dbar s F x w = (0, 0)

/-- Global discrete holomorphicity across all plaquettes in `α × α`. -/
def IsDiscreteHolomorphic {α : Type*} (s : α → α) (F : α → α → RatPoint) : Prop :=
  ∀ x w : α, IsDiscreteHolomorphicAt s F x w

theorem isDiscreteHolomorphicAt_iff {α : Type*} (s : α → α) (F : α → α → RatPoint) (x w : α) :
    IsDiscreteHolomorphicAt s F x w ↔ angDiff s F x w = rot90 (radDiff s F x w) :=
  sub_eq_zero

@[simp]
theorem dbar_const {α : Type*} (s : α → α) (C : RatPoint) (x w : α) :
    dbar s (fun _ _ => C) x w = (0, 0) := by
  unfold dbar angDiff radDiff rot90
  ext <;> dsimp only [Prod.fst_sub, Prod.snd_sub] <;> ring

theorem dbar_add {α : Type*} (s : α → α) (F G : α → α → RatPoint) (x w : α) :
    dbar s (fun a b => F a b + G a b) x w = dbar s F x w + dbar s G x w := by
  unfold dbar angDiff radDiff rot90
  ext <;> dsimp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> ring

theorem dbar_sub {α : Type*} (s : α → α) (F G : α → α → RatPoint) (x w : α) :
    dbar s (fun a b => F a b - G a b) x w = dbar s F x w - dbar s G x w := by
  unfold dbar angDiff radDiff rot90
  ext <;> dsimp only [Prod.fst_sub, Prod.snd_sub] <;> ring

/-- `dbar` is `RatComplex`-linear: it commutes with planar multiplication by any constant `C`. -/
theorem dbar_planarMul_const {α : Type*} (s : α → α) (C : RatPoint)
    (F : α → α → RatPoint) (x w : α) :
    dbar s (fun a b => planarMul C (F a b)) x w = planarMul C (dbar s F x w) := by
  unfold dbar angDiff radDiff rot90 planarMul
  ext <;> dsimp only [Prod.fst_sub, Prod.snd_sub] <;> ring

/-- Parallelogram polarization between `dbar` and `dpar`:
`‖∂̄_s F‖² + ‖∂_s F‖² = 2 (‖Δ_ang F‖² + ‖Δ_rad F‖²)`. -/
theorem normSq_dbar_add_normSq_dpar {α : Type*} (s : α → α) (F : α → α → RatPoint) (x w : α) :
    normSq (dbar s F x w) + normSq (dpar s F x w) =
      2 * (normSq (angDiff s F x w) + normSq (radDiff s F x w)) := by
  unfold dbar dpar
  rw [normSq_sub_rot90, normSq_add_rot90]
  ring

/-! #### `PrimeVec` Single-Prime Step Specializations -/

/-- Forward multiplicative step by a single prime `p` in `PrimeVec`: `v ↦ v + e_p`. -/
def primeStep (p : Primes) (v : PrimeVec) : PrimeVec :=
  v + PrimeVec.single p 1

theorem primeStep_injective (p : Primes) : Function.Injective (primeStep p) :=
  fun _ _ h => add_right_cancel h

theorem primeStep_step_ne (p : Primes) (v : PrimeVec) :
    primeStep p (primeStep p v) ≠ v := by
  intro h
  have hp : (primeStep p (primeStep p v)) p = v p := congrArg (fun u => u p) h
  simp only [primeStep, PrimeVec.add_apply, PrimeVec.single_eq_same] at hp
  omega

/-- Radial difference of a `State` function `G : PrimeVec.State → RatPoint` along prime `p`. -/
def radDiffState (p : Primes) (G : PrimeVec.State → RatPoint) (P : PrimeVec.State) : RatPoint :=
  radDiff (primeStep p) (fun x w => G ⟨x, w⟩) P.x P.w

/-- Angular difference of a `State` function `G : PrimeVec.State → RatPoint` along prime `p`. -/
def angDiffState (p : Primes) (G : PrimeVec.State → RatPoint) (P : PrimeVec.State) : RatPoint :=
  angDiff (primeStep p) (fun x w => G ⟨x, w⟩) P.x P.w

/-- Discrete Cauchy--Riemann operator `∂̄_p` on `PrimeVec.State` along prime `p`. -/
def dbarState (p : Primes) (G : PrimeVec.State → RatPoint) (P : PrimeVec.State) : RatPoint :=
  dbar (primeStep p) (fun x w => G ⟨x, w⟩) P.x P.w

/-! ### 3. Inversion-Free Same-Parity Diagonal 4-Neighbor Laplacian -/

/-- **Same-Parity Diagonal 4-Neighbor Laplacian `Δ_{diag, s} F(x, w)`**:
Centered at `(s x, s w)` so that no inverse step `s⁻¹` or divisibility precondition is needed:
`Δ_{diag, s} F(x, w) = (F(s²x, s²w) + F(x, w)) + (F(s²x, w) + F(x, s²w)) - 4 F(sx, sw)`. -/
def diagLaplacian {α : Type*} (s : α → α) (F : α → α → RatPoint) (x w : α) : RatPoint :=
  (F (s (s x)) (s (s w)) + F x w) + (F (s (s x)) w + F x (s (s w))) -
    scalePoint 4 (F (s x) (s w))

theorem diagLaplacian_eq_nsmul {α : Type*} (s : α → α) (F : α → α → RatPoint) (x w : α) :
    diagLaplacian s F x w =
      (F (s (s x)) (s (s w)) + F x w) + (F (s (s x)) w + F x (s (s w))) -
        (4 : ℕ) • F (s x) (s w) := by
  rw [nsmul_four_eq_scalePoint]
  rfl

/-- Explicit combination of `dbar` across the 4 plaquettes meeting at `(s x, s w)`. -/
theorem diagLaplacian_eq_four_plaquettes {α : Type*} (s : α → α)
    (F : α → α → RatPoint) (x w : α) :
    diagLaplacian s F x w =
      (dbar s F (s x) w - dbar s F x (s w)) +
        rot90 (dbar s F (s x) (s w) - dbar s F x w) := by
  unfold diagLaplacian dbar angDiff radDiff rot90 scalePoint
  ext <;> dsimp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> ring

/-- **Exact Discrete Laplace Factorization (`Δ_{diag, s} = ∂_s ∘ ∂̄_s`)**:
Zero-error discrete analogue of `4 ∂ ∂̄ = Δ`. -/
theorem diagLaplacian_eq_dpar_dbar {α : Type*} (s : α → α)
    (F : α → α → RatPoint) (x w : α) :
    diagLaplacian s F x w = dpar s (dbar s F) x w := by
  unfold dpar angDiff radDiff
  exact diagLaplacian_eq_four_plaquettes s F x w

/-- Symmetric factorization `Δ_{diag, s} = ∂̄_s ∘ ∂_s`. -/
theorem diagLaplacian_eq_dbar_dpar {α : Type*} (s : α → α)
    (F : α → α → RatPoint) (x w : α) :
    diagLaplacian s F x w = dbar s (dpar s F) x w := by
  unfold diagLaplacian dbar dpar angDiff radDiff rot90 scalePoint
  ext <;> dsimp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> ring

/-- **Local 4-Plaquette Discrete Harmonicity Theorem**:
If the four adjacent plaquettes `(x, w)`, `(s x, w)`, `(x, s w)`, `(s x, s w)` satisfy
`∂̄_s F = (0, 0)`, then the diagonal Laplacian centered at `(s x, s w)` vanishes identically. -/
theorem diagLaplacian_eq_zero_of_four_plaquettes {α : Type*} (s : α → α)
    (F : α → α → RatPoint) (x w : α)
    (h00 : IsDiscreteHolomorphicAt s F x w)
    (h10 : IsDiscreteHolomorphicAt s F (s x) w)
    (h01 : IsDiscreteHolomorphicAt s F x (s w))
    (h11 : IsDiscreteHolomorphicAt s F (s x) (s w)) :
    diagLaplacian s F x w = (0, 0) := by
  rw [diagLaplacian_eq_four_plaquettes]
  unfold IsDiscreteHolomorphicAt at h00 h10 h01 h11
  rw [h00, h10, h01, h11]
  ext <;> simp [rot90]

/-- Every globally discrete holomorphic map is identically diagonal-harmonic. -/
theorem diagLaplacian_eq_zero_of_holomorphic {α : Type*} (s : α → α)
    {F : α → α → RatPoint} (hF : IsDiscreteHolomorphic s F) (x w : α) :
    diagLaplacian s F x w = (0, 0) :=
  diagLaplacian_eq_zero_of_four_plaquettes s F x w
    (hF x w) (hF (s x) w) (hF x (s w)) (hF (s x) (s w))

/-! ### 4. Single-Plaquette Green--Shoelace SOS Identity -/

/-- Counterclockwise closed boundary chain of plaquette `□_s(x, w)` in `(U, V)` orientation:
`(x, w) → (x, s w) → (s x, s w) → (s x, w) → (x, w)`. -/
def plaquetteBoundary {α : Type*} (s : α → α) (F : α → α → RatPoint) (x w : α) :
    List RatPoint :=
  [F x w, F x (s w), F (s x) (s w), F (s x) w, F x w]

theorem chainWedgeSum_plaquetteBoundary {α : Type*} (s : α → α)
    (F : α → α → RatPoint) (x w : α) :
    chainWedgeSum (plaquetteBoundary s F x w) =
      wedge (radDiff s F x w) (angDiff s F x w) := by
  unfold plaquetteBoundary radDiff angDiff
  simp only [chainWedgeSum_cons_cons, chainWedgeSum_singleton]
  unfold wedge
  dsimp only [Prod.fst_sub, Prod.snd_sub]
  ring

/-- The Shoelace area of `∂□_s(x, w)` equals half the wedge product of its two diagonals. -/
theorem shoelaceArea_plaquetteBoundary {α : Type*} (s : α → α)
    (F : α → α → RatPoint) (x w : α) :
    shoelaceArea (plaquetteBoundary s F x w) =
      (1 / 2 : ℚ) * wedge (radDiff s F x w) (angDiff s F x w) := by
  unfold shoelaceArea
  rw [chainWedgeSum_plaquetteBoundary]

/-- **Single-Plaquette Green--Shoelace Exact SOS Identity**:
`‖Δ_ang F‖² + ‖Δ_rad F‖² = ‖∂̄_s F‖² + 4 𝒜(F(∂□_s))`. -/
theorem green_shoelace_plaquette {α : Type*} (s : α → α)
    (F : α → α → RatPoint) (x w : α) :
    normSq (angDiff s F x w) + normSq (radDiff s F x w) =
      normSq (dbar s F x w) + 4 * shoelaceArea (plaquetteBoundary s F x w) := by
  unfold dbar
  rw [normSq_sub_rot90, shoelaceArea_plaquetteBoundary]
  ring

/-- Conformal Jacobian positivity: at any discrete holomorphic plaquette, the oriented
Shoelace area equals `(1/2) ‖Δ_rad F‖² ≥ 0`. -/
theorem shoelaceArea_of_holomorphicAt {α : Type*} (s : α → α)
    {F : α → α → RatPoint} {x w : α} (h : IsDiscreteHolomorphicAt s F x w) :
    shoelaceArea (plaquetteBoundary s F x w) =
      (1 / 2 : ℚ) * normSq (radDiff s F x w) := by
  have hgs := green_shoelace_plaquette s F x w
  have hang : angDiff s F x w = rot90 (radDiff s F x w) :=
    (isDiscreteHolomorphicAt_iff s F x w).mp h
  unfold IsDiscreteHolomorphicAt at h
  rw [h, hang, normSq_rot90] at hgs
  have h0 : normSq (0, 0) = 0 := by unfold normSq; ring
  rw [h0] at hgs
  linarith

theorem shoelaceArea_nonneg_of_holomorphicAt {α : Type*} (s : α → α)
    {F : α → α → RatPoint} {x w : α} (h : IsDiscreteHolomorphicAt s F x w) :
    0 ≤ shoelaceArea (plaquetteBoundary s F x w) := by
  rw [shoelaceArea_of_holomorphicAt s h]
  exact mul_nonneg (by norm_num) (normSq_nonneg _)

/-! ### 5. Finite Plaquette Region Boundary Cancellation (`exposedBoundaryEdges`) -/

/-- Directed lattice edge `(u, v)` between two 2D vertices `u, v : α × α`. -/
abbrev DirEdge (α : Type*) : Type _ := (α × α) × (α × α)

/-- Reverse the orientation of a directed lattice edge: `(u, v) ↦ (v, u)`. -/
def DirEdge.rev {α : Type*} (e : DirEdge α) : DirEdge α :=
  (e.2, e.1)

@[simp]
theorem DirEdge.rev_rev {α : Type*} (e : DirEdge α) : e.rev.rev = e := rfl

/-- Elementary Shoelace sector area `(1/2) (F(u) ∧ F(v))` along a directed lattice edge. -/
def edgeSector {α : Type*} (F : α → α → RatPoint) (e : DirEdge α) : ℚ :=
  sectorStep (F e.1.1 e.1.2) (F e.2.1 e.2.2)

theorem edgeSector_rev {α : Type*} (F : α → α → RatPoint) (e : DirEdge α) :
    edgeSector F e.rev = -edgeSector F e :=
  sectorStep_skew _ _

/-- The 4 counterclockwise directed boundary edges of plaquette `□_s(x, w)`. -/
def plaquetteEdges {α : Type*} (s : α → α) (p : α × α) : List (DirEdge α) :=
  [ ((p.1, p.2), (p.1, s p.2))
  , ((p.1, s p.2), (s p.1, s p.2))
  , ((s p.1, s p.2), (s p.1, p.2))
  , ((s p.1, p.2), (p.1, p.2)) ]

theorem sum_plaquetteEdges_eq_shoelaceArea {α : Type*} (s : α → α)
    (F : α → α → RatPoint) (p : α × α) :
    ((plaquetteEdges s p).map (edgeSector F)).sum =
      shoelaceArea (plaquetteBoundary s F p.1 p.2) := by
  unfold plaquetteEdges plaquetteBoundary edgeSector shoelaceArea sectorStep
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    chainWedgeSum_cons_cons, chainWedgeSum_singleton]
  ring

/-- Concatenation of all directed boundary edges of a finite list of plaquettes `Ω`. -/
def rawBoundaryEdges {α : Type*} (s : α → α) : List (α × α) → List (DirEdge α)
  | [] => []
  | p :: ps => plaquetteEdges s p ++ rawBoundaryEdges s ps

/-- Exposed (unpaired) boundary edges of `Ω`: keeps only directed edges `e` whose opposite
edge `e.rev` does not appear in `rawBoundaryEdges s Ω` (cancelling all shared interior edges). -/
def exposedBoundaryEdges {α : Type*} [DecidableEq α] (s : α → α)
    (Ω : List (α × α)) : List (DirEdge α) :=
  let raw := rawBoundaryEdges s Ω
  raw.filter fun e => decide (e.rev ∉ raw)

theorem sum_rawBoundaryEdges {α : Type*} (s : α → α)
    (F : α → α → RatPoint) (Ω : List (α × α)) :
    ((rawBoundaryEdges s Ω).map (edgeSector F)).sum =
      (Ω.map fun p => shoelaceArea (plaquetteBoundary s F p.1 p.2)).sum := by
  induction Ω with
  | nil => rfl
  | cons p ps ih =>
    simp only [rawBoundaryEdges, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    rw [sum_plaquetteEdges_eq_shoelaceArea, ih]

/-! #### Constructive List Cancellation Helpers -/

private theorem list_mem_split {β : Type*} {b : β} :
    ∀ {l : List β}, b ∈ l → ∃ l₁ l₂, l = l₁ ++ b :: l₂
  | [], h => nomatch h
  | x :: xs, h => by
    rcases List.mem_cons.mp h with rfl | hxs
    · exact ⟨[], xs, rfl⟩
    · obtain ⟨l₁, l₂, rfl⟩ := list_mem_split hxs
      exact ⟨x :: l₁, l₂, rfl⟩

private theorem list_nodup_middle {β : Type*} {b : β} :
    ∀ {l₁ l₂ : List β}, (l₁ ++ b :: l₂).Nodup → (l₁ ++ l₂).Nodup ∧ b ∉ l₁ ++ l₂
  | [], l₂, h => by
    rw [List.nil_append] at h ⊢
    exact (List.nodup_cons.mp h).symm
  | x :: xs, l₂, h => by
    rw [List.cons_append, List.nodup_cons] at h
    obtain ⟨hx_not_mem, hxs⟩ := h
    obtain ⟨h_nd, hb_not_mem⟩ := list_nodup_middle hxs
    constructor
    · rw [List.cons_append, List.nodup_cons]
      refine ⟨fun hx => hx_not_mem ?_, h_nd⟩
      rw [List.mem_append] at hx ⊢
      rcases hx with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (List.mem_cons.mpr (Or.inr h2))
    · intro hb
      rcases List.mem_cons.mp hb with rfl | hb'
      · apply hx_not_mem
        rw [List.mem_append]
        exact Or.inr (List.mem_cons.mpr (Or.inl rfl))
      · exact hb_not_mem hb'

private theorem list_filter_congr {β : Type*} {p q : β → Bool} :
    ∀ {l : List β}, (∀ x ∈ l, p x = q x) → l.filter p = l.filter q
  | [], _ => rfl
  | x :: xs, h => by
    have hx : p x = q x := h x (List.mem_cons.mpr (Or.inl rfl))
    have hxs : xs.filter p = xs.filter q :=
      list_filter_congr fun y hy => h y (List.mem_cons.mpr (Or.inr hy))
    simp only [List.filter_cons, hx, hxs]

private theorem decide_iff_eq {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    decide P = decide Q := by
  by_cases hp : P
  · rw [decide_eq_true hp, decide_eq_true (h.mp hp)]
  · rw [decide_eq_false hp, decide_eq_false (fun hq => hp (h.mpr hq))]

private theorem list_nodup_append_disj {β : Type*} :
    ∀ {l₁ l₂ : List β}, l₁.Nodup → l₂.Nodup → (∀ x ∈ l₁, x ∉ l₂) → (l₁ ++ l₂).Nodup
  | [], _, _, h2, _ => h2
  | x :: xs, l₂, h1, h2, hdisj => by
    rw [List.nodup_cons] at h1
    rw [List.cons_append, List.nodup_cons]
    refine ⟨?_, list_nodup_append_disj h1.2 h2 fun y hy =>
      hdisj y (List.mem_cons.mpr (Or.inr hy))⟩
    intro hx
    rw [List.mem_append] at hx
    rcases hx with hxs | hl2
    · exact h1.1 hxs
    · exact hdisj x (List.mem_cons.mpr (Or.inl rfl)) hl2

/-- Abstract involution pair-cancellation lemma for `Nodup` lists over `ℚ`. -/
theorem sum_map_eq_sum_filter_rev {β : Type*} [DecidableEq β]
    (rev : β → β) (hrev : ∀ e, rev (rev e) = e)
    (wt : β → ℚ) (hwt : ∀ e, wt (rev e) = -wt e) :
    ∀ (n : ℕ) (L : List β), L.length ≤ n → L.Nodup →
      (L.map wt).sum = ((L.filter fun e => decide (rev e ∉ L)).map wt).sum
  | 0, L, hlen, _ => by
    cases L with
    | nil => rfl
    | cons _ _ => simp at hlen
  | n + 1, L, hlen, hnd => by
    cases L with
    | nil => rfl
    | cons a tl =>
      obtain ⟨ha_not_tl, htl_nd⟩ := List.nodup_cons.mp hnd
      have htl_len : tl.length ≤ n := by simp at hlen; omega
      by_cases hrev_mem : rev a ∈ a :: tl
      · rcases List.mem_cons.mp hrev_mem with h_self | h_in_tl
        · have hwt0 : wt a = 0 := by
            have hw := hwt a
            rw [h_self] at hw
            linarith
          have hhead : decide (rev a ∉ a :: tl) = false :=
            decide_eq_false (not_not.mpr hrev_mem)
          have hcongr : tl.filter (fun e => decide (rev e ∉ a :: tl)) =
              tl.filter (fun e => decide (rev e ∉ tl)) := by
            apply list_filter_congr
            intro x hx
            apply decide_iff_eq
            constructor
            · intro hnot hmem
              exact hnot (List.mem_cons.mpr (Or.inr hmem))
            · intro hnot hmem
              rcases List.mem_cons.mp hmem with hxa | hxtl
              · have hx_eq : x = a := by
                  rw [← hrev x, hxa, h_self]
                exact ha_not_tl (hx_eq ▸ hx)
              · exact hnot hxtl
          simp only [List.map_cons, List.sum_cons, hwt0, zero_add,
            List.filter_cons, hhead]
          rw [hcongr]
          exact sum_map_eq_sum_filter_rev rev hrev wt hwt n tl htl_len htl_nd
        · obtain ⟨l₁, l₂, rfl⟩ := list_mem_split h_in_tl
          obtain ⟨htl'_nd, hreva_not_tl'⟩ := list_nodup_middle htl_nd
          have ha_not_tl' : a ∉ l₁ ++ l₂ := by
            intro ha'
            apply ha_not_tl
            rw [List.mem_append] at ha' ⊢
            rcases ha' with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (List.mem_cons.mpr (Or.inr h2))
          have htl'_len : (l₁ ++ l₂).length ≤ n := by
            simp only [List.length_append, List.length_cons] at htl_len ⊢
            omega
          have hlhs : ((a :: (l₁ ++ rev a :: l₂)).map wt).sum =
              ((l₁ ++ l₂).map wt).sum := by
            simp only [List.map_cons, List.map_append, List.sum_cons, List.sum_append, hwt a]
            ring
          let P : β → Bool := fun e => decide (rev e ∉ a :: (l₁ ++ rev a :: l₂))
          have hPa : P a = false := decide_eq_false (not_not.mpr hrev_mem)
          have hPreva : P (rev a) = false := by
            apply decide_eq_false
            rw [not_not, hrev a]
            exact List.mem_cons.mpr (Or.inl rfl)
          have hfilt_drop : (a :: (l₁ ++ rev a :: l₂)).filter P = (l₁ ++ l₂).filter P := by
            simp [List.filter_append, hPa, hPreva]
          have hcongr : (l₁ ++ l₂).filter P =
              (l₁ ++ l₂).filter (fun e => decide (rev e ∉ l₁ ++ l₂)) := by
            apply list_filter_congr
            intro x hx
            apply decide_iff_eq
            constructor
            · intro hnot hmem
              apply hnot
              rw [List.mem_cons, List.mem_append]
              rw [List.mem_append] at hmem
              rcases hmem with h1 | h2
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (List.mem_cons.mpr (Or.inr h2)))
            · intro hnot hmem
              rcases List.mem_cons.mp hmem with hxa | hrest
              · have hx_eq : x = rev a := by rw [← hrev x, hxa]
                exact hreva_not_tl' (hx_eq ▸ hx)
              · rw [List.mem_append] at hrest
                rcases hrest with h1 | hcons
                · exact hnot (List.mem_append.mpr (Or.inl h1))
                · rcases List.mem_cons.mp hcons with hxreva | h2
                  · have hx_eq : x = a := by rw [← hrev x, hxreva, hrev a]
                    exact ha_not_tl' (hx_eq ▸ hx)
                  · exact hnot (List.mem_append.mpr (Or.inr h2))
          rw [hlhs, hfilt_drop, hcongr]
          exact sum_map_eq_sum_filter_rev rev hrev wt hwt n (l₁ ++ l₂) htl'_len htl'_nd
      · have hhead : decide (rev a ∉ a :: tl) = true := decide_eq_true hrev_mem
        have hreva_not_tl : rev a ∉ tl := fun hm =>
          hrev_mem (List.mem_cons.mpr (Or.inr hm))
        have hcongr : tl.filter (fun e => decide (rev e ∉ a :: tl)) =
            tl.filter (fun e => decide (rev e ∉ tl)) := by
          apply list_filter_congr
          intro x hx
          apply decide_iff_eq
          constructor
          · intro hnot hmem
            exact hnot (List.mem_cons.mpr (Or.inr hmem))
          · intro hnot hmem
            rcases List.mem_cons.mp hmem with hxa | hxtl
            · have hx_eq : x = rev a := by rw [← hrev x, hxa]
              exact hreva_not_tl (hx_eq ▸ hx)
            · exact hnot hxtl
        simp only [List.map_cons, List.sum_cons, List.filter_cons, hhead, ↓reduceIte]
        rw [hcongr, sum_map_eq_sum_filter_rev rev hrev wt hwt n tl htl_len htl_nd]

theorem step_ne_self_of_step_step_ne {α : Type*} {s : α → α}
    (hs_no2 : ∀ x : α, s (s x) ≠ x) (x : α) : s x ≠ x := by
  intro h
  apply hs_no2 x
  rw [h, h]

theorem plaquetteEdges_nodup {α : Type*} {s : α → α}
    (hs_no2 : ∀ x : α, s (s x) ≠ x) (p : α × α) :
    (plaquetteEdges s p).Nodup := by
  have hs_no1 := step_ne_self_of_step_step_ne hs_no2
  unfold plaquetteEdges
  rw [List.nodup_cons]
  refine ⟨?_, ?_⟩
  · intro h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h12 | h13 | h14
    · exact hs_no1 p.1 (congrArg (fun e => e.2.1) h12).symm
    · exact hs_no1 p.1 (congrArg (fun e => e.1.1) h13).symm
    · exact hs_no1 p.1 (congrArg (fun e => e.1.1) h14).symm
  · rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h23 | h24
      · exact hs_no1 p.1 (congrArg (fun e => e.1.1) h23).symm
      · exact hs_no1 p.1 (congrArg (fun e => e.1.1) h24).symm
    · rw [List.nodup_cons]
      refine ⟨?_, List.nodup_singleton _⟩
      intro h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      exact hs_no1 p.2 (congrArg (fun e => e.1.2) h)

/-- Distinct plaquettes never emit the same directed edge when `s` is injective and 2-cycle-free. -/
theorem eq_of_mem_plaquetteEdges {α : Type*} {s : α → α}
    (hs_inj : Function.Injective s) (hs_no2 : ∀ x : α, s (s x) ≠ x)
    {p₁ p₂ : α × α} {e : DirEdge α}
    (h1 : e ∈ plaquetteEdges s p₁) (h2 : e ∈ plaquetteEdges s p₂) :
    p₁ = p₂ := by
  have hs_no1 := step_ne_self_of_step_step_ne hs_no2
  unfold plaquetteEdges at h1 h2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
  rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with h | h | h | h
  · exact Prod.ext (congrArg (fun u => u.1.1) h) (congrArg (fun u => u.1.2) h)
  · exfalso; exact hs_no1 p₂.1 (by
      have a := congrArg (fun u => u.1.1) h
      have b := congrArg (fun u => u.2.1) h
      exact b.symm.trans a)
  · exfalso
    have hw1 : p₁.2 = s p₂.2 := congrArg (fun u => u.1.2) h
    have hw2 : s p₁.2 = p₂.2 := congrArg (fun u => u.2.2) h
    exact hs_no2 p₂.2 (by rw [← hw1, hw2])
  · exfalso; exact hs_no1 p₂.1 (by
      have a := congrArg (fun u => u.1.1) h
      have b := congrArg (fun u => u.2.1) h
      exact a.symm.trans b)
  · exfalso; exact hs_no1 p₁.1 (by
      have a := congrArg (fun u => u.1.1) h
      have b := congrArg (fun u => u.2.1) h
      exact b.trans a.symm)
  · exact Prod.ext (congrArg (fun u => u.1.1) h) (hs_inj (congrArg (fun u => u.1.2) h))
  · exfalso; exact hs_no1 p₁.1 (by
      have a := congrArg (fun u => u.1.1) h
      have b := congrArg (fun u => u.2.1) h
      exact b.trans a.symm)
  · exfalso
    have hx1 : p₁.1 = s p₂.1 := congrArg (fun u => u.1.1) h
    have hx2 : s p₁.1 = p₂.1 := congrArg (fun u => u.2.1) h
    exact hs_no2 p₂.1 (by rw [← hx1, hx2])
  · exfalso
    have hw1 : s p₁.2 = p₂.2 := congrArg (fun u => u.1.2) h
    have hw2 : p₁.2 = s p₂.2 := congrArg (fun u => u.2.2) h
    exact hs_no2 p₁.2 (by rw [hw1, ← hw2])
  · exfalso; exact hs_no1 p₂.1 (by
      have a := congrArg (fun u => u.1.1) h
      have b := congrArg (fun u => u.2.1) h
      exact b.symm.trans a)
  · exact Prod.ext (hs_inj (congrArg (fun u => u.1.1) h)) (congrArg (fun u => u.2.2) h)
  · exfalso; exact hs_no1 p₂.1 (by
      have a := congrArg (fun u => u.1.1) h
      have b := congrArg (fun u => u.2.1) h
      exact a.symm.trans b)
  · exfalso; exact hs_no1 p₁.1 (by
      have a := congrArg (fun u => u.1.1) h
      have b := congrArg (fun u => u.2.1) h
      exact a.trans b.symm)
  · exfalso
    have hx1 : s p₁.1 = p₂.1 := congrArg (fun u => u.1.1) h
    have hx2 : p₁.1 = s p₂.1 := congrArg (fun u => u.2.1) h
    exact hs_no2 p₁.1 (by rw [hx1, ← hx2])
  · exfalso; exact hs_no1 p₁.1 (by
      have a := congrArg (fun u => u.1.1) h
      have b := congrArg (fun u => u.2.1) h
      exact a.trans b.symm)
  · exact Prod.ext (congrArg (fun u => u.2.1) h) (congrArg (fun u => u.2.2) h)

theorem mem_rawBoundaryEdges {α : Type*} (s : α → α) {e : DirEdge α} :
    ∀ {Ω : List (α × α)}, e ∈ rawBoundaryEdges s Ω ↔ ∃ p ∈ Ω, e ∈ plaquetteEdges s p
  | [] => by simp [rawBoundaryEdges]
  | p :: ps => by
    simp only [rawBoundaryEdges, List.mem_append, List.mem_cons]
    constructor
    · rintro (hp | hps)
      · exact ⟨p, Or.inl rfl, hp⟩
      · obtain ⟨q, hq, he⟩ := (mem_rawBoundaryEdges s).mp hps
        exact ⟨q, Or.inr hq, he⟩
    · rintro ⟨q, rfl | hq, he⟩
      · exact Or.inl he
      · exact Or.inr ((mem_rawBoundaryEdges s).mpr ⟨q, hq, he⟩)

theorem rawBoundaryEdges_nodup {α : Type*} {s : α → α}
    (hs_inj : Function.Injective s) (hs_no2 : ∀ x : α, s (s x) ≠ x) :
    ∀ {Ω : List (α × α)}, Ω.Nodup → (rawBoundaryEdges s Ω).Nodup
  | [], _ => List.nodup_nil
  | p :: ps, hnd => by
    obtain ⟨hp_not_mem, hps_nd⟩ := List.nodup_cons.mp hnd
    apply list_nodup_append_disj (plaquetteEdges_nodup hs_no2 p)
      (rawBoundaryEdges_nodup hs_inj hs_no2 hps_nd)
    intro e he hmem
    obtain ⟨q, hq, heq⟩ := (mem_rawBoundaryEdges s).mp hmem
    have hpq : p = q := eq_of_mem_plaquetteEdges hs_inj hs_no2 he heq
    exact hp_not_mem (hpq ▸ hq)

/-- **General Finite-Region Shoelace Boundary Cancellation Theorem**:
Over any duplicate-free list `Ω` of plaquettes, internal shared edges cancel in opposite pairs,
reducing the total plaquette Shoelace sum to `exposedBoundaryEdges s Ω`. -/
theorem shoelace_sum_eq_exposedBoundary {α : Type*} [DecidableEq α] {s : α → α}
    (hs_inj : Function.Injective s) (hs_no2 : ∀ x : α, s (s x) ≠ x)
    (F : α → α → RatPoint) {Ω : List (α × α)} (hnd : Ω.Nodup) :
    (Ω.map fun p => shoelaceArea (plaquetteBoundary s F p.1 p.2)).sum =
      ((exposedBoundaryEdges s Ω).map (edgeSector F)).sum := by
  rw [← sum_rawBoundaryEdges]
  exact sum_map_eq_sum_filter_rev DirEdge.rev DirEdge.rev_rev
    (edgeSector F) (edgeSector_rev F)
    (rawBoundaryEdges s Ω).length (rawBoundaryEdges s Ω) (le_refl _)
    (rawBoundaryEdges_nodup hs_inj hs_no2 hnd)

/-- **General Finite-Region Green--Shoelace SOS Identity**:
`∑_{p ∈ Ω} (‖Δ_ang F‖² + ‖Δ_rad F‖²) = ∑_{p ∈ Ω} ‖∂̄_s F‖² + 4 ∑_{e ∈ ∂Ω} edgeSector F e`. -/
theorem green_shoelace_region_list {α : Type*} [DecidableEq α] {s : α → α}
    (hs_inj : Function.Injective s) (hs_no2 : ∀ x : α, s (s x) ≠ x)
    (F : α → α → RatPoint) {Ω : List (α × α)} (hnd : Ω.Nodup) :
    (Ω.map fun p => normSq (angDiff s F p.1 p.2) + normSq (radDiff s F p.1 p.2)).sum =
      (Ω.map fun p => normSq (dbar s F p.1 p.2)).sum +
        4 * ((exposedBoundaryEdges s Ω).map (edgeSector F)).sum := by
  rw [← shoelace_sum_eq_exposedBoundary hs_inj hs_no2 F hnd]
  induction Ω with
  | nil => simp
  | cons p ps ih =>
    have hps_nd : ps.Nodup := (List.nodup_cons.mp hnd).2
    simp only [List.map_cons, List.sum_cons]
    rw [green_shoelace_plaquette s F p.1 p.2]
    have h_ih : (ps.map fun q => normSq (angDiff s F q.1 q.2) + normSq (radDiff s F q.1 q.2)).sum =
        (ps.map fun q => normSq (dbar s F q.1 q.2)).sum +
          4 * (ps.map fun q => shoelaceArea (plaquetteBoundary s F q.1 q.2)).sum := by
      rw [ih hps_nd, shoelace_sum_eq_exposedBoundary hs_inj hs_no2 F hps_nd]
    rw [h_ih]
    ring

private theorem list_sum_nonneg : ∀ {l : List ℚ}, (∀ q ∈ l, 0 ≤ q) → 0 ≤ l.sum
  | [], _ => le_refl 0
  | x :: _xs, h =>
    add_nonneg (h x (List.mem_cons.mpr (Or.inl rfl)))
      (list_sum_nonneg fun y hy => h y (List.mem_cons.mpr (Or.inr hy)))

private theorem list_eq_zero_of_sum_nonpos {γ : Type*} {f : γ → ℚ} :
    ∀ {l : List γ}, (∀ x ∈ l, 0 ≤ f x) → (l.map f).sum ≤ 0 → ∀ x ∈ l, f x = 0
  | [], _, _, _, hx => nomatch hx
  | a :: tl, hnn, hsum, x, hx => by
    simp only [List.map_cons, List.sum_cons] at hsum
    have ha_nn : 0 ≤ f a := hnn a (List.mem_cons.mpr (Or.inl rfl))
    have htl_nn : 0 ≤ (tl.map f).sum := by
      apply list_sum_nonneg
      intro q hq
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
      exact hnn y (List.mem_cons.mpr (Or.inr hy))
    have ha_zero : f a = 0 := le_antisymm (by linarith) ha_nn
    have htl_le : (tl.map f).sum ≤ 0 := by linarith
    rcases List.mem_cons.mp hx with rfl | hxtl
    · exact ha_zero
    · exact list_eq_zero_of_sum_nonpos
        (fun y hy => hnn y (List.mem_cons.mpr (Or.inr hy))) htl_le x hxtl

private theorem list_sum_eq_zero {γ : Type*} {f : γ → ℚ} :
    ∀ {l : List γ}, (∀ x ∈ l, f x = 0) → (l.map f).sum = 0
  | [], _ => rfl
  | a :: tl, h => by
    simp only [List.map_cons, List.sum_cons, h a (List.mem_cons.mpr (Or.inl rfl)), zero_add]
    exact list_sum_eq_zero fun y hy => h y (List.mem_cons.mpr (Or.inr hy))

/-- **Zero-Gradient SOS Rigidity Theorem**:
If `∂̄_s F = 0` throughout `Ω` and the exposed boundary Shoelace flux is `≤ 0`, then both
`angDiff` and `radDiff` vanish identically on every plaquette in `Ω`. -/
theorem holomorphic_zero_diff_of_boundary_nonpos {α : Type*} [DecidableEq α] {s : α → α}
    (hs_inj : Function.Injective s) (hs_no2 : ∀ x : α, s (s x) ≠ x)
    {F : α → α → RatPoint} {Ω : List (α × α)} (hnd : Ω.Nodup)
    (hhol : ∀ p ∈ Ω, IsDiscreteHolomorphicAt s F p.1 p.2)
    (hbdy : ((exposedBoundaryEdges s Ω).map (edgeSector F)).sum ≤ 0) :
    ∀ p ∈ Ω, angDiff s F p.1 p.2 = (0, 0) ∧ radDiff s F p.1 p.2 = (0, 0) := by
  have hdbar0 : (Ω.map fun p => normSq (dbar s F p.1 p.2)).sum = 0 := by
    apply list_sum_eq_zero
    intro p hp
    exact (normSq_eq_zero_iff _).mpr (hhol p hp)
  have hsum_le : (Ω.map fun p => normSq (angDiff s F p.1 p.2) +
      normSq (radDiff s F p.1 p.2)).sum ≤ 0 := by
    rw [green_shoelace_region_list hs_inj hs_no2 F hnd, hdbar0, zero_add]
    linarith
  have hall0 := list_eq_zero_of_sum_nonpos
    (fun p _ => add_nonneg (normSq_nonneg _) (normSq_nonneg _)) hsum_le
  intro p hp
  have hp0 := hall0 p hp
  have h1_nn := normSq_nonneg (angDiff s F p.1 p.2)
  have h2_nn := normSq_nonneg (radDiff s F p.1 p.2)
  exact ⟨(normSq_eq_zero_iff _).mp (le_antisymm (by linarith) h1_nn),
         (normSq_eq_zero_iff _).mp (le_antisymm (by linarith) h2_nn)⟩

/-! ### 6. Iterated `m × n` Rectangular Patch and Punctured Cauchy Residue SOS -/

/-- Constructive `k`-fold forward step `s^[k] x`
with definitional `iterStep s (k + 1) x = s (...)`. -/
def iterStep {α : Type*} (s : α → α) : ℕ → α → α
  | 0, x => x
  | k + 1, x => s (iterStep s k x)

@[simp] theorem iterStep_zero {α : Type*} (s : α → α) (x : α) : iterStep s 0 x = x := rfl
@[simp] theorem iterStep_succ {α : Type*} (s : α → α) (k : ℕ) (x : α) :
    iterStep s (k + 1) x = s (iterStep s k x) := rfl

/-- Outer perimeter Shoelace area of an iterated `m × n` rectangular patch anchored at `(x₀, w₀)`,
expressed directly in terms of `shoelaceRange` from `Valuation/Shoelace.lean`. -/
def rectBoundaryArea {α : Type*} (s : α → α) (F : α → α → RatPoint)
    (x₀ w₀ : α) (m n : ℕ) : ℚ :=
  let P := fun i j => F (iterStep s i x₀) (iterStep s j w₀)
  (shoelaceRange (fun j => P 0 j) 0 n - shoelaceRange (fun j => P m j) 0 n) +
    (shoelaceRange (fun i => P i n) 0 m - shoelaceRange (fun i => P i 0) 0 m)

private theorem sum_range_sub (f : ℕ → ℚ) :
    ∀ k : ℕ, (Finset.range k).sum (fun i => f (i + 1) - f i) = f k - f 0
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, sum_range_sub f k]
    ring

private theorem sum_range_sub' (f : ℕ → ℚ) :
    ∀ k : ℕ, (Finset.range k).sum (fun i => f i - f (i + 1)) = f 0 - f k
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, sum_range_sub' f k]
    ring

private theorem sum_range_comm (g : ℕ → ℕ → ℚ) :
    ∀ m n : ℕ,
      (Finset.range m).sum (fun i => (Finset.range n).sum (fun j => g i j)) =
        (Finset.range n).sum (fun j => (Finset.range m).sum (fun i => g i j))
  | 0, _ => by simp
  | m + 1, n => by
    rw [Finset.sum_range_succ, sum_range_comm g m n, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => (Finset.sum_range_succ (fun i => g i j) m).symm


private theorem sum_range_mul (c : ℚ) (f : ℕ → ℚ) :
    ∀ k : ℕ, (Finset.range k).sum (fun i => c * f i) = c * (Finset.range k).sum f
  | 0 => by simp
  | k + 1 => by
    simp only [Finset.sum_range_succ]
    rw [sum_range_mul c f k]
    ring

/-- **Rectangular Grid Shoelace Telescoping Theorem** (requires neither `DecidableEq α` nor
injectivity of `s`). -/
theorem shoelace_rect_telescoping {α : Type*} (s : α → α) (F : α → α → RatPoint)
    (x₀ w₀ : α) (m n : ℕ) :
    (Finset.range m).sum (fun i => (Finset.range n).sum (fun j =>
      shoelaceArea (plaquetteBoundary s F (iterStep s i x₀) (iterStep s j w₀)))) =
      rectBoundaryArea s F x₀ w₀ m n := by
  let P := fun i j => F (iterStep s i x₀) (iterStep s j w₀)
  have hplaq : ∀ i j : ℕ,
      shoelaceArea (plaquetteBoundary s F (iterStep s i x₀) (iterStep s j w₀)) =
        (sectorStep (P i j) (P i (j + 1)) - sectorStep (P (i + 1) j) (P (i + 1) (j + 1))) +
          (sectorStep (P i (j + 1)) (P (i + 1) (j + 1)) - sectorStep (P i j) (P (i + 1) j)) := by
    intro i j
    unfold shoelaceArea plaquetteBoundary sectorStep P
    simp only [chainWedgeSum_cons_cons, chainWedgeSum_singleton, iterStep_succ]
    unfold wedge
    ring
  simp_rw [hplaq, Finset.sum_add_distrib]
  have hw_side : (Finset.range m).sum (fun i => (Finset.range n).sum (fun j =>
      sectorStep (P i j) (P i (j + 1)) - sectorStep (P (i + 1) j) (P (i + 1) (j + 1)))) =
      shoelaceRange (fun j => P 0 j) 0 n - shoelaceRange (fun j => P m j) 0 n := by
    rw [sum_range_comm]
    have hstep : ∀ j : ℕ, (Finset.range m).sum (fun i =>
        sectorStep (P i j) (P i (j + 1)) - sectorStep (P (i + 1) j) (P (i + 1) (j + 1))) =
        sectorStep (P 0 j) (P 0 (j + 1)) - sectorStep (P m j) (P m (j + 1)) :=
      fun j => sum_range_sub' (fun i => sectorStep (P i j) (P i (j + 1))) m
    simp_rw [hstep]
    rw [Finset.sum_sub_distrib]
    unfold shoelaceRange
    simp only [zero_add]
  have hx_side : (Finset.range m).sum (fun i => (Finset.range n).sum (fun j =>
      sectorStep (P i (j + 1)) (P (i + 1) (j + 1)) - sectorStep (P i j) (P (i + 1) j))) =
      shoelaceRange (fun i => P i n) 0 m - shoelaceRange (fun i => P i 0) 0 m := by
    have hstep : ∀ i : ℕ, (Finset.range n).sum (fun j =>
        sectorStep (P i (j + 1)) (P (i + 1) (j + 1)) - sectorStep (P i j) (P (i + 1) j)) =
        sectorStep (P i n) (P (i + 1) n) - sectorStep (P i 0) (P (i + 1) 0) :=
      fun i => sum_range_sub (fun j => sectorStep (P i j) (P (i + 1) j)) n
    simp_rw [hstep]
    rw [Finset.sum_sub_distrib]
    unfold shoelaceRange
    simp only [zero_add]
  rw [hw_side, hx_side]
  rfl

/-- **Rectangular Grid Green--Shoelace SOS Identity**. -/
theorem green_shoelace_rect {α : Type*} (s : α → α) (F : α → α → RatPoint)
    (x₀ w₀ : α) (m n : ℕ) :
    (Finset.range m).sum (fun i => (Finset.range n).sum (fun j =>
      normSq (angDiff s F (iterStep s i x₀) (iterStep s j w₀)) +
        normSq (radDiff s F (iterStep s i x₀) (iterStep s j w₀)))) =
      (Finset.range m).sum (fun i => (Finset.range n).sum (fun j =>
        normSq (dbar s F (iterStep s i x₀) (iterStep s j w₀)))) +
        4 * rectBoundaryArea s F x₀ w₀ m n := by
  simp_rw [green_shoelace_plaquette, Finset.sum_add_distrib, sum_range_mul]
  rw [shoelace_rect_telescoping]

/-- Constructive row `(i, 0), ..., (i, n - 1)` of grid plaquette indices. -/
def gridRow (i : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | n + 1 => gridRow i n ++ [(i, n)]

/-- Constructive list of all `m × n` plaquette indices `(i, j)` with `i < m` and `j < n`. -/
def rectPlaquettes : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | m + 1, n => rectPlaquettes m n ++ gridRow m n

theorem mem_gridRow {i n : ℕ} {p : ℕ × ℕ} :
    p ∈ gridRow i n ↔ p.1 = i ∧ p.2 < n := by
  induction n with
  | zero => simp [gridRow]
  | succ k ih =>
    simp only [gridRow, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨h1, h2⟩ | rfl)
      · exact ⟨h1, Nat.lt_succ_of_lt h2⟩
      · exact ⟨rfl, Nat.lt_succ_self k⟩
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with hlt | heq
      · exact Or.inl ⟨h1, hlt⟩
      · right; exact Prod.ext h1 heq

theorem mem_rectPlaquettes {m n : ℕ} {p : ℕ × ℕ} :
    p ∈ rectPlaquettes m n ↔ p.1 < m ∧ p.2 < n := by
  induction m with
  | zero => simp [rectPlaquettes]
  | succ k ih =>
    simp only [rectPlaquettes, List.mem_append, ih, mem_gridRow]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨Nat.lt_succ_of_lt h1, h2⟩
      · exact ⟨h1 ▸ Nat.lt_succ_self k, h2⟩
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with hlt | heq
      · exact Or.inl ⟨hlt, h2⟩
      · exact Or.inr ⟨heq, h2⟩

theorem gridRow_nodup (i n : ℕ) : (gridRow i n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ k ih =>
    apply list_nodup_append_disj ih (List.nodup_singleton _)
    intro p hp hmem
    rw [List.mem_singleton] at hmem
    have hlt := (mem_gridRow.mp hp).2
    rw [hmem] at hlt
    exact Nat.lt_irrefl k hlt

theorem rectPlaquettes_nodup (m n : ℕ) : (rectPlaquettes m n).Nodup := by
  induction m with
  | zero => exact List.nodup_nil
  | succ k ih =>
    apply list_nodup_append_disj ih (gridRow_nodup k n)
    intro p hp hmem
    have hlt := (mem_rectPlaquettes.mp hp).1
    have heq := (mem_gridRow.mp hmem).1
    rw [heq] at hlt
    exact Nat.lt_irrefl k hlt

theorem sum_rectPlaquettes (φ : ℕ × ℕ → ℚ) (m n : ℕ) :
    ((rectPlaquettes m n).map φ).sum =
      (Finset.range m).sum (fun i => (Finset.range n).sum (fun j => φ (i, j))) := by
  have hrow : ∀ i k : ℕ, ((gridRow i k).map φ).sum =
      (Finset.range k).sum (fun j => φ (i, j)) := by
    intro i k
    induction k with
    | zero => simp [gridRow]
    | succ k ih =>
      simp only [gridRow, List.map_append, List.sum_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero, Finset.sum_range_succ, ih]
  induction m with
  | zero => simp [rectPlaquettes]
  | succ m ih =>
    simp only [rectPlaquettes, List.map_append, List.sum_append,
      Finset.sum_range_succ, ih, hrow]

private theorem list_nodup_filter {β : Type*} (p : β → Bool) :
    ∀ {l : List β}, l.Nodup → (l.filter p).Nodup
  | [], h => h
  | x :: xs, h => by
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp h
    by_cases hpx : p x = true
    · simp only [List.filter_cons, hpx, ↓reduceIte, List.nodup_cons]
      exact ⟨fun hm => hx (List.mem_filter.mp hm).1, list_nodup_filter p hxs⟩
    · simp [hpx, list_nodup_filter p hxs]

private theorem sum_filter_ne_add {β : Type*} [DecidableEq β] (φ : β → ℚ) {a : β} :
    ∀ {G : List β}, G.Nodup → a ∈ G →
      ((G.filter fun p => decide (p ≠ a)).map φ).sum + φ a = (G.map φ).sum
  | G, hnd, hmem => by
    obtain ⟨l₁, l₂, rfl⟩ := list_mem_split hmem
    obtain ⟨_, ha_not⟩ := list_nodup_middle hnd
    have hfilt : (l₁ ++ a :: l₂).filter (fun p => decide (p ≠ a)) = l₁ ++ l₂ := by
      have h1 : l₁.filter (fun p => decide (p ≠ a)) = l₁ := by
        calc l₁.filter (fun p => decide (p ≠ a))
            = l₁.filter (fun _ => true) := list_filter_congr fun x hx =>
                decide_eq_true fun hxa =>
                  ha_not (List.mem_append.mpr (Or.inl (hxa ▸ hx)))
          _ = l₁ := List.filter_true l₁
      have h2 : l₂.filter (fun p => decide (p ≠ a)) = l₂ := by
        calc l₂.filter (fun p => decide (p ≠ a))
            = l₂.filter (fun _ => true) := list_filter_congr fun x hx =>
                decide_eq_true fun hxa =>
                  ha_not (List.mem_append.mpr (Or.inr (hxa ▸ hx)))
          _ = l₂ := List.filter_true l₂
      have ha_false : decide (a ≠ a) = false := decide_eq_false (not_not.mpr rfl)
      rw [List.filter_append, List.filter_cons, ha_false, h1, h2]
      rfl
    rw [hfilt]
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    ring

private theorem sum_filter_not_mem_add {β : Type*} [DecidableEq β] (φ : β → ℚ)
    {G : List β} (hG : G.Nodup) :
    ∀ {H : List β}, H.Nodup → (∀ p ∈ H, p ∈ G) →
      ((G.filter fun p => decide (p ∉ H)).map φ).sum + (H.map φ).sum = (G.map φ).sum
  | [], _, _ => by simp
  | h :: hs, hH, hsub => by
    obtain ⟨hh_not_hs, hhs_nd⟩ := List.nodup_cons.mp hH
    let G' := G.filter fun p => decide (p ∉ hs)
    have hG'_nd : G'.Nodup := list_nodup_filter _ hG
    have hh_in_G' : h ∈ G' := by
      exact List.mem_filter.mpr ⟨hsub h (List.mem_cons.mpr (Or.inl rfl)),
        decide_eq_true hh_not_hs⟩
    have hfilt_eq : G'.filter (fun p => decide (p ≠ h)) =
        G.filter (fun p => decide (p ∉ h :: hs)) := by
      unfold G'
      rw [List.filter_filter]
      apply list_filter_congr
      intro x _
      by_cases hxh : x = h
      · subst hxh
        simp
      · by_cases hxhs : x ∈ hs <;> simp [hxh, hxhs]
    simp only [List.map_cons, List.sum_cons]
    rw [← add_assoc, ← hfilt_eq, sum_filter_ne_add φ hG'_nd hh_in_G']
    exact sum_filter_not_mem_add φ hG hhs_nd fun p hp =>
      hsub p (List.mem_cons.mpr (Or.inr hp))

/-- **Punctured Grid Cauchy Residue SOS Formula**:
Removing a duplicate-free list `H` of punctured squares inside the `m × n` grid leaves an exact
internal residue contribution `- 4 ∑_{p ∈ H} 𝒜(F(∂□_s(p)))` alongside the outer perimeter flux. -/
theorem green_shoelace_punctured_rect {α : Type*} (s : α → α) (F : α → α → RatPoint)
    (x₀ w₀ : α) (m n : ℕ) {H : List (ℕ × ℕ)} (hH_nd : H.Nodup)
    (hH_sub : ∀ p ∈ H, p.1 < m ∧ p.2 < n) :
    let K := (rectPlaquettes m n).filter fun p => decide (p ∉ H)
    (K.map fun p =>
      normSq (angDiff s F (iterStep s p.1 x₀) (iterStep s p.2 w₀)) +
        normSq (radDiff s F (iterStep s p.1 x₀) (iterStep s p.2 w₀))).sum =
      (K.map fun p =>
        normSq (dbar s F (iterStep s p.1 x₀) (iterStep s p.2 w₀))).sum +
        4 * rectBoundaryArea s F x₀ w₀ m n -
        4 * (H.map fun p =>
          shoelaceArea (plaquetteBoundary s F (iterStep s p.1 x₀) (iterStep s p.2 w₀))).sum := by
  intro K
  have hsub : ∀ p ∈ H, p ∈ rectPlaquettes m n := fun p hp =>
    mem_rectPlaquettes.mpr (hH_sub p hp)
  have hK_gs : (K.map fun p =>
      normSq (angDiff s F (iterStep s p.1 x₀) (iterStep s p.2 w₀)) +
        normSq (radDiff s F (iterStep s p.1 x₀) (iterStep s p.2 w₀))).sum =
      (K.map fun p => normSq (dbar s F (iterStep s p.1 x₀) (iterStep s p.2 w₀))).sum +
        4 * (K.map fun p =>
          shoelaceArea (plaquetteBoundary s F (iterStep s p.1 x₀) (iterStep s p.2 w₀))).sum := by
    induction K with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [green_shoelace_plaquette, ih]
      ring
  have hsplit := sum_filter_not_mem_add
    (fun p : ℕ × ℕ =>
      shoelaceArea (plaquetteBoundary s F (iterStep s p.1 x₀) (iterStep s p.2 w₀)))
    (rectPlaquettes_nodup m n) hH_nd hsub
  rw [sum_rectPlaquettes, shoelace_rect_telescoping] at hsplit
  change (K.map _).sum + (H.map _).sum = rectBoundaryArea s F x₀ w₀ m n at hsplit
  rw [hK_gs]
  linarith

/-! ### 7. Canonical Step-Shift Criterion (Bridge Helper for `bdLog` and `Z²`) -/

/-- Any map `F` whose `x`-step adds `(ℓ, ℓ)` and whose `w`-step adds `(ℓ, -ℓ)` (such as `bdLog B`
under `primeStep p`) is identically discrete holomorphic (`∂̄_s F = 0`). -/
theorem dbar_eq_zero_of_step_shift {α : Type*} (s : α → α) (F : α → α → RatPoint)
    (ℓ : ℚ) (hx : ∀ a b : α, F (s a) b = F a b + (ℓ, ℓ))
    (hw : ∀ a b : α, F a (s b) = F a b + (ℓ, -ℓ)) (x w : α) :
    dbar s F x w = (0, 0) := by
  unfold dbar angDiff radDiff rot90
  rw [hx (x) (s w), hx x w, hw x w]
  ext <;> dsimp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> ring

/-- **Exact Quadratic Discrete Holomorphicity**:
If `F` satisfies the symmetric/antisymmetric step shifts `(ℓ, ±ℓ)`, then its planar square
`F(x, w) ⋆ F(x, w)` is ALSO identically discrete holomorphic with zero discretization error. -/
theorem dbar_planarSq_eq_zero_of_step_shift {α : Type*} (s : α → α) (F : α → α → RatPoint)
    (ℓ : ℚ) (hx : ∀ a b : α, F (s a) b = F a b + (ℓ, ℓ))
    (hw : ∀ a b : α, F a (s b) = F a b + (ℓ, -ℓ)) (x w : α) :
    dbar s (fun a b => planarMul (F a b) (F a b)) x w = (0, 0) := by
  unfold dbar angDiff radDiff rot90 planarMul
  dsimp only
  rw [hx x (s w), hx x w, hw x w]
  ext <;> dsimp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> ring

end Valuation

end ConstructiveContinuum
