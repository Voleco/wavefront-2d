/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Core.CubicalComplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2D Cubical Forman–Ricci Integer Curvature & Exact Bochner SOS (`CubicalBochner`)

File path: `ConstructiveContinuum/Core/CubicalBochner.lean`

This file establishes the discrete differential geometry and Hodge–Bochner sum-of-squares (SOS)
rigidity of 2D pruned cubical complexes `𝓚 = (V, E, □)` strictly over `ℤ` and `ℚ`:

1. **2D Cubical Forman–Ricci Integer Curvature**:
   `formanCurv2D K e = 4 - k_src - k_dst + 2 * s(e) ∈ ℤ`, calibrating flat interior lattices to `0`,
   compact solid/hollow hypercubes to `+2`, and arithmetic punctures to `≤ 0`.
2. **Two-Term Non-Negative Bochner Form (`bochnerForm`)**:
   Sum of parallel square shear energy `parallelSquareEnergy` and unshielded co-vertex corner
   energy `unshieldedCornerEnergy` (defined via structural `anyUpTo`, zero `1/2` denominators).
3. **Exact Rational Hodge–Bochner SOS Identity (`cubical_bochner_sos`)**:
   `‖d₀ᵀ ω‖₀² + ‖d₁ ω‖₂² = ⟨B₁ ω, ω⟩ + ∑_e κ_F^(2)(e) ω_e²`.
4. **Curvature–Cohomology Rigidity Theorems**:
   `harmonic1_eq_zero_of_forman_pos` (`κ_F^(2) > 0 ⇒ H¹ = 0` with zero real eigenvalues) and
   `exists_nonpos_curv_of_harmonic1_ne_zero` (every non-trivial harmonic 1-cochain is algebraically
   pinned to a puncture bottleneck `κ_F^(2)(e) ≤ 0`).
-/

@[expose] public section

namespace ConstructiveContinuum

/-! ### 1. Structural `anyUpTo` Quantifier & Symmetric Off-Diagonal Summation -/

namespace CubicalPrim

/-- Structural existential quantifier over
`0, 1, ..., n - 1` (`rfl`-reducible, zero `WellFounded`). -/
def anyUpTo : ℕ → (ℕ → Bool) → Bool
  | 0, _ => false
  | n + 1, p => anyUpTo n p || p n

theorem anyUpTo_iff {n : ℕ} {p : ℕ → Bool} :
    anyUpTo n p = true ↔ ∃ i < n, p i = true := by
  induction n with
  | zero =>
    simp [anyUpTo]
  | succ m ih =>
    unfold anyUpTo
    rw [Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i, hi, hpi⟩ | hpm)
      · exact ⟨i, by omega, hpi⟩
      · exact ⟨m, by omega, hpm⟩
    · rintro ⟨i, hi, hpi⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact Or.inl ⟨i, hlt, hpi⟩
      · exact Or.inr hpi

theorem sumRange_eq_zero_of_nonneg {n : ℕ} {f : ℕ → ℚ}
    (hf : ∀ i < n, 0 ≤ f i) (hsum : sumRange n f = 0) :
    ∀ i < n, f i = 0 := by
  induction n with
  | zero => intro _ hi; exfalso; omega
  | succ m ih =>
    simp only [sumRange_succ] at hsum
    have hpre : 0 ≤ sumRange m f := sumRange_nonneg (fun j hj => hf j (by omega))
    have hlast : 0 ≤ f m := hf m (by omega)
    have hm0 : f m = 0 := by linarith
    have hpre0 : sumRange m f = 0 := by linarith
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact ih (fun j hj => hf j (by omega)) hpre0 i hlt
    · exact hm0

/-- Off-diagonal symmetric double sum equals twice the strictly upper-triangular sum (`i < j`). -/
theorem sumRange_offDiag_symm (n : ℕ) {F : ℕ → ℕ → ℚ}
    (hsym : ∀ i < n, ∀ j < n, F i j = F j i) :
    sumRange n (fun i => sumRange n (fun j => if i ≠ j then F i j else 0)) =
      2 * sumRange n (fun i => sumRange n (fun j => if i < j then F i j else 0)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hsym_m : ∀ i < m, ∀ j < m, F i j = F j i :=
      fun i hi j hj => hsym i (by omega) j (by omega)
    simp only [sumRange_succ]
    have hL1 : sumRange m (fun i => sumRange m (fun j => if i ≠ j then F i j else 0) +
        (if i ≠ m then F i m else 0)) =
        sumRange m (fun i => sumRange m (fun j => if i ≠ j then F i j else 0)) +
          sumRange m (fun i => F i m) := by
      rw [sumRange_add]
      congr 1
      apply sumRange_congr
      intro i hi
      have hne : i ≠ m := by omega
      simp [hne]
    have hL2 : sumRange m (fun j => if m ≠ j then F m j else 0) +
        (if m ≠ m then F m m else 0) = sumRange m (fun i => F i m) := by
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, add_zero]
      apply sumRange_congr
      intro j hj
      have hne : ¬ m = j := by omega
      simp only [hne, not_false_eq_true, ↓reduceIte]
      exact hsym m (by omega) j (by omega)
    have hR1 : sumRange m (fun i => sumRange m (fun j => if i < j then F i j else 0) +
        (if i < m then F i m else 0)) =
        sumRange m (fun i => sumRange m (fun j => if i < j then F i j else 0)) +
          sumRange m (fun i => F i m) := by
      rw [sumRange_add]
      congr 1
      apply sumRange_congr
      intro i hi
      simp [hi]
    have hR2 : sumRange m (fun j => if m < j then F m j else 0) +
        (if m < m then F m m else 0) = 0 := by
      have hz : sumRange m (fun j => if m < j then F m j else 0) = 0 := by
        apply sumRange_eq_zero
        intro j hj
        have hnot : ¬ m < j := by omega
        simp [hnot]
      rw [hz]
      simp
    rw [hL1, hL2, ih hsym_m, hR1, hR2]
    ring

end CubicalPrim

/-! ### 2. 2D Cubical Forman–Ricci Curvature & Two-Term Bochner Form -/

namespace CubicalComplex2D

/-- Exact integer 2D cubical Forman–Ricci curvature on edge `e`:
`κ_F^(2)(e) = 4 - deg(e.src) - deg(e.dst) + 2 * s(e) ∈ ℤ`. -/
def formanCurv2D {α : Type} (K : CubicalComplex2D α) (e : ℕ) : ℤ :=
  if e < K.numEdges then
    let ed := K.edgeAt e
    4 - (K.vertexDegree ed.src : ℤ) - (K.vertexDegree ed.dst : ℤ) +
      2 * (K.edgeSquareCount e : ℤ)
  else
    0

/-- Curvature quadratic form `∑_{e < |E|} κ_F^(2)(e) * (ω e)²` on `C¹(𝓚; ℚ)`. -/
def formanQuadForm {α : Type} (K : CubicalComplex2D α) (ω : ℕ → ℚ) : ℚ :=
  CubicalPrim.sumRange K.numEdges (fun e => (K.formanCurv2D e : ℚ) * (ω e) ^ 2)

/-- Structural Boolean test: whether distinct edges `e₁ ≠ e₂` meeting at `v` are co-bounded by
some surviving square `s < numSquares`. -/
def isShieldedCorner {α : Type} (K : CubicalComplex2D α) (v e₁ e₂ : ℕ) : Bool :=
  decide (e₁ ≠ e₂ ∧ (K.edgeAt e₁).hasVertex v ∧ (K.edgeAt e₂).hasVertex v) &&
    CubicalPrim.anyUpTo K.numSquares (fun s =>
      decide ((K.squareAt s).containsEdge e₁ ∧ (K.squareAt s).containsEdge e₂))

/-- Structural Boolean test: whether distinct edges `e₁ ≠ e₂` meet at `v` with *no* surviving
square containing both `e₁` and `e₂`. -/
def isUnshieldedCorner {α : Type} (K : CubicalComplex2D α) (v e₁ e₂ : ℕ) : Bool :=
  decide (e₁ ≠ e₂ ∧ (K.edgeAt e₁).hasVertex v ∧ (K.edgeAt e₂).hasVertex v) &&
    !CubicalPrim.anyUpTo K.numSquares (fun s =>
      decide ((K.squareAt s).containsEdge e₁ ∧ (K.squareAt s).containsEdge e₂))

/-- Opposite-edge parallel shear energy across surviving squares:
`∑_{s < |□|} ((ω(bot) - ω(top))² + (ω(left) - ω(right))²)`. -/
def parallelSquareEnergy {α : Type} (K : CubicalComplex2D α) (ω : ℕ → ℚ) : ℚ :=
  CubicalPrim.sumRange K.numSquares fun s =>
    let sq := K.squareAt s
    (ω sq.bot - ω sq.top) ^ 2 + (ω sq.left - ω sq.right) ^ 2

/-- Unshielded co-vertex corner energy across `v < |V|` and `e₁ < e₂ < |E|`:
`∑_v ∑_{e₁ < e₂} [isUnshieldedCorner K v e₁ e₂] * (veInc v e₁ * ω e₁ + veInc v e₂ * ω e₂)²`. -/
def unshieldedCornerEnergy {α : Type} (K : CubicalComplex2D α) (ω : ℕ → ℚ) : ℚ :=
  CubicalPrim.sumRange K.numVertices fun v =>
    CubicalPrim.sumRange K.numEdges fun e₁ =>
      CubicalPrim.sumRange K.numEdges fun e₂ =>
        if e₁ < e₂ ∧ K.isUnshieldedCorner v e₁ e₂ = true then
          (K.veInc v e₁ * ω e₁ + K.veInc v e₂ * ω e₂) ^ 2
        else
          0

/-- Complete non-negative 2D cubical Bochner quadratic form `⟨B₁ ω, ω⟩`. -/
def bochnerForm {α : Type} (K : CubicalComplex2D α) (ω : ℕ → ℚ) : ℚ :=
  K.parallelSquareEnergy ω + K.unshieldedCornerEnergy ω

theorem parallelSquareEnergy_nonneg {α : Type} (K : CubicalComplex2D α) (ω : ℕ → ℚ) :
    0 ≤ K.parallelSquareEnergy ω := by
  apply CubicalPrim.sumRange_nonneg
  intro _ _
  positivity

theorem unshieldedCornerEnergy_nonneg {α : Type} (K : CubicalComplex2D α) (ω : ℕ → ℚ) :
    0 ≤ K.unshieldedCornerEnergy ω := by
  apply CubicalPrim.sumRange_nonneg
  intro _ _
  apply CubicalPrim.sumRange_nonneg
  intro _ _
  apply CubicalPrim.sumRange_nonneg
  intro _ _
  split
  · positivity
  · exact le_refl 0

/-- Non-negativity of `bochnerForm`: `0 ≤ ⟨B₁ ω, ω⟩` identically over `ℚ`. -/
theorem bochnerForm_nonneg {α : Type} (K : CubicalComplex2D α) (ω : ℕ → ℚ) :
    0 ≤ K.bochnerForm ω :=
  add_nonneg (K.parallelSquareEnergy_nonneg ω) (K.unshieldedCornerEnergy_nonneg ω)

/-! ### 3. Incidence & Four-Index Fubini Lemmas for the Hodge–Bochner Proof -/

private theorem veInc_sq_eq_hasVertex {α : Type} {K : CubicalComplex2D α} (hK : K.IsValid)
    {v e : ℕ} (hv : v < K.numVertices) (he : e < K.numEdges) :
    (K.veInc v e) ^ 2 = if (K.edgeAt e).hasVertex v then 1 else 0 := by
  have hne := (hK.edge_bounds e he).2.2
  unfold veInc DirectedEdge.hasVertex
  simp only [hv, he, and_self, ↓reduceIte]
  by_cases hd : (K.edgeAt e).dst = v <;> by_cases hs : (K.edgeAt e).src = v
  · exfalso; exact hne (hs.trans hd.symm)
  · simp [hd, hs]
  · simp [hd, hs]
  · simp [hd, hs]

private theorem veInc_eq_zero_of_not_hasVertex {α : Type} (K : CubicalComplex2D α)
    (v e : ℕ) (hnot : ¬ (K.edgeAt e).hasVertex v) :
    K.veInc v e = 0 := by
  unfold veInc
  split
  · unfold DirectedEdge.hasVertex at hnot
    push Not at hnot
    simp [hnot.1, hnot.2]
  · rfl

private theorem sum_vertices_hasVertex_eq_two {α : Type} {K : CubicalComplex2D α} (hK : K.IsValid)
    {e : ℕ} (he : e < K.numEdges) :
    CubicalPrim.sumRange K.numVertices
        (fun v => if (K.edgeAt e).hasVertex v then (1 : ℚ) else 0) = 2 := by
  obtain ⟨hsrc, hdst, hne⟩ := hK.edge_bounds e he
  have hsplit :
      CubicalPrim.sumRange K.numVertices
          (fun v => if (K.edgeAt e).hasVertex v then (1 : ℚ) else 0) =
        CubicalPrim.sumRange K.numVertices
          (fun v => if (K.edgeAt e).src = v then (1 : ℚ) else 0) +
        CubicalPrim.sumRange K.numVertices
          (fun v => if (K.edgeAt e).dst = v then (1 : ℚ) else 0) := by
    rw [← CubicalPrim.sumRange_add]
    apply CubicalPrim.sumRange_congr
    intro v _
    unfold DirectedEdge.hasVertex
    by_cases hs : (K.edgeAt e).src = v <;> by_cases hd : (K.edgeAt e).dst = v
    · exfalso; exact hne (hs.trans hd.symm)
    · simp [hs, hd]
    · simp [hs, hd]
    · simp [hs, hd]
  rw [hsplit,
      CubicalPrim.sumRange_ite_eq hsrc (fun _ => (1 : ℚ)),
      CubicalPrim.sumRange_ite_eq hdst (fun _ => (1 : ℚ))]
  norm_num

private theorem sumRange_sq_expand (n : ℕ) (g : ℕ → ℚ) :
    (CubicalPrim.sumRange n g) ^ 2 =
      CubicalPrim.sumRange n (fun i => (g i) ^ 2) +
        CubicalPrim.sumRange n (fun i =>
          CubicalPrim.sumRange n (fun j => if i ≠ j then g i * g j else 0)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    simp only [CubicalPrim.sumRange_succ]
    have hsplit : CubicalPrim.sumRange m (fun i =>
        CubicalPrim.sumRange m (fun j => if i ≠ j then g i * g j else 0) +
          (if i ≠ m then g i * g m else 0)) =
        CubicalPrim.sumRange m (fun i =>
          CubicalPrim.sumRange m (fun j => if i ≠ j then g i * g j else 0)) +
          CubicalPrim.sumRange m (fun i => g i * g m) := by
      rw [CubicalPrim.sumRange_add]
      congr 1
      apply CubicalPrim.sumRange_congr
      intro i hi
      have hne : i ≠ m := by omega
      simp [hne]
    have hlast : CubicalPrim.sumRange m (fun j => if m ≠ j then g m * g j else 0) +
        (if m ≠ m then g m * g m else 0) =
        g m * CubicalPrim.sumRange m g := by
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, add_zero]
      rw [← CubicalPrim.sumRange_mul_left]
      apply CubicalPrim.sumRange_congr
      intro j hj
      have hne : ¬ m = j := by omega
      simp [hne]
    rw [hsplit, hlast, CubicalPrim.sumRange_mul_right]
    have hexp : (CubicalPrim.sumRange m g + g m) ^ 2 =
        (CubicalPrim.sumRange m g) ^ 2 + (g m) ^ 2 +
          CubicalPrim.sumRange m g * g m + g m * CubicalPrim.sumRange m g := by ring
    rw [hexp, ih]
    ring

/-- Expansion of `‖d₀ᵀ ω‖₀²` into `2 ∑ ω_e²` plus all co-vertex off-diagonal cross terms. -/
private theorem normSq0_d0Adj_expand {α : Type} {K : CubicalComplex2D α} (hK : K.IsValid)
    (ω : ℕ → ℚ) :
    K.normSq0 (K.d0Adj ω) =
      CubicalPrim.sumRange K.numEdges (fun e => 2 * (ω e) ^ 2) +
        CubicalPrim.sumRange K.numVertices (fun v =>
          CubicalPrim.sumRange K.numEdges (fun e₁ =>
            CubicalPrim.sumRange K.numEdges (fun e₂ =>
              if e₁ ≠ e₂ ∧ (K.edgeAt e₁).hasVertex v ∧ (K.edgeAt e₂).hasVertex v then
                (K.veInc v e₁ * ω e₁) * (K.veInc v e₂ * ω e₂)
              else 0))) := by
  unfold normSq0 inner0 d0Adj
  have h1 : CubicalPrim.sumRange K.numVertices (fun v =>
      (CubicalPrim.sumRange K.numEdges (fun e => K.veInc v e * ω e)) *
      (CubicalPrim.sumRange K.numEdges (fun e => K.veInc v e * ω e))) =
      CubicalPrim.sumRange K.numVertices (fun v =>
        CubicalPrim.sumRange K.numEdges (fun e => (K.veInc v e * ω e) ^ 2)) +
      CubicalPrim.sumRange K.numVertices (fun v =>
        CubicalPrim.sumRange K.numEdges (fun e₁ =>
          CubicalPrim.sumRange K.numEdges (fun e₂ =>
            if e₁ ≠ e₂ then (K.veInc v e₁ * ω e₁) * (K.veInc v e₂ * ω e₂) else 0))) := by
    rw [← CubicalPrim.sumRange_add]
    apply CubicalPrim.sumRange_congr
    intro v _
    rw [← sq]
    exact sumRange_sq_expand K.numEdges _
  rw [h1]
  congr 1
  · rw [CubicalPrim.sumRange_comm]
    apply CubicalPrim.sumRange_congr
    intro e he
    have hdiag : CubicalPrim.sumRange K.numVertices (fun v => (K.veInc v e * ω e) ^ 2) =
        CubicalPrim.sumRange K.numVertices
          (fun v => (if (K.edgeAt e).hasVertex v then (1 : ℚ) else 0) * (ω e) ^ 2) := by
      apply CubicalPrim.sumRange_congr
      intro v hv
      rw [mul_pow, veInc_sq_eq_hasVertex hK hv he]
    rw [hdiag, CubicalPrim.sumRange_mul_right, sum_vertices_hasVertex_eq_two hK he]
  · apply CubicalPrim.sumRange_congr
    intro v _
    apply CubicalPrim.sumRange_congr
    intro e₁ _
    apply CubicalPrim.sumRange_congr
    intro e₂ _
    by_cases hne : e₁ ≠ e₂
    · by_cases hv₁ : (K.edgeAt e₁).hasVertex v <;> by_cases hv₂ : (K.edgeAt e₂).hasVertex v
      · simp [hne, hv₁, hv₂]
      · simp [hne, hv₁, hv₂, veInc_eq_zero_of_not_hasVertex K v e₂ hv₂]
      · simp [hne, hv₁, hv₂, veInc_eq_zero_of_not_hasVertex K v e₁ hv₁]
      · simp [hne, hv₁, hv₂, veInc_eq_zero_of_not_hasVertex K v e₁ hv₁]
    · simp [hne]

/-- Four-index indicator `s, v, e₁, e₂` marking shielded corner incidence inside square `s`. -/
private def sqCornerProp {α : Type} (K : CubicalComplex2D α) (s v e₁ e₂ : ℕ) : Prop :=
  e₁ ≠ e₂ ∧ (K.squareAt s).containsEdge e₁ ∧ (K.squareAt s).containsEdge e₂ ∧
    (K.edgeAt e₁).hasVertex v ∧ (K.edgeAt e₂).hasVertex v

private instance {α : Type} (K : CubicalComplex2D α) (s v e₁ e₂ : ℕ) :
    Decidable (sqCornerProp K s v e₁ e₂) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-- Summing `sqCornerProp` over `s < numSquares` collapses by `IsValid.corner_unique` to the
`0 / 1` indicator `isShieldedCorner K v e₁ e₂`. -/
private theorem sum_squares_sqCornerProp {α : Type} {K : CubicalComplex2D α} (hK : K.IsValid)
    {v e₁ e₂ : ℕ} (he₁ : e₁ < K.numEdges) (he₂ : e₂ < K.numEdges) :
    CubicalPrim.sumRange K.numSquares
        (fun s => if sqCornerProp K s v e₁ e₂ then (1 : ℚ) else 0) =
      if K.isShieldedCorner v e₁ e₂ = true then 1 else 0 := by
  by_cases hsh : K.isShieldedCorner v e₁ e₂ = true
  · simp only [hsh, ↓reduceIte]
    unfold isShieldedCorner at hsh
    rw [Bool.and_eq_true, decide_eq_true_eq, CubicalPrim.anyUpTo_iff] at hsh
    rcases hsh with ⟨⟨hne, hv₁, hv₂⟩, ⟨s₀, hs₀, hcont₀⟩⟩
    rw [decide_eq_true_eq] at hcont₀
    have hshare : DirectedEdge.shareVertex (K.edgeAt e₁) (K.edgeAt e₂) :=
      (DirectedEdge.shareVertex_iff_exists _ _).mpr ⟨v, hv₁, hv₂⟩
    rw [CubicalPrim.sumRange_single hs₀]
    · have hp₀ : sqCornerProp K s₀ v e₁ e₂ := ⟨hne, hcont₀.1, hcont₀.2, hv₁, hv₂⟩
      simp [hp₀]
    · intro s hs hne_s
      have hnot : ¬ sqCornerProp K s v e₁ e₂ := by
        rintro ⟨_, hc₁, hc₂, _, _⟩
        exact hne_s
          (hK.corner_unique s hs s₀ hs₀ e₁ he₁ e₂ he₂ hne
            hc₁ hc₂ hcont₀.1 hcont₀.2 hshare)
      simp [hnot]
  · simp only [hsh, Bool.false_eq_true, ↓reduceIte]
    apply CubicalPrim.sumRange_eq_zero
    intro s hs
    have hnot : ¬ sqCornerProp K s v e₁ e₂ := by
      rintro ⟨hne, hc₁, hc₂, hv₁, hv₂⟩
      apply hsh
      unfold isShieldedCorner
      rw [Bool.and_eq_true, decide_eq_true_eq, CubicalPrim.anyUpTo_iff]
      exact ⟨⟨hne, hv₁, hv₂⟩, ⟨s, hs, decide_eq_true ⟨hc₁, hc₂⟩⟩⟩
    simp [hnot]

/-- At any fixed square `s` and any fixed boundary edge `e₁` of `s`, each endpoint `v` of `e₁`
meets *uniquely one* other boundary edge `e₂ ≠ e₁` of `s`. -/
private theorem sum_edges_sqCornerProp_at_square {α : Type} {K : CubicalComplex2D α}
    (hK : K.IsValid) {s v e₁ : ℕ} (hs : s < K.numSquares)
    (hc₁ : (K.squareAt s).containsEdge e₁) (hv₁ : (K.edgeAt e₁).hasVertex v) :
    CubicalPrim.sumRange K.numEdges
        (fun e₂ => if sqCornerProp K s v e₁ e₂ then (1 : ℚ) else 0) = 1 := by
  have hsq := hK.square_valid s hs
  have hcd := hK.square_corners_distinct hs
  have hed := hK.square_edges_distinct hs
  dsimp only at hsq hcd hed
  set sq := K.squareAt s
  rcases hsq with ⟨hb, hr, hl, ht, h00, h10, h01, h11, _, _⟩
  rcases hcd with ⟨hne00_10, hne10_11, hne00_01, hne01_11, hne10_01, hne00_11⟩
  rcases hed with ⟨hbr, hbl, _, _, hrt, hlt⟩
  set v00 := (K.edgeAt sq.bot).src
  set v10 := (K.edgeAt sq.bot).dst
  set v01 := (K.edgeAt sq.left).dst
  set v11 := (K.edgeAt sq.right).dst
  have hmem_v : ∀ (u e : ℕ), sq.containsEdge e → (K.edgeAt e).hasVertex u →
      (u = v00 ∧ (e = sq.bot ∨ e = sq.left)) ∨
      (u = v10 ∧ (e = sq.bot ∨ e = sq.right)) ∨
      (u = v01 ∧ (e = sq.left ∨ e = sq.top)) ∨
      (u = v11 ∧ (e = sq.right ∨ e = sq.top)) := by
    intro u e hc hv
    rcases hc with rfl | rfl | rfl | rfl <;> rcases hv with h | h
    · exact Or.inl ⟨h.symm, Or.inl rfl⟩
    · exact Or.inr (Or.inl ⟨h.symm, Or.inl rfl⟩)
    · exact Or.inr (Or.inl ⟨h.symm.trans h10.symm, Or.inr rfl⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨h.symm, Or.inl rfl⟩))
    · exact Or.inl ⟨h.symm.trans h00.symm, Or.inr rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h.symm, Or.inl rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨h.symm.trans h01.symm, Or.inr rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h.symm.trans h11.symm, Or.inr rfl⟩))
  have hpair : ∀ (vc ea eb : ℕ),
      ea < K.numEdges → eb < K.numEdges → ea ≠ eb →
      sq.containsEdge ea → sq.containsEdge eb →
      (K.edgeAt ea).hasVertex vc → (K.edgeAt eb).hasVertex vc →
      (∀ e, sq.containsEdge e → (K.edgeAt e).hasVertex vc → e = ea ∨ e = eb) →
      (e₁ = ea ∨ e₁ = eb) →
      CubicalPrim.sumRange K.numEdges
        (fun e₂ => if sqCornerProp K s vc e₁ e₂ then (1 : ℚ) else 0) = 1 := by
    intro vc ea eb hea heb hne hca hcb hva hvb hall he1
    rcases he1 with rfl | rfl
    · rw [CubicalPrim.sumRange_single heb]
      · have hp : sqCornerProp K s vc e₁ eb := ⟨hne, hca, hcb, hva, hvb⟩
        simp [hp]
      · intro e₂ _ hne₂
        have hnot : ¬ sqCornerProp K s vc e₁ e₂ := by
          rintro ⟨hne₁, _, hc₂, _, hv₂⟩
          rcases hall e₂ hc₂ hv₂ with rfl | rfl
          · exact hne₁ rfl
          · exact hne₂ rfl
        simp [hnot]
    · rw [CubicalPrim.sumRange_single hea]
      · have hp : sqCornerProp K s vc e₁ ea := ⟨hne.symm, hcb, hca, hvb, hva⟩
        simp [hp]
      · intro e₂ _ hne₂
        have hnot : ¬ sqCornerProp K s vc e₁ e₂ := by
          rintro ⟨hne₁, _, hc₂, _, hv₂⟩
          rcases hall e₂ hc₂ hv₂ with rfl | rfl
          · exact hne₂ rfl
          · exact hne₁ rfl
        simp [hnot]
  rcases hmem_v v e₁ hc₁ hv₁ with ⟨rfl, he1⟩ | ⟨rfl, he1⟩ | ⟨rfl, he1⟩ | ⟨rfl, he1⟩
  · refine hpair v00 sq.bot sq.left hb hl hbl
      (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl) (Or.inl h00.symm) ?_ he1
    intro e hc hv
    rcases hmem_v v00 e hc hv with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · exact absurd h hne00_10
    · exact absurd h hne00_01
    · exact absurd h hne00_11
  · refine hpair v10 sq.bot sq.right hb hr hbr
      (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr rfl) (Or.inl h10.symm) ?_ he1
    intro e hc hv
    rcases hmem_v v10 e hc hv with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact absurd h.symm hne00_10
    · exact h
    · exact absurd h hne10_01
    · exact absurd h hne10_11
  · refine hpair v01 sq.left sq.top hl ht hlt
      (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl)))
      (Or.inr rfl) (Or.inl h01.symm) ?_ he1
    intro e hc hv
    rcases hmem_v v01 e hc hv with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
    · exact absurd h.symm hne00_01
    · exact absurd h.symm hne10_01
    · exact h
    · exact absurd h hne01_11
  · refine hpair v11 sq.right sq.top hr ht hrt
      (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl)))
      (Or.inr rfl) (Or.inr h11.symm) ?_ he1
    intro e hc hv
    rcases hmem_v v11 e hc hv with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
    · exact absurd h.symm hne00_11
    · exact absurd h.symm hne10_11
    · exact absurd h.symm hne01_11
    · exact h

/-- Endpoint Shielding Count Lemma: for any edge `e₁ < numEdges` and endpoint `v` of `e₁`,
the number of shielded neighbor edges `e₂ < numEdges` at `v` equals `edgeSquareCount K e₁`. -/
private theorem sum_shielded_neighbors_eq_edgeSquareCount {α : Type} {K : CubicalComplex2D α}
    (hK : K.IsValid) {v e₁ : ℕ} (he₁ : e₁ < K.numEdges) (hv₁ : (K.edgeAt e₁).hasVertex v) :
    CubicalPrim.sumRange K.numEdges
        (fun e₂ => if K.isShieldedCorner v e₁ e₂ = true then (1 : ℚ) else 0) =
      (K.edgeSquareCount e₁ : ℚ) := by
  have h1 : CubicalPrim.sumRange K.numEdges
      (fun e₂ => if K.isShieldedCorner v e₁ e₂ = true then (1 : ℚ) else 0) =
      CubicalPrim.sumRange K.numEdges (fun e₂ =>
        CubicalPrim.sumRange K.numSquares
          (fun s => if sqCornerProp K s v e₁ e₂ then (1 : ℚ) else 0)) := by
    apply CubicalPrim.sumRange_congr
    intro e₂ he₂
    exact (sum_squares_sqCornerProp hK he₁ he₂).symm
  rw [h1, CubicalPrim.sumRange_comm]
  unfold edgeSquareCount
  rw [CubicalPrim.cast_countUpTo_eq_sumRange]
  apply CubicalPrim.sumRange_congr
  intro s hs
  by_cases hc₁ : (K.squareAt s).containsEdge e₁
  · simp only [hc₁, decide_true, ↓reduceIte]
    exact sum_edges_sqCornerProp_at_square hK hs hc₁ hv₁
  · simp only [hc₁, decide_false, Bool.false_eq_true, ↓reduceIte]
    apply CubicalPrim.sumRange_eq_zero
    intro e₂ _
    have hnot : ¬ sqCornerProp K s v e₁ e₂ := fun h => hc₁ h.2.1
    simp [hnot]
private theorem veInc_eq_neg_one_of_src {α : Type} {K : CubicalComplex2D α} (hK : K.IsValid)
    {v e : ℕ} (he : e < K.numEdges) (hsrc : (K.edgeAt e).src = v) :
    K.veInc v e = -1 := by
  obtain ⟨hv_src, _, hne⟩ := hK.edge_bounds e he
  have hv : v < K.numVertices := hsrc ▸ hv_src
  have hdst : (K.edgeAt e).dst ≠ v := fun h => hne (hsrc.trans h.symm)
  unfold veInc
  simp [hv, he, hsrc, hdst]

private theorem veInc_eq_one_of_dst {α : Type} {K : CubicalComplex2D α} (hK : K.IsValid)
    {v e : ℕ} (he : e < K.numEdges) (hdst : (K.edgeAt e).dst = v) :
    K.veInc v e = 1 := by
  obtain ⟨_, hv_dst, hne⟩ := hK.edge_bounds e he
  have hv : v < K.numVertices := hdst ▸ hv_dst
  have hsrc : (K.edgeAt e).src ≠ v := fun h => hne (h.trans hdst.symm)
  unfold veInc
  simp [hv, he, hsrc, hdst]

private theorem square_vertex_edge_classify {α : Type} {K : CubicalComplex2D α} (hK : K.IsValid)
    {s v e : ℕ} (hs : s < K.numSquares)
    (hc : (K.squareAt s).containsEdge e) (hv : (K.edgeAt e).hasVertex v) :
    let sq := K.squareAt s
    (v = (K.edgeAt sq.bot).src ∧ (e = sq.bot ∨ e = sq.left)) ∨
    (v = (K.edgeAt sq.bot).dst ∧ (e = sq.bot ∨ e = sq.right)) ∨
    (v = (K.edgeAt sq.left).dst ∧ (e = sq.left ∨ e = sq.top)) ∨
    (v = (K.edgeAt sq.right).dst ∧ (e = sq.right ∨ e = sq.top)) := by
  have hsq := hK.square_valid s hs
  dsimp only at hsq ⊢
  rcases hsq with ⟨_, _, _, _, h00, h10, h01, h11, _, _⟩
  rcases hc with rfl | rfl | rfl | rfl <;> rcases hv with h | h
  · exact Or.inl ⟨h.symm, Or.inl rfl⟩
  · exact Or.inr (Or.inl ⟨h.symm, Or.inl rfl⟩)
  · exact Or.inr (Or.inl ⟨h.symm.trans h10.symm, Or.inr rfl⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨h.symm, Or.inl rfl⟩))
  · exact Or.inl ⟨h.symm.trans h00.symm, Or.inr rfl⟩
  · exact Or.inr (Or.inr (Or.inl ⟨h.symm, Or.inl rfl⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨h.symm.trans h01.symm, Or.inr rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h.symm.trans h11.symm, Or.inr rfl⟩))

/-- Generic corner evaluator: if `ea ≠ eb` are the only boundary edges of square `s`
incident to `v`, then the double sum of weighted cross-products at `v` equals
`2 * (veInc v ea * ω ea) * (veInc v eb * ω eb)`. -/
private theorem sum_edges_sqCorner_pair {α : Type} (K : CubicalComplex2D α)
    (ω : ℕ → ℚ) {s v ea eb : ℕ}
    (hea : ea < K.numEdges) (heb : eb < K.numEdges) (hne : ea ≠ eb)
    (hca : (K.squareAt s).containsEdge ea) (hcb : (K.squareAt s).containsEdge eb)
    (hva : (K.edgeAt ea).hasVertex v) (hvb : (K.edgeAt eb).hasVertex v)
    (hall : ∀ e, (K.squareAt s).containsEdge e → (K.edgeAt e).hasVertex v → e = ea ∨ e = eb) :
    CubicalPrim.sumRange K.numEdges (fun e₁ =>
      CubicalPrim.sumRange K.numEdges (fun e₂ =>
        if sqCornerProp K s v e₁ e₂ then
          (K.veInc v e₁ * ω e₁) * (K.veInc v e₂ * ω e₂) else 0)) =
      2 * ((K.veInc v ea * ω ea) * (K.veInc v eb * ω eb)) := by
  set val := (K.veInc v ea * ω ea) * (K.veInc v eb * ω eb)
  have huniq : ∀ e₁ e₂, sqCornerProp K s v e₁ e₂ →
      (e₁ = ea ∧ e₂ = eb) ∨ (e₁ = eb ∧ e₂ = ea) := by
    intro e₁ e₂ ⟨hne₁₂, hc₁, hc₂, hv₁, hv₂⟩
    rcases hall e₁ hc₁ hv₁ with rfl | rfl <;> rcases hall e₂ hc₂ hv₂ with rfl | rfl
    · exact absurd rfl hne₁₂
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hne₁₂
  have hsplit : CubicalPrim.sumRange K.numEdges (fun e₁ =>
      CubicalPrim.sumRange K.numEdges (fun e₂ =>
        if sqCornerProp K s v e₁ e₂ then
          (K.veInc v e₁ * ω e₁) * (K.veInc v e₂ * ω e₂) else 0)) =
      CubicalPrim.sumRange K.numEdges (fun e₁ => if ea = e₁ then val else 0) +
      CubicalPrim.sumRange K.numEdges (fun e₁ => if eb = e₁ then val else 0) := by
    rw [← CubicalPrim.sumRange_add]
    apply CubicalPrim.sumRange_congr
    intro e₁ _
    by_cases h1 : ea = e₁
    · subst h1
      simp only [↓reduceIte, eq_false hne.symm, add_zero]
      rw [CubicalPrim.sumRange_single heb]
      · have hpab : sqCornerProp K s v ea eb := ⟨hne, hca, hcb, hva, hvb⟩
        simp [hpab, val]
      · intro e₂ _ hne₂
        have hnot : ¬ sqCornerProp K s v ea e₂ := by
          intro hp
          rcases huniq ea e₂ hp with ⟨_, rfl⟩ | ⟨hcontra, _⟩
          · exact hne₂ rfl
          · exact hne hcontra
        simp [hnot]
    · by_cases h2 : eb = e₁
      · subst h2
        simp only [h1, ↓reduceIte, zero_add]
        rw [CubicalPrim.sumRange_single hea]
        · have hpba : sqCornerProp K s v eb ea := ⟨hne.symm, hcb, hca, hvb, hva⟩
          simp only [hpba, ↓reduceIte]
          exact mul_comm _ _
        · intro e₂ _ hne₂
          have hnot : ¬ sqCornerProp K s v eb e₂ := by
            intro hp
            rcases huniq eb e₂ hp with ⟨hcontra, _⟩ | ⟨_, rfl⟩
            · exact hne hcontra.symm
            · exact hne₂ rfl
          simp [hnot]
      · simp only [h1, h2, ↓reduceIte, add_zero]
        apply CubicalPrim.sumRange_eq_zero
        intro e₂ _
        have hnot : ¬ sqCornerProp K s v e₁ e₂ := by
          intro hp
          rcases huniq e₁ e₂ hp with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact h1 rfl
          · exact h2 rfl
        simp [hnot]
  rw [hsplit, CubicalPrim.sumRange_ite_eq hea, CubicalPrim.sumRange_ite_eq heb]
  ring

/-- At a fixed square `s < numSquares`, summing weighted corner cross-products over all `v, e₁, e₂`
yields `2 ω_b ω_l - 2 ω_b ω_r - 2 ω_l ω_t + 2 ω_r ω_t`. -/
private theorem square_shielded_cross_sum {α : Type} {K : CubicalComplex2D α} (hK : K.IsValid)
    (ω : ℕ → ℚ) {s : ℕ} (hs : s < K.numSquares) :
    let sq := K.squareAt s
    CubicalPrim.sumRange K.numVertices (fun v =>
      CubicalPrim.sumRange K.numEdges (fun e₁ =>
        CubicalPrim.sumRange K.numEdges (fun e₂ =>
          if sqCornerProp K s v e₁ e₂ then
            (K.veInc v e₁ * ω e₁) * (K.veInc v e₂ * ω e₂)
          else 0))) =
      2 * ω sq.bot * ω sq.left - 2 * ω sq.bot * ω sq.right -
        2 * ω sq.left * ω sq.top + 2 * ω sq.right * ω sq.top := by
  dsimp only
  have hsq := hK.square_valid s hs
  have hcd := hK.square_corners_distinct hs
  have hed := hK.square_edges_distinct hs
  dsimp only at hsq hcd hed
  set sq := K.squareAt s
  rcases hsq with ⟨hb, hr, hl, ht, h00, h10, h01, h11, _, _⟩
  rcases hcd with ⟨hne00_10, hne10_11, hne00_01, hne01_11, hne10_01, hne00_11⟩
  rcases hed with ⟨hbr, hbl, _, _, hrt, hlt⟩
  set v00 := (K.edgeAt sq.bot).src
  set v10 := (K.edgeAt sq.bot).dst
  set v01 := (K.edgeAt sq.left).dst
  set v11 := (K.edgeAt sq.right).dst
  have hv00_lt : v00 < K.numVertices := (hK.edge_bounds _ hb).1
  have hv10_lt : v10 < K.numVertices := (hK.edge_bounds _ hb).2.1
  have hv01_lt : v01 < K.numVertices := (hK.edge_bounds _ hl).2.1
  have hv11_lt : v11 < K.numVertices := (hK.edge_bounds _ hr).2.1
  have hv_split : CubicalPrim.sumRange K.numVertices (fun v =>
      CubicalPrim.sumRange K.numEdges (fun e₁ =>
        CubicalPrim.sumRange K.numEdges (fun e₂ =>
          if sqCornerProp K s v e₁ e₂ then
            (K.veInc v e₁ * ω e₁) * (K.veInc v e₂ * ω e₂) else 0))) =
      CubicalPrim.sumRange K.numVertices
        (fun v => if v00 = v then 2 * (ω sq.bot * ω sq.left) else 0) +
      CubicalPrim.sumRange K.numVertices
        (fun v => if v10 = v then 2 * -(ω sq.bot * ω sq.right) else 0) +
      CubicalPrim.sumRange K.numVertices
        (fun v => if v01 = v then 2 * -(ω sq.left * ω sq.top) else 0) +
      CubicalPrim.sumRange K.numVertices
        (fun v => if v11 = v then 2 * (ω sq.right * ω sq.top) else 0) := by
    rw [← CubicalPrim.sumRange_add, ← CubicalPrim.sumRange_add, ← CubicalPrim.sumRange_add]
    apply CubicalPrim.sumRange_congr
    intro v _
    by_cases h0 : v00 = v
    · subst h0
      simp only [↓reduceIte, eq_false hne00_10.symm, eq_false hne00_01.symm,
        eq_false hne00_11.symm, add_zero]
      rw [sum_edges_sqCorner_pair K ω hb hl hbl
        (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl) (Or.inl h00.symm)
        (fun e hc hv => by
          rcases square_vertex_edge_classify hK hs hc hv with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · exact h
          · exact absurd h hne00_10
          · exact absurd h hne00_01
          · exact absurd h hne00_11),
        veInc_eq_neg_one_of_src hK hb rfl, veInc_eq_neg_one_of_src hK hl h00.symm]
      ring
    · by_cases h1 : v10 = v
      · subst h1
        simp only [h0, ↓reduceIte, eq_false hne10_01.symm, eq_false hne10_11.symm,
          zero_add, add_zero]
        rw [sum_edges_sqCorner_pair K ω hb hr hbr
          (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr rfl) (Or.inl h10.symm)
          (fun e hc hv => by
            rcases square_vertex_edge_classify hK hs hc hv with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
            · exact absurd h.symm hne00_10
            · exact h
            · exact absurd h hne10_01
            · exact absurd h hne10_11),
          veInc_eq_one_of_dst hK hb rfl, veInc_eq_neg_one_of_src hK hr h10.symm]
        ring
      · by_cases h2 : v01 = v
        · subst h2
          simp only [h0, h1, ↓reduceIte, eq_false hne01_11.symm, zero_add, add_zero]
          rw [sum_edges_sqCorner_pair K ω hl ht hlt
            (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl)))
            (Or.inr rfl) (Or.inl h01.symm)
            (fun e hc hv => by
              rcases square_vertex_edge_classify hK hs hc hv with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
              · exact absurd h.symm hne00_01
              · exact absurd h.symm hne10_01
              · exact h
              · exact absurd h hne01_11),
            veInc_eq_one_of_dst hK hl rfl, veInc_eq_neg_one_of_src hK ht h01.symm]
          ring
        · by_cases h3 : v11 = v
          · subst h3
            simp only [h0, h1, h2, ↓reduceIte, zero_add]
            rw [sum_edges_sqCorner_pair K ω hr ht hrt
              (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl)))
              (Or.inr rfl) (Or.inr h11.symm)
              (fun e hc hv => by
                rcases square_vertex_edge_classify hK hs hc hv with
                  ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
                · exact absurd h.symm hne00_11
                · exact absurd h.symm hne10_11
                · exact absurd h.symm hne01_11
                · exact h),
              veInc_eq_one_of_dst hK hr rfl, veInc_eq_one_of_dst hK ht h11.symm]
            ring
          · simp only [h0, h1, h2, h3, ↓reduceIte, add_zero]
            apply CubicalPrim.sumRange_eq_zero
            intro e₁ _
            apply CubicalPrim.sumRange_eq_zero
            intro e₂ _
            have hnot : ¬ sqCornerProp K s v e₁ e₂ := by
              rintro ⟨_, hc₁, _, hv₁, _⟩
              rcases square_vertex_edge_classify hK hs hc₁ hv₁ with
                ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact h0 rfl
              · exact h1 rfl
              · exact h2 rfl
              · exact h3 rfl
            simp [hnot]
  rw [hv_split,
      CubicalPrim.sumRange_ite_eq hv00_lt, CubicalPrim.sumRange_ite_eq hv10_lt,
      CubicalPrim.sumRange_ite_eq hv01_lt, CubicalPrim.sumRange_ite_eq hv11_lt]
  ring


/-- Global shielded cross-sum identity:
`Σ_shield + ‖d₁ ω‖₂² = parallelSquareEnergy`. -/
private theorem shielded_cross_add_normSq2_d1 {α : Type} {K : CubicalComplex2D α}
    (hK : K.IsValid) (ω : ℕ → ℚ) :
    CubicalPrim.sumRange K.numVertices (fun v =>
      CubicalPrim.sumRange K.numEdges (fun e₁ =>
        CubicalPrim.sumRange K.numEdges (fun e₂ =>
          if K.isShieldedCorner v e₁ e₂ = true then
            (K.veInc v e₁ * ω e₁) * (K.veInc v e₂ * ω e₂)
          else 0))) + K.normSq2 (K.d1 ω) =
      K.parallelSquareEnergy ω := by
  -- 1. Rewrite `isShieldedCorner` sum as 4-fold `sqCornerProp` sum and commute `s` outermost
  have hshield : CubicalPrim.sumRange K.numVertices (fun v =>
      CubicalPrim.sumRange K.numEdges (fun e₁ =>
        CubicalPrim.sumRange K.numEdges (fun e₂ =>
          if K.isShieldedCorner v e₁ e₂ = true then
            (K.veInc v e₁ * ω e₁) * (K.veInc v e₂ * ω e₂) else 0))) =
      CubicalPrim.sumRange K.numSquares (fun s =>
        CubicalPrim.sumRange K.numVertices (fun v =>
          CubicalPrim.sumRange K.numEdges (fun e₁ =>
            CubicalPrim.sumRange K.numEdges (fun e₂ =>
              if sqCornerProp K s v e₁ e₂ then
                (K.veInc v e₁ * ω e₁) * (K.veInc v e₂ * ω e₂) else 0)))) := by
    have hinner : CubicalPrim.sumRange K.numVertices (fun v =>
        CubicalPrim.sumRange K.numEdges (fun e₁ =>
          CubicalPrim.sumRange K.numEdges (fun e₂ =>
            if K.isShieldedCorner v e₁ e₂ = true then
              (K.veInc v e₁ * ω e₁) * (K.veInc v e₂ * ω e₂) else 0))) =
        CubicalPrim.sumRange K.numVertices (fun v =>
          CubicalPrim.sumRange K.numEdges (fun e₁ =>
            CubicalPrim.sumRange K.numEdges (fun e₂ =>
              CubicalPrim.sumRange K.numSquares (fun s =>
                if sqCornerProp K s v e₁ e₂ then
                  (K.veInc v e₁ * ω e₁) * (K.veInc v e₂ * ω e₂) else 0)))) := by
      apply CubicalPrim.sumRange_congr
      intro v _
      apply CubicalPrim.sumRange_congr
      intro e₁ he₁
      apply CubicalPrim.sumRange_congr
      intro e₂ he₂
      have hmul : CubicalPrim.sumRange K.numSquares (fun s =>
          if sqCornerProp K s v e₁ e₂ then
            (K.veInc v e₁ * ω e₁) * (K.veInc v e₂ * ω e₂) else 0) =
          CubicalPrim.sumRange K.numSquares
            (fun s => if sqCornerProp K s v e₁ e₂ then (1 : ℚ) else 0) *
            ((K.veInc v e₁ * ω e₁) * (K.veInc v e₂ * ω e₂)) := by
        rw [← CubicalPrim.sumRange_mul_right]
        apply CubicalPrim.sumRange_congr
        intro s _
        split <;> ring
      rw [hmul, sum_squares_sqCornerProp hK he₁ he₂]
      split <;> ring
    rw [hinner]
    trans CubicalPrim.sumRange K.numVertices (fun v =>
      CubicalPrim.sumRange K.numSquares (fun s =>
        CubicalPrim.sumRange K.numEdges (fun e₁ =>
          CubicalPrim.sumRange K.numEdges (fun e₂ =>
            if sqCornerProp K s v e₁ e₂ then
              (K.veInc v e₁ * ω e₁) * (K.veInc v e₂ * ω e₂) else 0))))
    · apply CubicalPrim.sumRange_congr
      intro v _
      trans CubicalPrim.sumRange K.numEdges (fun e₁ =>
        CubicalPrim.sumRange K.numSquares (fun s =>
          CubicalPrim.sumRange K.numEdges (fun e₂ =>
            if sqCornerProp K s v e₁ e₂ then
              (K.veInc v e₁ * ω e₁) * (K.veInc v e₂ * ω e₂) else 0)))
      · apply CubicalPrim.sumRange_congr
        intro e₁ _
        exact CubicalPrim.sumRange_comm K.numEdges K.numSquares _
      · exact CubicalPrim.sumRange_comm K.numEdges K.numSquares _
    · exact CubicalPrim.sumRange_comm K.numVertices K.numSquares _
  -- 2. Combine per-square identities `(d₁ ω)² + cross = (B - T)² + (L - R)²`
  rw [hshield]
  unfold normSq2 inner2 parallelSquareEnergy
  rw [← CubicalPrim.sumRange_add]
  apply CubicalPrim.sumRange_congr
  intro s hs
  rw [square_shielded_cross_sum hK ω hs]
  unfold d1
  simp only [hs, ↓reduceIte]
  ring
private theorem isUnshieldedCorner_symm {α : Type} (K : CubicalComplex2D α) (v e₁ e₂ : ℕ) :
    K.isUnshieldedCorner v e₁ e₂ = K.isUnshieldedCorner v e₂ e₁ := by
  unfold isUnshieldedCorner
  congr 1
  · simp only [ne_eq, decide_eq_decide]
    exact ⟨fun ⟨hne, h1, h2⟩ => ⟨fun h => hne h.symm, h2, h1⟩,
           fun ⟨hne, h1, h2⟩ => ⟨fun h => hne h.symm, h2, h1⟩⟩
  · congr 1
    apply Bool.eq_iff_iff.mpr
    rw [CubicalPrim.anyUpTo_iff, CubicalPrim.anyUpTo_iff]
    exact ⟨fun ⟨s, hs, hc⟩ => ⟨s, hs, by rw [decide_eq_true_eq] at hc ⊢; exact ⟨hc.2, hc.1⟩⟩,
           fun ⟨s, hs, hc⟩ => ⟨s, hs, by rw [decide_eq_true_eq] at hc ⊢; exact ⟨hc.2, hc.1⟩⟩⟩

/-- Endpoint Unshielded Count Lemma: at any endpoint `v` of edge `e₁`, the number of unshielded
neighbor edges equals `vertexDegree K v - 1 - edgeSquareCount K e₁`. -/
private theorem sum_unshielded_neighbors_eq {α : Type} {K : CubicalComplex2D α}
    (hK : K.IsValid) {v e₁ : ℕ} (he₁ : e₁ < K.numEdges) (hv₁ : (K.edgeAt e₁).hasVertex v) :
    CubicalPrim.sumRange K.numEdges
      (fun e₂ => if K.isUnshieldedCorner v e₁ e₂ = true then (1 : ℚ) else 0) =
    (K.vertexDegree v : ℚ) - 1 - (K.edgeSquareCount e₁ : ℚ) := by
  have hpart : CubicalPrim.sumRange K.numEdges
      (fun e₂ => if (K.edgeAt e₂).hasVertex v then (1 : ℚ) else 0) =
      CubicalPrim.sumRange K.numEdges (fun e₂ => if e₁ = e₂ then (1 : ℚ) else 0) +
      CubicalPrim.sumRange K.numEdges
        (fun e₂ => if K.isShieldedCorner v e₁ e₂ = true then (1 : ℚ) else 0) +
      CubicalPrim.sumRange K.numEdges
        (fun e₂ => if K.isUnshieldedCorner v e₁ e₂ = true then (1 : ℚ) else 0) := by
    rw [← CubicalPrim.sumRange_add, ← CubicalPrim.sumRange_add]
    apply CubicalPrim.sumRange_congr
    intro e₂ _
    by_cases heq : e₁ = e₂
    · subst heq
      have hns : K.isShieldedCorner v e₁ e₁ = false := by simp [isShieldedCorner]
      have hnu : K.isUnshieldedCorner v e₁ e₁ = false := by simp [isUnshieldedCorner]
      simp [hv₁, hns, hnu]
    · by_cases hv₂ : (K.edgeAt e₂).hasVertex v
      · unfold isShieldedCorner isUnshieldedCorner
        have hpre : decide (e₁ ≠ e₂ ∧ (K.edgeAt e₁).hasVertex v ∧
            (K.edgeAt e₂).hasVertex v) = true :=
          decide_eq_true ⟨heq, hv₁, hv₂⟩
        rw [hpre, Bool.true_and, Bool.true_and]
        cases CubicalPrim.anyUpTo K.numSquares
          (fun s => decide ((K.squareAt s).containsEdge e₁ ∧ (K.squareAt s).containsEdge e₂)) <;>
          simp [heq, hv₂]
      · have hns : K.isShieldedCorner v e₁ e₂ = false := by simp [isShieldedCorner, hv₂]
        have hnu : K.isUnshieldedCorner v e₁ e₂ = false := by simp [isUnshieldedCorner, hv₂]
        simp [heq, hv₂, hns, hnu]
  have hdeg : (K.vertexDegree v : ℚ) =
      CubicalPrim.sumRange K.numEdges
        (fun e₂ => if (K.edgeAt e₂).hasVertex v then (1 : ℚ) else 0) := by
    unfold vertexDegree
    rw [CubicalPrim.cast_countUpTo_eq_sumRange]
    apply CubicalPrim.sumRange_congr
    intro e₂ _
    by_cases hv₂ : (K.edgeAt e₂).hasVertex v <;> simp [hv₂]
  rw [hpart, CubicalPrim.sumRange_ite_eq he₁ (fun _ => (1 : ℚ)),
      sum_shielded_neighbors_eq_edgeSquareCount hK he₁ hv₁] at hdeg
  linarith

/-- Per-vertex expansion of the upper-triangular unshielded corner energy into diagonal squares
plus off-diagonal cross terms. -/
private theorem unshieldedCornerEnergy_at_vertex {α : Type} (K : CubicalComplex2D α)
    (ω : ℕ → ℚ) (v : ℕ) :
    CubicalPrim.sumRange K.numEdges (fun e₁ =>
      CubicalPrim.sumRange K.numEdges (fun e₂ =>
        if e₁ < e₂ ∧ K.isUnshieldedCorner v e₁ e₂ = true then
          (K.veInc v e₁ * ω e₁ + K.veInc v e₂ * ω e₂) ^ 2 else 0)) =
      CubicalPrim.sumRange K.numEdges (fun e₁ =>
        CubicalPrim.sumRange K.numEdges (fun e₂ =>
          if K.isUnshieldedCorner v e₁ e₂ = true then (K.veInc v e₁ * ω e₁) ^ 2 else 0)) +
      CubicalPrim.sumRange K.numEdges (fun e₁ =>
        CubicalPrim.sumRange K.numEdges (fun e₂ =>
          if K.isUnshieldedCorner v e₁ e₂ = true then
            (K.veInc v e₁ * ω e₁) * (K.veInc v e₂ * ω e₂) else 0)) := by
  set F : ℕ → ℕ → ℚ := fun e₁ e₂ =>
    if K.isUnshieldedCorner v e₁ e₂ = true then
      (K.veInc v e₁ * ω e₁ + K.veInc v e₂ * ω e₂) ^ 2 else 0
  have hF_symm : ∀ i < K.numEdges, ∀ j < K.numEdges, F i j = F j i := by
    intro i _ j _
    dsimp only [F]
    rw [isUnshieldedCorner_symm K v i j]
    split
    · ring
    · rfl
  have hF_upper : CubicalPrim.sumRange K.numEdges (fun e₁ =>
      CubicalPrim.sumRange K.numEdges (fun e₂ =>
        if e₁ < e₂ ∧ K.isUnshieldedCorner v e₁ e₂ = true then
          (K.veInc v e₁ * ω e₁ + K.veInc v e₂ * ω e₂) ^ 2 else 0)) =
      (1 / 2 : ℚ) * CubicalPrim.sumRange K.numEdges (fun e₁ =>
        CubicalPrim.sumRange K.numEdges (fun e₂ => if e₁ ≠ e₂ then F e₁ e₂ else 0)) := by
    rw [CubicalPrim.sumRange_offDiag_symm K.numEdges hF_symm]
    have hcongr : CubicalPrim.sumRange K.numEdges (fun e₁ =>
        CubicalPrim.sumRange K.numEdges (fun e₂ =>
          if e₁ < e₂ ∧ K.isUnshieldedCorner v e₁ e₂ = true then
            (K.veInc v e₁ * ω e₁ + K.veInc v e₂ * ω e₂) ^ 2 else 0)) =
        CubicalPrim.sumRange K.numEdges (fun e₁ =>
          CubicalPrim.sumRange K.numEdges (fun e₂ => if e₁ < e₂ then F e₁ e₂ else 0)) := by
      apply CubicalPrim.sumRange_congr
      intro e₁ _
      apply CubicalPrim.sumRange_congr
      intro e₂ _
      dsimp only [F]
      by_cases hlt : e₁ < e₂ <;> by_cases hu : K.isUnshieldedCorner v e₁ e₂ = true <;>
        simp [hlt, hu]
    rw [hcongr]
    ring
  have hA_eq_B : CubicalPrim.sumRange K.numEdges (fun e₁ =>
      CubicalPrim.sumRange K.numEdges (fun e₂ =>
        if K.isUnshieldedCorner v e₁ e₂ = true then (K.veInc v e₂ * ω e₂) ^ 2 else 0)) =
      CubicalPrim.sumRange K.numEdges (fun e₁ =>
        CubicalPrim.sumRange K.numEdges (fun e₂ =>
          if K.isUnshieldedCorner v e₁ e₂ = true then (K.veInc v e₁ * ω e₁) ^ 2 else 0)) := by
    rw [CubicalPrim.sumRange_comm]
    apply CubicalPrim.sumRange_congr
    intro e₂ _
    apply CubicalPrim.sumRange_congr
    intro e₁ _
    rw [isUnshieldedCorner_symm K v e₁ e₂]
  have hexpand_F : CubicalPrim.sumRange K.numEdges (fun e₁ =>
      CubicalPrim.sumRange K.numEdges (fun e₂ => if e₁ ≠ e₂ then F e₁ e₂ else 0)) =
      CubicalPrim.sumRange K.numEdges (fun e₁ =>
        CubicalPrim.sumRange K.numEdges (fun e₂ =>
          if K.isUnshieldedCorner v e₁ e₂ = true then (K.veInc v e₁ * ω e₁) ^ 2 else 0)) +
      CubicalPrim.sumRange K.numEdges (fun e₁ =>
        CubicalPrim.sumRange K.numEdges (fun e₂ =>
          if K.isUnshieldedCorner v e₁ e₂ = true then (K.veInc v e₂ * ω e₂) ^ 2 else 0)) +
      2 * CubicalPrim.sumRange K.numEdges (fun e₁ =>
        CubicalPrim.sumRange K.numEdges (fun e₂ =>
          if K.isUnshieldedCorner v e₁ e₂ = true then
            (K.veInc v e₁ * ω e₁) * (K.veInc v e₂ * ω e₂) else 0)) := by
    rw [← CubicalPrim.sumRange_mul_left, ← CubicalPrim.sumRange_add, ← CubicalPrim.sumRange_add]
    apply CubicalPrim.sumRange_congr
    intro e₁ _
    rw [← CubicalPrim.sumRange_mul_left, ← CubicalPrim.sumRange_add, ← CubicalPrim.sumRange_add]
    apply CubicalPrim.sumRange_congr
    intro e₂ _
    dsimp only [F]
    by_cases hu : K.isUnshieldedCorner v e₁ e₂ = true
    · have hne : e₁ ≠ e₂ := by
        unfold isUnshieldedCorner at hu
        rw [Bool.and_eq_true, decide_eq_true_eq] at hu
        exact hu.1.1
      rw [ite_eq_left hne]
      simp only [hu, ↓reduceIte]
      ring
    · simp [hu]
  rw [hF_upper, hexpand_F, hA_eq_B]
  ring

/-- Expansion of `unshieldedCornerEnergy` into diagonal `(k_src + k_dst - 2 - 2 s(e)) ω_e²` plus
all unshielded off-diagonal cross terms. -/
private theorem unshieldedCornerEnergy_expand {α : Type} {K : CubicalComplex2D α}
    (hK : K.IsValid) (ω : ℕ → ℚ) :
    K.unshieldedCornerEnergy ω =
      CubicalPrim.sumRange K.numEdges (fun e =>
        ((K.vertexDegree (K.edgeAt e).src : ℚ) + (K.vertexDegree (K.edgeAt e).dst : ℚ) -
          2 - 2 * (K.edgeSquareCount e : ℚ)) * (ω e) ^ 2) +
      CubicalPrim.sumRange K.numVertices (fun v =>
        CubicalPrim.sumRange K.numEdges (fun e₁ =>
          CubicalPrim.sumRange K.numEdges (fun e₂ =>
            if K.isUnshieldedCorner v e₁ e₂ = true then
              (K.veInc v e₁ * ω e₁) * (K.veInc v e₂ * ω e₂)
            else 0))) := by
  have h1 : K.unshieldedCornerEnergy ω =
      CubicalPrim.sumRange K.numVertices (fun v =>
        CubicalPrim.sumRange K.numEdges (fun e₁ =>
          CubicalPrim.sumRange K.numEdges (fun e₂ =>
            if K.isUnshieldedCorner v e₁ e₂ = true then (K.veInc v e₁ * ω e₁) ^ 2 else 0))) +
      CubicalPrim.sumRange K.numVertices (fun v =>
        CubicalPrim.sumRange K.numEdges (fun e₁ =>
          CubicalPrim.sumRange K.numEdges (fun e₂ =>
            if K.isUnshieldedCorner v e₁ e₂ = true then
              (K.veInc v e₁ * ω e₁) * (K.veInc v e₂ * ω e₂) else 0))) := by
    unfold unshieldedCornerEnergy
    rw [← CubicalPrim.sumRange_add]
    exact CubicalPrim.sumRange_congr fun v _ => unshieldedCornerEnergy_at_vertex K ω v
  rw [h1]
  congr 1
  rw [CubicalPrim.sumRange_comm K.numVertices K.numEdges]
  apply CubicalPrim.sumRange_congr
  intro e₁ he₁
  obtain ⟨hsrc, hdst, hne_sd⟩ := hK.edge_bounds e₁ he₁
  have hv_sum : CubicalPrim.sumRange K.numVertices (fun v =>
      CubicalPrim.sumRange K.numEdges (fun e₂ =>
        if K.isUnshieldedCorner v e₁ e₂ = true then (K.veInc v e₁ * ω e₁) ^ 2 else 0)) =
      CubicalPrim.sumRange K.numVertices (fun v =>
        if (K.edgeAt e₁).src = v then
          ((K.vertexDegree v : ℚ) - 1 - (K.edgeSquareCount e₁ : ℚ)) * (ω e₁) ^ 2 else 0) +
      CubicalPrim.sumRange K.numVertices (fun v =>
        if (K.edgeAt e₁).dst = v then
          ((K.vertexDegree v : ℚ) - 1 - (K.edgeSquareCount e₁ : ℚ)) * (ω e₁) ^ 2 else 0) := by
    rw [← CubicalPrim.sumRange_add]
    apply CubicalPrim.sumRange_congr
    intro v hv
    have hpull : CubicalPrim.sumRange K.numEdges (fun e₂ =>
        if K.isUnshieldedCorner v e₁ e₂ = true then (K.veInc v e₁ * ω e₁) ^ 2 else 0) =
        CubicalPrim.sumRange K.numEdges
          (fun e₂ => if K.isUnshieldedCorner v e₁ e₂ = true then (1 : ℚ) else 0) *
          ((if (K.edgeAt e₁).hasVertex v then (1 : ℚ) else 0) * (ω e₁) ^ 2) := by
      rw [← CubicalPrim.sumRange_mul_right]
      apply CubicalPrim.sumRange_congr
      intro e₂ _
      rw [mul_pow, veInc_sq_eq_hasVertex hK hv he₁]
      split <;> ring
    rw [hpull]
    by_cases hs : (K.edgeAt e₁).src = v
    · subst hs
      have hnd : ¬ (K.edgeAt e₁).dst = (K.edgeAt e₁).src := hne_sd.symm
      have hhv : (K.edgeAt e₁).hasVertex (K.edgeAt e₁).src := Or.inl rfl
      simp only [↓reduceIte, hnd, hhv, one_mul, add_zero]
      rw [sum_unshielded_neighbors_eq hK he₁ hhv]
    · by_cases hd : (K.edgeAt e₁).dst = v
      · subst hd
        have hhv : (K.edgeAt e₁).hasVertex (K.edgeAt e₁).dst := Or.inr rfl
        simp only [hs, ↓reduceIte, hhv, one_mul, zero_add]
        rw [sum_unshielded_neighbors_eq hK he₁ hhv]
      · have hnhv : ¬ (K.edgeAt e₁).hasVertex v := by
          unfold DirectedEdge.hasVertex; push Not; exact ⟨hs, hd⟩
        simp [hs, hd, hnhv]
  rw [hv_sum, CubicalPrim.sumRange_ite_eq hsrc, CubicalPrim.sumRange_ite_eq hdst]
  ring

/-! ### 4. Main Hodge–Bochner SOS Identity & Cohomology Rigidity Theorems -/

/-- **Exact Rational Hodge–Bochner Sum-of-Squares Identity (`cubical_bochner_sos`)**:
On every valid 2D cubical complex `𝓚 = (V, E, □)` and every 1-cochain `ω : ℕ → ℚ`,
`‖d₀ᵀ ω‖₀² + ‖d₁ ω‖₂² = ⟨B₁ ω, ω⟩ + ∑_{e < |E|} κ_F^(2)(e) * (ω e)²`. -/
theorem cubical_bochner_sos {α : Type} {K : CubicalComplex2D α} (hK : K.IsValid)
    (ω : ℕ → ℚ) :
    K.normSq0 (K.d0Adj ω) + K.normSq2 (K.d1 ω) =
      K.bochnerForm ω + K.formanQuadForm ω := by
  -- Partition co-vertex off-diagonal pairs into `isShieldedCorner` + `isUnshieldedCorner`
  have hoff_split : CubicalPrim.sumRange K.numVertices (fun v =>
      CubicalPrim.sumRange K.numEdges (fun e₁ =>
        CubicalPrim.sumRange K.numEdges (fun e₂ =>
          if e₁ ≠ e₂ ∧ (K.edgeAt e₁).hasVertex v ∧ (K.edgeAt e₂).hasVertex v then
            (K.veInc v e₁ * ω e₁) * (K.veInc v e₂ * ω e₂) else 0))) =
      CubicalPrim.sumRange K.numVertices (fun v =>
        CubicalPrim.sumRange K.numEdges (fun e₁ =>
          CubicalPrim.sumRange K.numEdges (fun e₂ =>
            if K.isShieldedCorner v e₁ e₂ = true then
              (K.veInc v e₁ * ω e₁) * (K.veInc v e₂ * ω e₂) else 0))) +
      CubicalPrim.sumRange K.numVertices (fun v =>
        CubicalPrim.sumRange K.numEdges (fun e₁ =>
          CubicalPrim.sumRange K.numEdges (fun e₂ =>
            if K.isUnshieldedCorner v e₁ e₂ = true then
              (K.veInc v e₁ * ω e₁) * (K.veInc v e₂ * ω e₂) else 0))) := by
    rw [← CubicalPrim.sumRange_add]
    apply CubicalPrim.sumRange_congr
    intro v _
    rw [← CubicalPrim.sumRange_add]
    apply CubicalPrim.sumRange_congr
    intro e₁ _
    rw [← CubicalPrim.sumRange_add]
    apply CubicalPrim.sumRange_congr
    intro e₂ _
    by_cases hp : e₁ ≠ e₂ ∧ (K.edgeAt e₁).hasVertex v ∧ (K.edgeAt e₂).hasVertex v
    · unfold isShieldedCorner isUnshieldedCorner
      have hd : decide (e₁ ≠ e₂ ∧ (K.edgeAt e₁).hasVertex v ∧ (K.edgeAt e₂).hasVertex v) = true :=
        decide_eq_true hp
      rw [hd, Bool.true_and, Bool.true_and]
      cases CubicalPrim.anyUpTo K.numSquares
        (fun s => decide ((K.squareAt s).containsEdge e₁ ∧ (K.squareAt s).containsEdge e₂)) <;>
        simp [hp]
    · have hns : K.isShieldedCorner v e₁ e₂ = false := by
        unfold isShieldedCorner
        rw [decide_eq_false hp, Bool.false_and]
      have hnu : K.isUnshieldedCorner v e₁ e₂ = false := by
        unfold isUnshieldedCorner
        rw [decide_eq_false hp, Bool.false_and]
      simp [hp, hns, hnu]
  -- Combine all four pieces
  have hcurv_combine :
      CubicalPrim.sumRange K.numEdges (fun e => 2 * (ω e) ^ 2) -
      CubicalPrim.sumRange K.numEdges (fun e =>
        ((K.vertexDegree (K.edgeAt e).src : ℚ) + (K.vertexDegree (K.edgeAt e).dst : ℚ) -
          2 - 2 * (K.edgeSquareCount e : ℚ)) * (ω e) ^ 2) =
      K.formanQuadForm ω := by
    unfold formanQuadForm
    rw [← CubicalPrim.sumRange_sub]
    apply CubicalPrim.sumRange_congr
    intro e he
    unfold formanCurv2D
    simp only [he, ↓reduceIte]
    push_cast
    ring
  rw [normSq0_d0Adj_expand hK ω, hoff_split]
  unfold bochnerForm
  rw [unshieldedCornerEnergy_expand hK ω]
  have hsh := shielded_cross_add_normSq2_d1 hK ω
  linarith

/-- For any harmonic 1-cochain `ω ∈ ker(d₀ᵀ) ∩ ker(d₁)`, `⟨B₁ ω, ω⟩ + ∑ κ_F^(2)(e) ω_e² = 0`. -/
theorem bochner_add_forman_eq_zero_of_harmonic1 {α : Type} {K : CubicalComplex2D α}
    (hK : K.IsValid) {ω : ℕ → ℚ} (hω : K.IsHarmonic1 ω) :
    K.bochnerForm ω + K.formanQuadForm ω = 0 := by
  have hd0 : K.normSq0 (K.d0Adj ω) = 0 := by
    unfold normSq0 inner0
    apply CubicalPrim.sumRange_eq_zero
    intro v hv
    rw [hω.1 v hv, zero_mul]
  have hd1 : K.normSq2 (K.d1 ω) = 0 := by
    unfold normSq2 inner2
    apply CubicalPrim.sumRange_eq_zero
    intro s hs
    rw [hω.2 s hs, zero_mul]
  have hsos := cubical_bochner_sos hK ω
  linarith

/-- **Positive-Curvature Cohomology Vanishing Theorem (`κ_F^(2) > 0 ⇒ H¹ = 0`)**:
If every edge of a valid 2D cubical complex satisfies `0 < formanCurv2D K e`, then every
harmonic 1-cochain `ω` vanishes identically (`ω e = 0` for all `e < numEdges`), proved purely
by rational SOS positivity with zero real eigenvalues. -/
theorem harmonic1_eq_zero_of_forman_pos {α : Type} {K : CubicalComplex2D α} (hK : K.IsValid)
    (hpos : ∀ e < K.numEdges, 0 < K.formanCurv2D e)
    {ω : ℕ → ℚ} (hω : K.IsHarmonic1 ω) :
    ∀ e < K.numEdges, ω e = 0 := by
  have hsum0 := bochner_add_forman_eq_zero_of_harmonic1 hK hω
  have hb_nn := K.bochnerForm_nonneg ω
  have hf_term_nn : ∀ e < K.numEdges, 0 ≤ (K.formanCurv2D e : ℚ) * (ω e) ^ 2 := by
    intro e he
    have hc : (0 : ℚ) < (K.formanCurv2D e : ℚ) := Int.cast_pos.mpr (hpos e he)
    positivity
  have hf_nn : 0 ≤ K.formanQuadForm ω := CubicalPrim.sumRange_nonneg hf_term_nn
  have hf0 : K.formanQuadForm ω = 0 := by linarith
  have hterms0 := CubicalPrim.sumRange_eq_zero_of_nonneg hf_term_nn hf0
  intro e he
  have hte := hterms0 e he
  have hc_ne : (K.formanCurv2D e : ℚ) ≠ 0 :=
    ne_of_gt (Int.cast_pos.mpr (hpos e he))
  have hsq0 : (ω e) ^ 2 = 0 := (mul_eq_zero.mp hte).resolve_left hc_ne
  rw [sq] at hsq0
  rcases mul_eq_zero.mp hsq0 with h | h <;> exact h

/-- **Unconditional Puncture-Bottleneck Pinning Theorem**:
Every non-zero harmonic 1-cochain `ω` on *any* valid 2D cubical complex must have non-zero
support on at least one non-positively curved edge `formanCurv2D K e ≤ 0`. -/
theorem exists_nonpos_curv_of_harmonic1_ne_zero {α : Type} {K : CubicalComplex2D α}
    (hK : K.IsValid) {ω : ℕ → ℚ} (hω : K.IsHarmonic1 ω)
    (hne : ∃ e < K.numEdges, ω e ≠ 0) :
    ∃ e < K.numEdges, ω e ≠ 0 ∧ K.formanCurv2D e ≤ 0 := by
  by_contra hall
  push Not at hall
  have hsum0 := bochner_add_forman_eq_zero_of_harmonic1 hK hω
  have hb_nn := K.bochnerForm_nonneg ω
  have hf_term_nn : ∀ e < K.numEdges, 0 ≤ (K.formanCurv2D e : ℚ) * (ω e) ^ 2 := by
    intro e he
    by_cases hω0 : ω e = 0
    · simp [hω0]
    · have hc : (0 : ℚ) < (K.formanCurv2D e : ℚ) := Int.cast_pos.mpr (hall e he hω0)
      positivity
  have hf_nn : 0 ≤ K.formanQuadForm ω := CubicalPrim.sumRange_nonneg hf_term_nn
  have hf0 : K.formanQuadForm ω = 0 := by linarith
  have hterms0 := CubicalPrim.sumRange_eq_zero_of_nonneg hf_term_nn hf0
  rcases hne with ⟨e₀, he₀, hω₀⟩
  have hc₀ : (0 : ℚ) < (K.formanCurv2D e₀ : ℚ) := Int.cast_pos.mpr (hall e₀ he₀ hω₀)
  have hsq_pos : 0 < (ω e₀) ^ 2 := sq_pos_of_ne_zero hω₀
  have hprod_pos : 0 < (K.formanCurv2D e₀ : ℚ) * (ω e₀) ^ 2 := mul_pos hc₀ hsq_pos
  have hprod_zero := hterms0 e₀ he₀
  linarith

end CubicalComplex2D

/-! ### 5. Five Canonical Curvature & SOS Calibration Benchmarks (`rfl` / `norm_num`) -/

namespace CubicalExamples

/-- `2 × 2` square grid (`9` vertices, `12` edges, `4` squares) whose interior edges `(4)` and `(5)`
model an unpruned flat lattice neighborhood (`deg = 4, s(e) = 2 ⇒ κ_F^(2) = 0`). -/
def flat2x2GridComplex : CubicalComplex2D (ℕ × ℕ) where
  vertices :=
    [(0, 0), (1, 0), (2, 0),
     (0, 1), (1, 1), (2, 1),
     (0, 2), (1, 2), (2, 2)]
  edges :=
    -- Horizontal edges (0..5): (1,1) is vertex 4; edge 3 is `(0,1)→(1,1)`, edge 4 is `(1,1)→(2,1)`
    [⟨0, 1⟩, ⟨1, 2⟩, ⟨3, 4⟩, ⟨4, 5⟩, ⟨6, 7⟩, ⟨7, 8⟩,
     -- Vertical edges (6..11): edge 7 is `(1,0)→(1,1)`, edge 10 is `(1,1)→(1,2)`
     ⟨0, 3⟩, ⟨1, 4⟩, ⟨2, 5⟩, ⟨3, 6⟩, ⟨4, 7⟩, ⟨5, 8⟩]
  squares :=
    [⟨0, 7, 6, 2⟩, ⟨1, 8, 7, 3⟩, ⟨2, 10, 9, 4⟩, ⟨3, 11, 10, 5⟩]

theorem valid_flat2x2GridComplex : flat2x2GridComplex.IsValid :=
  CubicalComplex2D.isValid_of_checkValid (by decide)

-- (1) Solid unit square `[0, 1]²`: uniform positive curvature `+2` on all 4 edges
example : (List.range unitSquareComplex.numEdges).map unitSquareComplex.formanCurv2D =
    [2, 2, 2, 2] := rfl

-- (2) Hollow 3D cube `∂[0, 1]³ ≅ S²`: uniform positive curvature `+2` on all 12 edges (`H¹ = 0`)
example : (List.range hollowCubeComplex.numEdges).map hollowCubeComplex.formanCurv2D =
    [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] := rfl

-- (3) Flat `2 × 2` square grid: all 4 interior cross edges `(2, 3, 7, 10)` incident to `(1, 1)`
--     coupled to boundary have `+1`, and on a `3 × 3` interior edge
-- `(deg = 4, s = 2)` `4 - 4 - 4 + 4 = 0`:
def flat3x3GridComplex : CubicalComplex2D (ℕ × ℕ) where
  vertices :=
    [(0, 0), (1, 0), (2, 0), (3, 0),
     (0, 1), (1, 1), (2, 1), (3, 1),
     (0, 2), (1, 2), (2, 2), (3, 2),
     (0, 3), (1, 3), (2, 3), (3, 3)]
  edges :=
    -- Horizontal edges `0 .. 11` (edge `4` connects `(1,1)=v5` to `(2,1)=v6`, strictly interior!)
    [⟨0, 1⟩, ⟨1, 2⟩, ⟨2, 3⟩,
     ⟨4, 5⟩, ⟨5, 6⟩, ⟨6, 7⟩,
     ⟨8, 9⟩, ⟨9, 10⟩, ⟨10, 11⟩,
     ⟨12, 13⟩, ⟨13, 14⟩, ⟨14, 15⟩,
     -- Vertical edges `12 .. 23`
     ⟨0, 4⟩, ⟨1, 5⟩, ⟨2, 6⟩, ⟨3, 7⟩,
     ⟨4, 8⟩, ⟨5, 9⟩, ⟨6, 10⟩, ⟨7, 11⟩,
     ⟨8, 12⟩, ⟨9, 13⟩, ⟨10, 14⟩, ⟨11, 15⟩]
  squares :=
    [⟨0, 13, 12, 3⟩, ⟨1, 14, 13, 4⟩, ⟨2, 15, 14, 5⟩,
     ⟨3, 17, 16, 6⟩, ⟨4, 18, 17, 7⟩, ⟨5, 19, 18, 8⟩,
     ⟨6, 21, 20, 9⟩, ⟨7, 22, 21, 10⟩, ⟨8, 23, 22, 11⟩]

theorem valid_flat3x3GridComplex : flat3x3GridComplex.IsValid :=
  CubicalComplex2D.isValid_of_checkValid (by decide)

-- Strictly interior edge `4` (`(1, 1) → (2, 1)`, `deg = 4, deg = 4, s = 2`)
-- has exact curvature `0`:
example : flat3x3GridComplex.formanCurv2D 4 = 0 := rfl

-- (4) Punctured square `∂[0, 1]²`: uniform curvature `0` on all 4 boundary edges
example : (List.range puncturedSquareComplex.numEdges).map puncturedSquareComplex.formanCurv2D =
    [0, 0, 0, 0] := rfl

-- (5a) Shared-budget `(12, 5)` barrier complex (`barrier12_5ComplexB2`):
-- contains strictly negative Forman curvature (`-2` and `-1`)
-- at unshielded puncture bottlenecks!
theorem formanCurv_barrier12_5ComplexB2 :
    (List.range barrier12_5ComplexB2.numEdges).map barrier12_5ComplexB2.formanCurv2D =
      [1, 2, 1, 1, 0, 0, -2, 1] := by
  rw [barrier12_5ComplexB2_eq]
  decide

-- (5b) Explicit rational SOS sanity witness on `barrier12_5ComplexB2` with non-trivial `ω`:
example :
    let ω : ℕ → ℚ := fun e => ((e + 1 : ℕ) : ℚ) / 3
    barrier12_5ComplexB2.normSq0 (barrier12_5ComplexB2.d0Adj ω) +
      barrier12_5ComplexB2.normSq2 (barrier12_5ComplexB2.d1 ω) =
    barrier12_5ComplexB2.bochnerForm ω +
      barrier12_5ComplexB2.formanQuadForm ω :=
  CubicalComplex2D.cubical_bochner_sos valid_barrier12_5ComplexB2 _

end CubicalExamples

end ConstructiveContinuum
