/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Core.HomogeneousKirchhoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite Pruned 2D Cubical Complexes and Exact Rational Homology (`CubicalComplex`)

File path: `ConstructiveContinuum/Core/CubicalComplex.lean`

This file constructs purely computable 2D pruned cubical complexes `𝓚 = (V, E, □)` in Layer 1:

1. **Structural Combinatorial & Summation Primitives**: Choice-free `getAt`, `allUpTo`,
   `countUpTo`, `dedupList`, and `sumRange` reducing directly by `rfl` in the Lean kernel.
2. **Cubical Geometry & `IsValid` Bridge**: Co-initial/co-terminal `SquareCell` representation
   `(bot, right, left, top)`, clean propositional `IsValid` (including Gromov corner uniqueness)
   bridged from computable `checkValid : Bool`, plus automatic distinctness of corners and edges.
3. **Chain / Cochain Operators (`d0`, `d1`, `d0Adj`, `boundary2`)**: Exact `d₁ ∘ d₀ = 0`,
   `∂₁ ∘ ∂₂ = 0`, formal `ℓ₂`-adjointness, and harmonic 1-cochain predicates for `1.4`.
4. **Structural Gaussian Elimination (`ratMatrixRank`) & Betti Numbers**: Fuel-free row-echelon
   basis insertion computing `betti0`, `betti1`, `betti2` without Euler-characteristic shortcuts.
5. **Additive–Multiplicative Dual-Graph Pruning (`dualGraphComplex`)**: Automatic edge/square
   builder with `(src, dst)` deduplication under shared budget `L_×(x) + L_×(w) ≤ B`.
-/

@[expose] public section

namespace ConstructiveContinuum

/-! ### 1. Purely Structural List, Counting, and Rational Range-Sum Primitives -/

namespace CubicalPrim

/-- Total structural index lookup returning default `d` when `i ≥ l.length`. -/
def getAt {α : Type*} (d : α) : List α → ℕ → α
  | [], _ => d
  | x :: _, 0 => x
  | _ :: xs, i + 1 => getAt d xs i

/-- Structural universal quantifier over `0, 1, ..., n - 1`. -/
def allUpTo : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, p => allUpTo n p && p n

theorem of_allUpTo_bool {n : ℕ} {p : ℕ → Bool}
    (h : allUpTo n p = true) {i : ℕ} (hi : i < n) : p i = true := by
  induction n with
  | zero => exfalso; omega
  | succ m ih =>
    unfold allUpTo at h
    rw [Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact ih h.1 hlt
    · exact h.2

theorem of_allUpTo {n : ℕ} {P : ℕ → Prop} [∀ i, Decidable (P i)]
    (h : allUpTo n (fun i => decide (P i)) = true) {i : ℕ} (hi : i < n) : P i :=
  of_decide_eq_true (of_allUpTo_bool h hi)

/-- Structural counter of indices `i < n` satisfying `p i = true`. -/
def countUpTo : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | n + 1, p => countUpTo n p + (if p n then 1 else 0)

/-- Structural sum `∑_{i = 0}^{n - 1} f i` in `ℚ` with zero `Multiset`/`Quotient` overhead. -/
def sumRange : ℕ → (ℕ → ℚ) → ℚ
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

@[simp]
theorem sumRange_zero (f : ℕ → ℚ) : sumRange 0 f = 0 := rfl

@[simp]
theorem sumRange_succ (n : ℕ) (f : ℕ → ℚ) :
    sumRange (n + 1) f = sumRange n f + f n := rfl



theorem cast_countUpTo_eq_sumRange (n : ℕ) (p : ℕ → Bool) :
    ((countUpTo n p : ℕ) : ℚ) = sumRange n (fun i => if p i then (1 : ℚ) else 0) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold countUpTo sumRange
    rw [Nat.cast_add, ih]
    by_cases h : p m = true <;> simp [h]


theorem sumRange_congr {n : ℕ} {f g : ℕ → ℚ} (h : ∀ i < n, f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange_succ]
    rw [ih (fun i hi => h i (by omega)), h m (by omega)]

theorem sumRange_eq_zero {n : ℕ} {f : ℕ → ℚ} (h : ∀ i < n, f i = 0) :
    sumRange n f = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange_succ, ih (fun i hi => h i (by omega)), h m (by omega), add_zero]

theorem sumRange_add (n : ℕ) (f g : ℕ → ℚ) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => simp
  | succ m ih =>
    simp only [sumRange_succ, ih]
    ring

theorem sumRange_sub (n : ℕ) (f g : ℕ → ℚ) :
    sumRange n (fun i => f i - g i) = sumRange n f - sumRange n g := by
  induction n with
  | zero => simp
  | succ m ih =>
    simp only [sumRange_succ, ih]
    ring

theorem sumRange_mul_left (n : ℕ) (c : ℚ) (f : ℕ → ℚ) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by
  induction n with
  | zero => simp
  | succ m ih =>
    simp only [sumRange_succ, ih]
    ring

theorem sumRange_mul_right (n : ℕ) (f : ℕ → ℚ) (c : ℚ) :
    sumRange n (fun i => f i * c) = sumRange n f * c := by
  induction n with
  | zero => simp
  | succ m ih =>
    simp only [sumRange_succ, ih]
    ring

theorem sumRange_nonneg {n : ℕ} {f : ℕ → ℚ} (hf : ∀ i < n, 0 ≤ f i) :
    0 ≤ sumRange n f := by
  induction n with
  | zero => exact le_refl 0
  | succ m ih =>
    simp only [sumRange_succ]
    exact add_nonneg (ih fun i hi => hf i (by omega)) (hf m (by omega))

theorem sumRange_comm (m n : ℕ) (f : ℕ → ℕ → ℚ) :
    sumRange m (fun i => sumRange n (fun j => f i j)) =
      sumRange n (fun j => sumRange m (fun i => f i j)) := by
  induction m with
  | zero =>
    symm
    exact sumRange_eq_zero fun _ _ => rfl
  | succ k ih =>
    simp only [sumRange_succ, ih, ← sumRange_add]

theorem sumRange_single {n idx : ℕ} (hidx : idx < n) (f : ℕ → ℚ)
    (h0 : ∀ j < n, j ≠ idx → f j = 0) :
    sumRange n f = f idx := by
  induction n with
  | zero => exfalso; omega
  | succ m ih =>
    simp only [sumRange_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt | rfl
    · rw [ih hlt (fun j hj hne => h0 j (by omega) hne), h0 m (by omega) (by omega), add_zero]
    · rw [sumRange_eq_zero (fun j hj => h0 j (by omega) (by omega)), zero_add]

theorem sumRange_ite_eq {n idx : ℕ} (hidx : idx < n) (f : ℕ → ℚ) :
    sumRange n (fun j => if idx = j then f j else 0) = f idx := by
  rw [sumRange_single hidx]
  · simp
  · intro j _ hne
    have : idx ≠ j := hne.symm
    simp [this]

/-- Order-preserving structural duplicate removal keeping the first occurrence of each element. -/
def dedupAux {α : Type*} [DecidableEq α] : List α → List α → List α
  | [], acc => acc.reverse
  | x :: xs, acc => if x ∈ acc then dedupAux xs acc else dedupAux xs (x :: acc)

def dedupList {α : Type*} [DecidableEq α] (l : List α) : List α :=
  dedupAux l []

end CubicalPrim

/-! ### 2. Directed Edges, Co-Initial/Co-Terminal Squares & `CubicalComplex2D` -/

/-- Directed 1-cell `src → dst` indexing into `0 .. numVertices - 1`. -/
structure DirectedEdge where
  src : ℕ
  dst : ℕ
  deriving DecidableEq, Repr

namespace DirectedEdge

/-- Vertex incidence predicate `v = e.src ∨ v = e.dst`. -/
def hasVertex (e : DirectedEdge) (v : ℕ) : Prop :=
  e.src = v ∨ e.dst = v

instance (e : DirectedEdge) (v : ℕ) : Decidable (e.hasVertex v) :=
  inferInstanceAs (Decidable (e.src = v ∨ e.dst = v))

/-- Unordered endpoint coincidence `(u₁, v₁) = (u₂, v₂)` or `(u₁, v₁) = (v₂, u₂)`. -/
def sameEndpoints (e₁ e₂ : DirectedEdge) : Prop :=
  (e₁.src = e₂.src ∧ e₁.dst = e₂.dst) ∨ (e₁.src = e₂.dst ∧ e₁.dst = e₂.src)

instance (e₁ e₂ : DirectedEdge) : Decidable (e₁.sameEndpoints e₂) :=
  inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))

/-- Quantifier-free shared-vertex predicate between two `DirectedEdge`s. -/
def shareVertex (e₁ e₂ : DirectedEdge) : Prop :=
  e₁.src = e₂.src ∨ e₁.src = e₂.dst ∨ e₁.dst = e₂.src ∨ e₁.dst = e₂.dst

instance (e₁ e₂ : DirectedEdge) : Decidable (shareVertex e₁ e₂) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

theorem shareVertex_iff_exists (e₁ e₂ : DirectedEdge) :
    shareVertex e₁ e₂ ↔ ∃ v : ℕ, e₁.hasVertex v ∧ e₂.hasVertex v := by
  unfold shareVertex hasVertex
  constructor
  · rintro (h | h | h | h)
    · exact ⟨e₁.src, Or.inl rfl, Or.inl h.symm⟩
    · exact ⟨e₁.src, Or.inl rfl, Or.inr h.symm⟩
    · exact ⟨e₁.dst, Or.inr rfl, Or.inl h.symm⟩
    · exact ⟨e₁.dst, Or.inr rfl, Or.inr h.symm⟩
  · rintro ⟨v, h₁, h₂⟩
    rcases h₁ with rfl | rfl <;> rcases h₂ with h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr (Or.inl h.symm))
    · exact Or.inr (Or.inr (Or.inr h.symm))

end DirectedEdge

/-- Directed 2-cell (commuting square) represented by two co-initial, co-terminal 2-step paths
`v₀₀ --bot--> v₁₀ --right--> v₁₁` and `v₀₀ --left--> v₀₁ --top--> v₁₁`. -/
structure SquareCell where
  bot : ℕ
  right : ℕ
  left  : ℕ
  top   : ℕ
  deriving DecidableEq, Repr

namespace SquareCell

/-- Membership of edge index `e` in the boundary of `sq`. -/
def containsEdge (sq : SquareCell) (e : ℕ) : Prop :=
  e = sq.bot ∨ e = sq.right ∨ e = sq.left ∨ e = sq.top

instance (sq : SquareCell) (e : ℕ) : Decidable (sq.containsEdge e) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

/-- Ordered list `[bot, right, left, top]` of the four boundary edge indices. -/
def edgeIndices (sq : SquareCell) : List ℕ :=
  [sq.bot, sq.right, sq.left, sq.top]

end SquareCell

/-- Finite, purely computable 2D pruned cubical complex `𝓚 = (V, E, □)`. -/
structure CubicalComplex2D (α : Type) where
  vertices : List α
  edges    : List DirectedEdge
  squares  : List SquareCell
  deriving Repr

namespace CubicalComplex2D

/-- Number of 0-cells `|V|`. -/
def numVertices {α : Type} (K : CubicalComplex2D α) : ℕ := K.vertices.length

/-- Number of 1-cells `|E|`. -/
def numEdges {α : Type} (K : CubicalComplex2D α) : ℕ := K.edges.length

/-- Number of 2-cells `|□|`. -/
def numSquares {α : Type} (K : CubicalComplex2D α) : ℕ := K.squares.length

/-- Safe lookup of edge `e` (`⟨0, 0⟩` out of bounds). -/
def edgeAt {α : Type} (K : CubicalComplex2D α) (e : ℕ) : DirectedEdge :=
  CubicalPrim.getAt ⟨0, 0⟩ K.edges e

/-- Safe lookup of square `s` (`⟨0, 0, 0, 0⟩` out of bounds). -/
def squareAt {α : Type} (K : CubicalComplex2D α) (s : ℕ) : SquareCell :=
  CubicalPrim.getAt ⟨0, 0, 0, 0⟩ K.squares s

/-- Degree `k_v` of vertex `v` (number of edges `e < numEdges` incident to `v`). -/
def vertexDegree {α : Type} (K : CubicalComplex2D α) (v : ℕ) : ℕ :=
  CubicalPrim.countUpTo K.numEdges (fun e => decide ((K.edgeAt e).hasVertex v))

/-- Square-shielding count `s(e)` (number of surviving squares `s < numSquares` containing `e`). -/
def edgeSquareCount {α : Type} (K : CubicalComplex2D α) (e : ℕ) : ℕ :=
  CubicalPrim.countUpTo K.numSquares (fun s => decide ((K.squareAt s).containsEdge e))

/-- Clean propositional geometric validity of a 2D cubical complex `𝓚`, including non-degenerate
simple edges, non-degenerate commuting square wiring, and Gromov corner uniqueness. -/
structure IsValid {α : Type} (K : CubicalComplex2D α) : Prop where
  /-- Every edge has distinct endpoints strictly inside `0 .. numVertices - 1`. -/
  edge_bounds : ∀ e < K.numEdges,
    (K.edgeAt e).src < K.numVertices ∧
      (K.edgeAt e).dst < K.numVertices ∧
      (K.edgeAt e).src ≠ (K.edgeAt e).dst
  /-- No two distinct edges share the same unordered pair of endpoints. -/
  edges_simple : ∀ e₁ < K.numEdges, ∀ e₂ < K.numEdges,
    e₁ ≠ e₂ → ¬ (K.edgeAt e₁).sameEndpoints (K.edgeAt e₂)
  /-- Every square has valid edge indices, commuting corner wiring, and distinct diagonals. -/
  square_valid : ∀ s < K.numSquares,
    let sq := K.squareAt s
    sq.bot < K.numEdges ∧ sq.right < K.numEdges ∧
      sq.left < K.numEdges ∧ sq.top < K.numEdges ∧
      (K.edgeAt sq.bot).src = (K.edgeAt sq.left).src ∧
      (K.edgeAt sq.bot).dst = (K.edgeAt sq.right).src ∧
      (K.edgeAt sq.left).dst = (K.edgeAt sq.top).src ∧
      (K.edgeAt sq.right).dst = (K.edgeAt sq.top).dst ∧
      (K.edgeAt sq.bot).dst ≠ (K.edgeAt sq.left).dst ∧
      (K.edgeAt sq.bot).src ≠ (K.edgeAt sq.right).dst
  /-- **Corner Uniqueness**: Any two distinct edges sharing a vertex span at most one square. -/
  corner_unique : ∀ s₁ < K.numSquares, ∀ s₂ < K.numSquares,
    ∀ e₁ < K.numEdges, ∀ e₂ < K.numEdges,
      e₁ ≠ e₂ →
      (K.squareAt s₁).containsEdge e₁ → (K.squareAt s₁).containsEdge e₂ →
      (K.squareAt s₂).containsEdge e₁ → (K.squareAt s₂).containsEdge e₂ →
      DirectedEdge.shareVertex (K.edgeAt e₁) (K.edgeAt e₂) →
      s₁ = s₂

/-- Computable Boolean checker certifying `K.IsValid`. -/
def checkValid {α : Type} (K : CubicalComplex2D α) : Bool :=
  let eb := CubicalPrim.allUpTo K.numEdges fun e =>
    decide ((K.edgeAt e).src < K.numVertices ∧
      (K.edgeAt e).dst < K.numVertices ∧
      (K.edgeAt e).src ≠ (K.edgeAt e).dst)
  let es := CubicalPrim.allUpTo K.numEdges fun e₁ =>
    CubicalPrim.allUpTo K.numEdges fun e₂ =>
      decide (e₁ ≠ e₂ → ¬ (K.edgeAt e₁).sameEndpoints (K.edgeAt e₂))
  let sv := CubicalPrim.allUpTo K.numSquares fun s =>
    let sq := K.squareAt s
    decide (sq.bot < K.numEdges ∧ sq.right < K.numEdges ∧
      sq.left < K.numEdges ∧ sq.top < K.numEdges ∧
      (K.edgeAt sq.bot).src = (K.edgeAt sq.left).src ∧
      (K.edgeAt sq.bot).dst = (K.edgeAt sq.right).src ∧
      (K.edgeAt sq.left).dst = (K.edgeAt sq.top).src ∧
      (K.edgeAt sq.right).dst = (K.edgeAt sq.top).dst ∧
      (K.edgeAt sq.bot).dst ≠ (K.edgeAt sq.left).dst ∧
      (K.edgeAt sq.bot).src ≠ (K.edgeAt sq.right).dst)
  let cu := CubicalPrim.allUpTo K.numSquares fun s₁ =>
    CubicalPrim.allUpTo K.numSquares fun s₂ =>
      CubicalPrim.allUpTo K.numEdges fun e₁ =>
        CubicalPrim.allUpTo K.numEdges fun e₂ =>
          decide (e₁ ≠ e₂ →
            (K.squareAt s₁).containsEdge e₁ → (K.squareAt s₁).containsEdge e₂ →
            (K.squareAt s₂).containsEdge e₁ → (K.squareAt s₂).containsEdge e₂ →
            DirectedEdge.shareVertex (K.edgeAt e₁) (K.edgeAt e₂) →
            s₁ = s₂)
  eb && es && sv && cu

/-- One-shot bridge from executable
`K.checkValid = true` (`by decide`) to propositional `IsValid`. -/
theorem isValid_of_checkValid {α : Type} {K : CubicalComplex2D α}
    (h : K.checkValid = true) : K.IsValid := by
  unfold checkValid at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨heb, hes⟩, hsv⟩, hcu⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he
    exact CubicalPrim.of_allUpTo heb he
  · intro e₁ he₁ e₂ he₂
    have h₁ := CubicalPrim.of_allUpTo_bool hes he₁
    exact CubicalPrim.of_allUpTo h₁ he₂
  · intro s hs
    exact CubicalPrim.of_allUpTo hsv hs
  · intro s₁ hs₁ s₂ hs₂ e₁ he₁ e₂ he₂
    have h₁ := CubicalPrim.of_allUpTo_bool hcu hs₁
    have h₂ := CubicalPrim.of_allUpTo_bool h₁ hs₂
    have h₃ := CubicalPrim.of_allUpTo_bool h₂ he₁
    exact CubicalPrim.of_allUpTo h₃ he₂

/-- In any valid complex, all four corner vertices `(v₀₀, v₁₀, v₀₁, v₁₁)` of every square are
pairwise distinct. -/
theorem IsValid.square_corners_distinct {α : Type} {K : CubicalComplex2D α} (hK : K.IsValid)
    {s : ℕ} (hs : s < K.numSquares) :
    let sq := K.squareAt s
    let v00 := (K.edgeAt sq.bot).src
    let v10 := (K.edgeAt sq.bot).dst
    let v01 := (K.edgeAt sq.left).dst
    let v11 := (K.edgeAt sq.right).dst
    v00 ≠ v10 ∧ v10 ≠ v11 ∧ v00 ≠ v01 ∧ v01 ≠ v11 ∧ v10 ≠ v01 ∧ v00 ≠ v11 := by
  have hsq := hK.square_valid s hs
  dsimp only at hsq ⊢
  rcases hsq with ⟨hb, hr, hl, ht, h00, h10, h01, h11, hdiag1, hdiag2⟩
  have heb_b := (hK.edge_bounds _ hb).2.2
  have heb_r := (hK.edge_bounds _ hr).2.2
  have heb_l := (hK.edge_bounds _ hl).2.2
  have heb_t := (hK.edge_bounds _ ht).2.2
  refine ⟨heb_b, ?_, ?_, ?_, hdiag1, hdiag2⟩
  · rw [h10]; exact heb_r
  · rw [h00]; exact heb_l
  · rw [h01, h11]; exact heb_t

/-- In any valid complex, all four boundary edge indices `(bot, right, left, top)` of every
square are pairwise distinct. -/
theorem IsValid.square_edges_distinct {α : Type} {K : CubicalComplex2D α} (hK : K.IsValid)
    {s : ℕ} (hs : s < K.numSquares) :
    let sq := K.squareAt s
    sq.bot ≠ sq.right ∧ sq.bot ≠ sq.left ∧ sq.bot ≠ sq.top ∧
      sq.right ≠ sq.left ∧ sq.right ≠ sq.top ∧ sq.left ≠ sq.top := by
  have hsq := hK.square_valid s hs
  have hcd := hK.square_corners_distinct hs
  dsimp only at hsq hcd ⊢
  rcases hsq with ⟨_, _, _, _, h00, h10, h01, h11, _, _⟩
  rcases hcd with ⟨hne00_10, _, hne00_01, _, hne10_01, _⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro heq
    have := congrArg (fun e => (K.edgeAt e).src) heq
    rw [← h10] at this
    exact hne00_10 this
  · intro heq
    have := congrArg (fun e => (K.edgeAt e).dst) heq
    exact hne10_01 this
  · intro heq
    have := congrArg (fun e => (K.edgeAt e).src) heq
    rw [← h01] at this
    exact hne00_01 this
  · intro heq
    have := congrArg (fun e => (K.edgeAt e).src) heq
    rw [← h10, ← h00] at this
    exact hne00_10 this.symm
  · intro heq
    have := congrArg (fun e => (K.edgeAt e).src) heq
    rw [← h10, ← h01] at this
    exact hne10_01 this
  · intro heq
    have := congrArg (fun e => (K.edgeAt e).src) heq
    rw [← h00, ← h01] at this
    exact hne00_01 this

/-! ### 3. Cochain / Chain Operators, `ℓ₂`-Inner Products, and Exact Adjointness -/

/-- Signed vertex-edge incidence `veInc K v e ∈ {-1, 0, +1}` (`+1` at `dst`, `-1` at `src`). -/
def veInc {α : Type} (K : CubicalComplex2D α) (v e : ℕ) : ℚ :=
  if v < K.numVertices ∧ e < K.numEdges then
    let ed := K.edgeAt e
    (if ed.dst = v then (1 : ℚ) else 0) - (if ed.src = v then (1 : ℚ) else 0)
  else
    0

/-- Signed edge-square incidence `esInc K e s` (`+bot + right - left - top`). -/
def esInc {α : Type} (K : CubicalComplex2D α) (e s : ℕ) : ℚ :=
  if e < K.numEdges ∧ s < K.numSquares then
    let sq := K.squareAt s
    (if sq.bot = e then (1 : ℚ) else 0) + (if sq.right = e then (1 : ℚ) else 0) -
      (if sq.left = e then (1 : ℚ) else 0) - (if sq.top = e then (1 : ℚ) else 0)
  else
    0

/-- 0-coboundary `d₀ : C⁰(𝓚; ℚ) → C¹(𝓚; ℚ)`, `(d₀ f)(e) = f(e.dst) - f(e.src)`. -/
def d0 {α : Type} (K : CubicalComplex2D α) (f : ℕ → ℚ) (e : ℕ) : ℚ :=
  if e < K.numEdges then f (K.edgeAt e).dst - f (K.edgeAt e).src else 0

/-- 1-coboundary `d₁ : C¹(𝓚; ℚ) → C²(𝓚; ℚ)`,
`(d₁ ω)(sq) = ω(sq.bot) + ω(sq.right) - ω(sq.left) - ω(sq.top)`. -/
def d1 {α : Type} (K : CubicalComplex2D α) (ω : ℕ → ℚ) (s : ℕ) : ℚ :=
  if s < K.numSquares then
    let sq := K.squareAt s
    ω sq.bot + ω sq.right - ω sq.left - ω sq.top
  else
    0

/-- Formal adjoint divergence `d₀ᵀ = ∂₁ : C¹(𝓚; ℚ) → C⁰(𝓚; ℚ)`. -/
def d0Adj {α : Type} (K : CubicalComplex2D α) (ω : ℕ → ℚ) (v : ℕ) : ℚ :=
  CubicalPrim.sumRange K.numEdges (fun e => K.veInc v e * ω e)

/-- 2-chain boundary `∂₂ = d₁ᵀ : C²(𝓚; ℚ) → C¹(𝓚; ℚ)`. -/
def boundary2 {α : Type} (K : CubicalComplex2D α) (τ : ℕ → ℚ) (e : ℕ) : ℚ :=
  CubicalPrim.sumRange K.numSquares (fun s => K.esInc e s * τ s)

/-- Standard `ℓ₂`-inner product on `C⁰(𝓚; ℚ)`. -/
def inner0 {α : Type} (K : CubicalComplex2D α) (f g : ℕ → ℚ) : ℚ :=
  CubicalPrim.sumRange K.numVertices (fun v => f v * g v)

/-- Standard `ℓ₂`-inner product on `C¹(𝓚; ℚ)`. -/
def inner1 {α : Type} (K : CubicalComplex2D α) (ω η : ℕ → ℚ) : ℚ :=
  CubicalPrim.sumRange K.numEdges (fun e => ω e * η e)

/-- Standard `ℓ₂`-inner product on `C²(𝓚; ℚ)`. -/
def inner2 {α : Type} (K : CubicalComplex2D α) (τ σ : ℕ → ℚ) : ℚ :=
  CubicalPrim.sumRange K.numSquares (fun s => τ s * σ s)

/-- Squared `ℓ₂`-norm `‖f‖₀²` on `C⁰(𝓚; ℚ)`. -/
def normSq0 {α : Type} (K : CubicalComplex2D α) (f : ℕ → ℚ) : ℚ := K.inner0 f f

/-- Squared `ℓ₂`-norm `‖ω‖₁²` on `C¹(𝓚; ℚ)`. -/
def normSq1 {α : Type} (K : CubicalComplex2D α) (ω : ℕ → ℚ) : ℚ := K.inner1 ω ω

/-- Squared `ℓ₂`-norm `‖τ‖₂²` on `C²(𝓚; ℚ)`. -/
def normSq2 {α : Type} (K : CubicalComplex2D α) (τ : ℕ → ℚ) : ℚ := K.inner2 τ τ

/-- Harmonic 1-cochain predicate `ω ∈ ker(d₀ᵀ) ∩ ker(d₁)` (representing `H¹(𝓚; ℚ)`). -/
def IsHarmonic1 {α : Type} (K : CubicalComplex2D α) (ω : ℕ → ℚ) : Prop :=
  (∀ v < K.numVertices, K.d0Adj ω v = 0) ∧ (∀ s < K.numSquares, K.d1 ω s = 0)

theorem d0_eq_sumRange_veInc {α : Type} {K : CubicalComplex2D α} (hK : K.IsValid)
    (f : ℕ → ℚ) (e : ℕ) :
    K.d0 f e = CubicalPrim.sumRange K.numVertices (fun v => K.veInc v e * f v) := by
  by_cases he : e < K.numEdges
  · obtain ⟨hsrc, hdst, _⟩ := hK.edge_bounds e he
    have hcongr : CubicalPrim.sumRange K.numVertices (fun v => K.veInc v e * f v) =
        CubicalPrim.sumRange K.numVertices (fun v =>
          (if (K.edgeAt e).dst = v then f v else 0) -
            (if (K.edgeAt e).src = v then f v else 0)) := by
      apply CubicalPrim.sumRange_congr
      intro v hv
      unfold veInc
      simp only [hv, he, and_self, ↓reduceIte, sub_mul]
      congr 1 <;> split <;> ring
    rw [hcongr, CubicalPrim.sumRange_sub,
        CubicalPrim.sumRange_ite_eq hdst f, CubicalPrim.sumRange_ite_eq hsrc f]
    simp [d0, he]
  · simp only [d0, he, ↓reduceIte]
    symm
    apply CubicalPrim.sumRange_eq_zero
    intro v _
    simp [veInc, he]

theorem d1_eq_sumRange_esInc {α : Type} {K : CubicalComplex2D α} (hK : K.IsValid)
    (ω : ℕ → ℚ) (s : ℕ) :
    K.d1 ω s = CubicalPrim.sumRange K.numEdges (fun e => K.esInc e s * ω e) := by
  by_cases hs : s < K.numSquares
  · have hsq := hK.square_valid s hs
    dsimp only at hsq
    rcases hsq with ⟨hb, hr, hl, ht, _⟩
    have hcongr : CubicalPrim.sumRange K.numEdges (fun e => K.esInc e s * ω e) =
        CubicalPrim.sumRange K.numEdges (fun e =>
          ((if (K.squareAt s).bot = e then ω e else 0) +
            (if (K.squareAt s).right = e then ω e else 0)) -
          ((if (K.squareAt s).left = e then ω e else 0) +
            (if (K.squareAt s).top = e then ω e else 0))) := by
      apply CubicalPrim.sumRange_congr
      intro e he
      unfold esInc
      simp only [he, hs, and_self, ↓reduceIte]
      split <;> split <;> split <;> split <;> ring
    rw [hcongr, CubicalPrim.sumRange_sub, CubicalPrim.sumRange_add, CubicalPrim.sumRange_add,
        CubicalPrim.sumRange_ite_eq hb ω, CubicalPrim.sumRange_ite_eq hr ω,
        CubicalPrim.sumRange_ite_eq hl ω, CubicalPrim.sumRange_ite_eq ht ω]
    unfold d1
    simp only [hs, ↓reduceIte]
    ring
  · simp only [d1, hs, ↓reduceIte]
    symm
    apply CubicalPrim.sumRange_eq_zero
    intro e _
    simp [esInc, hs]

/-- **Fundamental Cochain Identity**: `d₁ (d₀ f) = 0` on every valid `CubicalComplex2D`. -/
theorem d1_d0_eq_zero {α : Type} {K : CubicalComplex2D α} (hK : K.IsValid)
    (f : ℕ → ℚ) (s : ℕ) :
    K.d1 (K.d0 f) s = 0 := by
  by_cases hs : s < K.numSquares
  · have hsq := hK.square_valid s hs
    dsimp only at hsq
    rcases hsq with ⟨hb, hr, hl, ht, h00, h10, h01, h11, _⟩
    unfold d1 d0
    simp only [hs, hb, hr, hl, ht, ↓reduceIte]
    rw [h00, h10, h01, h11]
    ring
  · simp [d1, hs]

/-- **Exact `ℓ₂`-Adjointness of `d₀` and `d₀ᵀ` (`∂₁`)**: `⟨d₀ f, ω⟩₁ = ⟨f, d₀ᵀ ω⟩₀`. -/
theorem inner_d0_eq_inner_d0Adj {α : Type} {K : CubicalComplex2D α} (hK : K.IsValid)
    (f ω : ℕ → ℚ) :
    K.inner1 (K.d0 f) ω = K.inner0 f (K.d0Adj ω) := by
  unfold inner1 inner0 d0Adj
  have h1 : CubicalPrim.sumRange K.numEdges (fun e => K.d0 f e * ω e) =
      CubicalPrim.sumRange K.numEdges (fun e =>
        CubicalPrim.sumRange K.numVertices (fun v => f v * (K.veInc v e * ω e))) := by
    apply CubicalPrim.sumRange_congr
    intro e _
    rw [d0_eq_sumRange_veInc hK f e, ← CubicalPrim.sumRange_mul_right]
    apply CubicalPrim.sumRange_congr
    intro v _
    ring
  rw [h1, CubicalPrim.sumRange_comm]
  apply CubicalPrim.sumRange_congr
  intro v _
  exact CubicalPrim.sumRange_mul_left K.numEdges (f v) _

/-- **Exact `ℓ₂`-Adjointness of `d₁` and `∂₂` (`d₁ᵀ`)**: `⟨d₁ ω, τ⟩₂ = ⟨ω, ∂₂ τ⟩₁`. -/
theorem inner_d1_eq_inner_boundary2 {α : Type} {K : CubicalComplex2D α} (hK : K.IsValid)
    (ω τ : ℕ → ℚ) :
    K.inner2 (K.d1 ω) τ = K.inner1 ω (K.boundary2 τ) := by
  unfold inner2 inner1 boundary2
  have h1 : CubicalPrim.sumRange K.numSquares (fun s => K.d1 ω s * τ s) =
      CubicalPrim.sumRange K.numSquares (fun s =>
        CubicalPrim.sumRange K.numEdges (fun e => ω e * (K.esInc e s * τ s))) := by
    apply CubicalPrim.sumRange_congr
    intro s _
    rw [d1_eq_sumRange_esInc hK ω s, ← CubicalPrim.sumRange_mul_right]
    apply CubicalPrim.sumRange_congr
    intro e _
    ring
  rw [h1, CubicalPrim.sumRange_comm]
  apply CubicalPrim.sumRange_congr
  intro e _
  exact CubicalPrim.sumRange_mul_left K.numSquares (ω e) _

/-- **Fundamental Chain Boundary Identity**: `∂₁ (∂₂ τ) = 0` (`d₀ᵀ (boundary2 τ) = 0`). -/
theorem boundary1_boundary2_eq_zero {α : Type} {K : CubicalComplex2D α} (hK : K.IsValid)
    (τ : ℕ → ℚ) (v : ℕ) :
    K.d0Adj (K.boundary2 τ) v = 0 := by
  by_cases hv : v < K.numVertices
  · let δv : ℕ → ℚ := fun u => if v = u then 1 else 0
    have hprobe : K.d0Adj (K.boundary2 τ) v = K.inner0 δv (K.d0Adj (K.boundary2 τ)) := by
      unfold inner0 δv
      have hcongr : CubicalPrim.sumRange K.numVertices
          (fun u => (if v = u then (1 : ℚ) else 0) * K.d0Adj (K.boundary2 τ) u) =
          CubicalPrim.sumRange K.numVertices
            (fun u => if v = u then K.d0Adj (K.boundary2 τ) u else 0) := by
        apply CubicalPrim.sumRange_congr
        intro u _
        split <;> ring
      rw [hcongr, CubicalPrim.sumRange_ite_eq hv]
    rw [hprobe, ← inner_d0_eq_inner_d0Adj hK, ← inner_d1_eq_inner_boundary2 hK]
    unfold inner2
    apply CubicalPrim.sumRange_eq_zero
    intro s _
    rw [d1_d0_eq_zero hK δv s, zero_mul]
  · unfold d0Adj
    apply CubicalPrim.sumRange_eq_zero
    intro e _
    simp [veInc, hv]

/-! ### 4. Fuel-Free Structural Rational Gaussian Elimination & Betti Numbers -/

/-- Compute `v - c • w` on `List ℚ` vectors (purely structural on the first list). -/
def subScaleVec (c : ℚ) : List ℚ → List ℚ → List ℚ
  | [], ys => ys.map (fun y => -c * y)
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x - c * y) :: subScaleVec c xs ys

/-- Scale a `List ℚ` vector by `c : ℚ`. -/
def scaleVec (c : ℚ) (row : List ℚ) : List ℚ :=
  row.map (fun x => c * x)

/-- Find the first non-zero entry `(colIndex, value)` in `row` starting at offset `idx`. -/
def firstNonZeroAux : List ℚ → ℕ → Option (ℕ × ℚ)
  | [], _ => none
  | x :: xs, idx => if x = 0 then firstNonZeroAux xs (idx + 1) else some (idx, x)

/-- Find the leading pivot `(colIndex, value)` of `row : List ℚ`. -/
def firstNonZero (row : List ℚ) : Option (ℕ × ℚ) :=
  firstNonZeroAux row 0

/-- Eliminate column `piv.1` from `row` using monic echelon row `piv.2`. -/
def elimByPivot (row : List ℚ) (piv : ℕ × List ℚ) : List ℚ :=
  let c := CubicalPrim.getAt 0 row piv.1
  if c = 0 then row else subScaleVec c row piv.2

/-- Insert a newly normalized `(pivotCol, monicRow)` into `basis` sorted by `pivotCol`. -/
def insertPivotSorted (p : ℕ × List ℚ) : List (ℕ × List ℚ) → List (ℕ × List ℚ)
  | [] => [p]
  | q :: qs => if p.1 < q.1 then p :: q :: qs else q :: insertPivotSorted p qs

theorem length_insertPivotSorted (p : ℕ × List ℚ) (bs : List (ℕ × List ℚ)) :
    (insertPivotSorted p bs).length = bs.length + 1 := by
  induction bs with
  | nil => rfl
  | cons q qs ih =>
    unfold insertPivotSorted
    split <;> simp [ih]

/-- Reduce `row` against the sorted echelon `basis` and insert if linearly independent. -/
def insertEchelonRow (basis : List (ℕ × List ℚ)) (row : List ℚ) : List (ℕ × List ℚ) :=
  let r' := basis.foldl elimByPivot row
  match firstNonZero r' with
  | none => basis
  | some (col, val) => insertPivotSorted (col, scaleVec val⁻¹ r') basis

/-- Purely structural row-echelon basis of `M : List (List ℚ)` (`rfl`-reducible, zero fuel). -/
def echelonBasis (M : List (List ℚ)) : List (ℕ × List ℚ) :=
  M.foldl insertEchelonRow []

/-- Exact rational matrix rank `rank_ℚ(M) ∈ ℕ` computed via `echelonBasis`. -/
def ratMatrixRank (M : List (List ℚ)) : ℕ :=
  (echelonBasis M).length

@[simp]
theorem ratMatrixRank_nil : ratMatrixRank [] = 0 := rfl

private theorem length_foldl_insertEchelonRow_le (bs : List (ℕ × List ℚ)) (M : List (List ℚ)) :
    (M.foldl insertEchelonRow bs).length ≤ bs.length + M.length := by
  induction M generalizing bs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.foldl_cons, List.length_cons]
    have hstep : (insertEchelonRow bs r).length ≤ bs.length + 1 := by
      dsimp only [insertEchelonRow]
      split
      · omega
      · rw [length_insertPivotSorted]
    have hih := ih (insertEchelonRow bs r)
    omega

/-- Matrix rank never exceeds the number of rows `M.length`. -/
theorem ratMatrixRank_le_length (M : List (List ℚ)) :
    ratMatrixRank M ≤ M.length := by
  unfold ratMatrixRank echelonBasis
  have h := length_foldl_insertEchelonRow_le [] M
  simpa using h

/-- Explicit `|V| × |E|` rational matrix of `∂₁ = d₀ᵀ`. -/
def boundary1Mat {α : Type} (K : CubicalComplex2D α) : List (List ℚ) :=
  (List.range K.numVertices).map fun v =>
    (List.range K.numEdges).map fun e => K.veInc v e

/-- Explicit `|E| × |□|` rational matrix of `∂₂ = d₁ᵀ`. -/
def boundary2Mat {α : Type} (K : CubicalComplex2D α) : List (List ℚ) :=
  (List.range K.numEdges).map fun e =>
    (List.range K.numSquares).map fun s => K.esInc e s

/-- Fraction-free linear combination `a • v - b • w` on `List ℤ`
(purely structural on the first list; zero `WellFounded.fix`, `rfl`-reducible). -/
def subScaleInt (a b : ℤ) : List ℤ → List ℤ → List ℤ
  | [], ys => ys.map (fun y => -b * y)
  | x :: xs, [] => (a * x) :: xs.map (fun t => a * t)
  | x :: xs, y :: ys => (a * x - b * y) :: subScaleInt a b xs ys

def firstNonZeroIntAux : List ℤ → ℕ → Option (ℕ × ℤ)
  | [], _ => none
  | x :: xs, idx => if x = 0 then firstNonZeroIntAux xs (idx + 1) else some (idx, x)

def firstNonZeroInt (row : List ℤ) : Option (ℕ × ℤ) :=
  firstNonZeroIntAux row 0

def elimByIntPivot (row : List ℤ) (piv : ℕ × ℤ × List ℤ) : List ℤ :=
  let c := CubicalPrim.getAt 0 row piv.1
  if c = 0 then row else subScaleInt piv.2.1 c row piv.2.2

def insertIntPivotSorted (p : ℕ × ℤ × List ℤ) :
    List (ℕ × ℤ × List ℤ) → List (ℕ × ℤ × List ℤ)
  | [] => [p]
  | q :: qs => if p.1 < q.1 then p :: q :: qs else q :: insertIntPivotSorted p qs

def insertIntEchelonRow (basis : List (ℕ × ℤ × List ℤ)) (row : List ℤ) :
    List (ℕ × ℤ × List ℤ) :=
  let r' := basis.foldl elimByIntPivot row
  match firstNonZeroInt r' with
  | none => basis
  | some (col, val) => insertIntPivotSorted (col, val, r') basis

/-- Exact `rank_ℚ` of an integer matrix via fraction-free `ℤ` row-echelon elimination. -/
def intMatrixRank (M : List (List ℤ)) : ℕ :=
  (M.foldl insertIntEchelonRow []).length

/-- Integer-valued vertex-edge incidence `veIncInt K v e ∈ {-1, 0, +1}`. -/
def veIncInt {α : Type} (K : CubicalComplex2D α) (v e : ℕ) : ℤ :=
  if v < K.numVertices ∧ e < K.numEdges then
    let ed := K.edgeAt e
    (if ed.dst = v then (1 : ℤ) else 0) - (if ed.src = v then (1 : ℤ) else 0)
  else
    0

/-- Integer-valued edge-square incidence `esIncInt K e s`. -/
def esIncInt {α : Type} (K : CubicalComplex2D α) (e s : ℕ) : ℤ :=
  if e < K.numEdges ∧ s < K.numSquares then
    let sq := K.squareAt s
    (if sq.bot = e then (1 : ℤ) else 0) + (if sq.right = e then (1 : ℤ) else 0) -
      (if sq.left = e then (1 : ℤ) else 0) - (if sq.top = e then (1 : ℤ) else 0)
  else
    0

def boundary1MatInt {α : Type} (K : CubicalComplex2D α) : List (List ℤ) :=
  (List.range K.numVertices).map fun v =>
    (List.range K.numEdges).map fun e => K.veIncInt v e

def boundary2MatInt {α : Type} (K : CubicalComplex2D α) : List (List ℤ) :=
  (List.range K.numEdges).map fun e =>
    (List.range K.numSquares).map fun s => K.esIncInt e s

/-- Connected-component count `β₀(𝓚) = |V| - rank_ℚ(∂₁)`. -/
def betti0 {α : Type} (K : CubicalComplex2D α) : ℕ :=
  K.numVertices - intMatrixRank K.boundary1MatInt

/-- First Betti number `β₁(𝓚) = (|E| - rank_ℚ(∂₁)) - rank_ℚ(∂₂)` via exact elimination. -/
def betti1 {α : Type} (K : CubicalComplex2D α) : ℕ :=
  (K.numEdges - intMatrixRank K.boundary1MatInt) - intMatrixRank K.boundary2MatInt

/-- Second Betti number `β₂(𝓚) = |□| - rank_ℚ(∂₂)` (detects closed 2-cycles such as `∂[0,1]³`). -/
def betti2 {α : Type} (K : CubicalComplex2D α) : ℕ :=
  K.numSquares - intMatrixRank K.boundary2MatInt

end CubicalComplex2D

/-! ### 5. Standard Geometric Complexes & Shared-Budget Dual-Graph Builder -/

namespace CubicalExamples

/-- Find the first index of `x` in `l : List α` starting from `idx`. -/
def indexOfAux {α : Type*} [DecidableEq α] (x : α) : List α → ℕ → Option ℕ
  | [], _ => none
  | y :: ys, idx => if x = y then some idx else indexOfAux x ys (idx + 1)

def indexOfOpt {α : Type*} [DecidableEq α] (x : α) (l : List α) : Option ℕ :=
  indexOfAux x l 0

/-- Purely structural dual-graph builder on a pre-filtered vertex list
(`rfl`/`decide`-reducible). -/
def dualGraphComplexOfVerts (verts : List (ℕ × ℕ)) (primes : List ℕ) :
    CubicalComplex2D (ℕ × ℕ) :=
  let ps := (CubicalPrim.dedupList primes).filter fun p => decide (2 ≤ p)
  let addEdgeTarget (u : ℕ) (target : ℕ × ℕ) : List DirectedEdge :=
    match indexOfOpt target verts with
    | some v => if u ≠ v then [⟨u, v⟩] else []
    | none => []
  let rawEdges : List DirectedEdge :=
    (List.range verts.length).foldl (fun acc u =>
      let q := CubicalPrim.getAt (1, 1) verts u
      let shearEdges := addEdgeTarget u (shearR q) ++ addEdgeTarget u (shearL q)
      let multEdges := ps.foldl (fun macc p =>
        macc ++ addEdgeTarget u (p * q.1, q.2) ++ addEdgeTarget u (q.1, p * q.2)) []
      acc ++ shearEdges ++ multEdges) []
  let edges := CubicalPrim.dedupList rawEdges
  let mkSquareFromTargets (p00 p10 p01 p11 : ℕ × ℕ) : List SquareCell :=
    match indexOfOpt p00 verts, indexOfOpt p10 verts,
          indexOfOpt p01 verts, indexOfOpt p11 verts with
    | some v00, some v10, some v01, some v11 =>
      match indexOfOpt ⟨v00, v10⟩ edges, indexOfOpt ⟨v10, v11⟩ edges,
            indexOfOpt ⟨v00, v01⟩ edges, indexOfOpt ⟨v01, v11⟩ edges with
      | some eb, some er, some el, some et => [⟨eb, er, el, et⟩]
      | _, _, _, _ => []
    | _, _, _, _ => []
  let rawSquares : List SquareCell :=
    verts.foldl (fun sacc q =>
      let crossSq := ps.foldl (fun cacc p₁ =>
        ps.foldl (fun cacc2 p₂ =>
          cacc2 ++ mkSquareFromTargets q (p₁ * q.1, q.2) (q.1, p₂ * q.2) (p₁ * q.1, p₂ * q.2))
          cacc) []
      let sameSq := ps.foldl (fun xacc p₁ =>
        ps.foldl (fun xacc2 p₂ =>
          if p₁ < p₂ then
            xacc2 ++
              mkSquareFromTargets q (p₁ * q.1, q.2) (p₂ * q.1, q.2) (p₁ * p₂ * q.1, q.2) ++
              mkSquareFromTargets q (q.1, p₁ * q.2) (q.1, p₂ * q.2) (q.1, p₁ * p₂ * q.2)
          else xacc2) xacc) []
      sacc ++ crossSq ++ sameSq) []
  { vertices := verts
    edges := edges
    squares := CubicalPrim.dedupList rawSquares }

/-- Automatic 2D pruned cubical complex on `(ℕ × ℕ)` under shared budget `L_×(x) + L_×(w) ≤ B`. -/
def dualGraphComplex (candidates : List (ℕ × ℕ)) (primes : List ℕ) (B : ℕ) :
    CubicalComplex2D (ℕ × ℕ) :=
  let verts := (CubicalPrim.dedupList candidates).filter fun q =>
    decide (0 < q.1 ∧ 0 < q.2 ∧ SternBrocot.natPairBudget q.1 q.2 ≤ B)
  dualGraphComplexOfVerts verts primes

/-- (a) Solid unit square `[0, 1]²` (`4` vertices, `4` edges, `1` square):
 `(β₀, β₁, β₂) = (1, 0, 0)`. -/
def unitSquareComplex : CubicalComplex2D (ℕ × ℕ) where
  vertices := [(0, 0), (1, 0), (0, 1), (1, 1)]
  edges    := [⟨0, 1⟩, ⟨1, 3⟩, ⟨0, 2⟩, ⟨2, 3⟩]
  squares  := [⟨0, 1, 2, 3⟩]

/-- (b) Punctured square boundary `∂[0, 1]²`
(`4` vertices, `4` edges, `0` squares): `(β₀, β₁) = (1, 1)`. -/
def puncturedSquareComplex : CubicalComplex2D (ℕ × ℕ) where
  vertices := [(0, 0), (1, 0), (0, 1), (1, 1)]
  edges    := [⟨0, 1⟩, ⟨1, 3⟩, ⟨0, 2⟩, ⟨2, 3⟩]
  squares  := []

/-- (c) Hollow 3D cube `∂[0, 1]³ ≅ S²` (`8` vertices, `12` edges, `6` squares):
`(β₀, β₁, β₂) = (1, 0, 1)` (defeating naive planar Euler characteristic `12 - 8 - 6 = -2`). -/
def hollowCubeComplex : CubicalComplex2D (ℕ × ℕ × ℕ) where
  vertices :=
    [(0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, 0),
     (0, 0, 1), (1, 0, 1), (0, 1, 1), (1, 1, 1)]
  edges :=
    [⟨0, 1⟩, ⟨2, 3⟩, ⟨4, 5⟩, ⟨6, 7⟩,
     ⟨0, 2⟩, ⟨1, 3⟩, ⟨4, 6⟩, ⟨5, 7⟩,
     ⟨0, 4⟩, ⟨1, 5⟩, ⟨2, 6⟩, ⟨3, 7⟩]
  squares :=
    [⟨0, 5, 4, 1⟩, ⟨2, 7, 6, 3⟩,
     ⟨0, 9, 8, 2⟩, ⟨1, 11, 10, 3⟩,
     ⟨4, 10, 8, 6⟩, ⟨5, 11, 9, 7⟩]

/-- (d1) Shared-budget `B = 2` additive-multiplicative 5-cycle bypassing composite barrier `(8, 3)`
(`L(8) + L(3) = 4 > 2` pruned): `V = 5, E = 5, □ = 0`, `(β₀, β₁) = (1, 1)`. -/
def barrierLoopB2 : CubicalComplex2D (ℕ × ℕ) :=
  dualGraphComplex [(1, 1), (2, 1), (2, 3), (5, 3), (8, 3), (5, 1)] [2, 3, 5] 2

/-- (d2) Shared-budget `B = 2` dual complex bypassing composite barrier `(12, 5)` (`L(12)+L(5)=4>2`
pruned), featuring `2` surviving commuting squares glued across an unshielded `shearR` bridge
`(2, 5) → (7, 5)`: `V = 6, E = 8, □ = 2`, `(β₀, β₁, β₂) = (1, 1, 0)`. -/
def barrier12_5ComplexB2 : CubicalComplex2D (ℕ × ℕ) :=
  dualGraphComplex [(1, 1), (2, 1), (1, 5), (2, 5), (7, 1), (7, 5), (12, 5)] [2, 5, 7] 2

/-! ### 6. Compile-Time Kernel Sanity Witnesses (`decide` / `rfl`) -/

private theorem wordLen_ofPosNat_prime_cc {p : ℕ} (hp : Nat.Prime p) :
    (PrimeVec.ofPosNat p).wordLen = 1 := by
  rw [PrimeVec.ofPosNat_prime ⟨p, hp⟩, PrimeVec.wordLen_single]; rfl

theorem barrierLoopB2_eq :
    barrierLoopB2 =
      dualGraphComplexOfVerts [(1, 1), (2, 1), (2, 3), (5, 3), (5, 1)] [2, 3, 5] := by
  have h2 : (PrimeVec.ofPosNat 2).wordLen = 1 := wordLen_ofPosNat_prime_cc (by decide)
  have h3 : (PrimeVec.ofPosNat 3).wordLen = 1 := wordLen_ofPosNat_prime_cc (by decide)
  have h5 : (PrimeVec.ofPosNat 5).wordLen = 1 := wordLen_ofPosNat_prime_cc (by decide)
  have h8 : (PrimeVec.ofPosNat 8).wordLen = 3 := by
    have heq : (8 : ℕ) = 2 * 2 * 2 := rfl
    rw [heq, PrimeVec.ofPosNat_mul (by omega) (by omega),
        PrimeVec.ofPosNat_mul (by omega) (by omega),
        PrimeVec.wordLen_add_of_nonneg
          (fun q => by rw [PrimeVec.add_apply]; have := PrimeVec.ofPosNat_nonneg 2 q; omega)
          (PrimeVec.ofPosNat_nonneg 2),
        PrimeVec.wordLen_add_of_nonneg
          (PrimeVec.ofPosNat_nonneg 2) (PrimeVec.ofPosNat_nonneg 2), h2]
  unfold barrierLoopB2 dualGraphComplex
  simp [CubicalPrim.dedupList, CubicalPrim.dedupAux, SternBrocot.natPairBudget, h2, h3, h5, h8]

theorem barrier12_5ComplexB2_eq :
    barrier12_5ComplexB2 =
      dualGraphComplexOfVerts [(1, 1), (2, 1), (1, 5), (2, 5), (7, 1), (7, 5)] [2, 5, 7] := by
  have h2 : (PrimeVec.ofPosNat 2).wordLen = 1 := wordLen_ofPosNat_prime_cc (by decide)
  have h3 : (PrimeVec.ofPosNat 3).wordLen = 1 := wordLen_ofPosNat_prime_cc (by decide)
  have h5 : (PrimeVec.ofPosNat 5).wordLen = 1 := wordLen_ofPosNat_prime_cc (by decide)
  have h7 : (PrimeVec.ofPosNat 7).wordLen = 1 := wordLen_ofPosNat_prime_cc (by decide)
  have h12 : (PrimeVec.ofPosNat 12).wordLen = 3 := by
    have heq : (12 : ℕ) = 2 * 2 * 3 := rfl
    rw [heq, PrimeVec.ofPosNat_mul (by omega) (by omega),
        PrimeVec.ofPosNat_mul (by omega) (by omega),
        PrimeVec.wordLen_add_of_nonneg
          (fun q => by rw [PrimeVec.add_apply]; have := PrimeVec.ofPosNat_nonneg 2 q; omega)
          (PrimeVec.ofPosNat_nonneg 3),
        PrimeVec.wordLen_add_of_nonneg
          (PrimeVec.ofPosNat_nonneg 2) (PrimeVec.ofPosNat_nonneg 2), h2, h3]
  unfold barrier12_5ComplexB2 dualGraphComplex
  simp [CubicalPrim.dedupList, CubicalPrim.dedupAux, SternBrocot.natPairBudget, h2, h5, h7, h12]

theorem valid_unitSquareComplex : unitSquareComplex.IsValid :=
  CubicalComplex2D.isValid_of_checkValid (by decide)

theorem valid_puncturedSquareComplex : puncturedSquareComplex.IsValid :=
  CubicalComplex2D.isValid_of_checkValid (by decide)

theorem valid_hollowCubeComplex : hollowCubeComplex.IsValid :=
  CubicalComplex2D.isValid_of_checkValid (by decide)

theorem valid_barrierLoopB2 : barrierLoopB2.IsValid := by
  rw [barrierLoopB2_eq]
  exact CubicalComplex2D.isValid_of_checkValid (by decide)

theorem valid_barrier12_5ComplexB2 : barrier12_5ComplexB2.IsValid := by
  rw [barrier12_5ComplexB2_eq]
  exact CubicalComplex2D.isValid_of_checkValid (by decide)

example : (unitSquareComplex.betti0, unitSquareComplex.betti1, unitSquareComplex.betti2) =
    (1, 0, 0) := rfl

example : (puncturedSquareComplex.betti0, puncturedSquareComplex.betti1) = (1, 1) := rfl

example : (hollowCubeComplex.betti0, hollowCubeComplex.betti1, hollowCubeComplex.betti2) =
    (1, 0, 1) := rfl

example : (barrierLoopB2.numVertices, barrierLoopB2.numEdges, barrierLoopB2.numSquares) =
    (5, 5, 0) := by
  rw [barrierLoopB2_eq]; rfl

example : (barrierLoopB2.betti0, barrierLoopB2.betti1) = (1, 1) := by
  rw [barrierLoopB2_eq]; rfl

example :
    (barrier12_5ComplexB2.numVertices, barrier12_5ComplexB2.numEdges,
      barrier12_5ComplexB2.numSquares) = (6, 8, 2) := by
  rw [barrier12_5ComplexB2_eq]; rfl

example :
    (barrier12_5ComplexB2.betti0, barrier12_5ComplexB2.betti1, barrier12_5ComplexB2.betti2) =
      (1, 1, 0) := by
  rw [barrier12_5ComplexB2_eq]; rfl

end CubicalExamples

end ConstructiveContinuum
