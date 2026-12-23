/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Core.SternBrocot
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Homogeneous Three-Term Kirchhoff Gate and Exact Frontier Conservation (`HomogeneousKirchhoff`)

File path: `ConstructiveContinuum/Core/HomogeneousKirchhoff.lean`

This file lifts the classical 1D Lewis–Zagier / Ruelle transfer relation back to the 2D
homogeneous cone `(x, w) ∈ ℕ_{>0}²`, stripping away complex exponents `(z + 1)^{-2s}` and
infinite-series tail truncations:

1. **Homogeneous Shear Steps (`shearR`, `shearL`)**: Exact alignment with `SternBrocot.evalPair`
   (`(x + w, w)` and `(x, x + w)`), preserving positivity and coprimality.
2. **Three-Term Kirchhoff Conservation & Defect**: `Ψ(x, w) = Ψ(x + w, w) + Ψ(x, x + w)` over
   arbitrary `AddCommMonoid`s and local source defect `kirchhoffDefect` over `AddCommGroup`s.
3. **Finite Pruning Cuts (`CutTree`) & Discrete Gauss Law**: Inductive stopping plans covering
   uniform shells and adaptive shared-budget horizons (`bySharedBudget`), with `List.Nodup`
   uniqueness, exact frontier flux conservation, and bulk-defect Gauss divergence identity.
4. **Even / Odd Channel Decomposition & Canonical Witnesses**: Exact decoupling into symmetric
   `evenPart` and antisymmetric `oddPart`, symmetric-cut annihilation of the odd channel, and
   closed-form rational witnesses `hypDensity` (`even`) and `chiralKirchhoff` (`odd`).
-/

@[expose] public section

namespace ConstructiveContinuum

/-! ### 1. Finite Binary Pruning Plans (`CutTree`) and Homogeneous Shears -/

/-- Swap the two components `(x, w) ↦ (w, x)` of a natural-number pair. -/
def swapPair (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.2, p.1)

@[simp]
theorem swapPair_swapPair (p : ℕ × ℕ) : swapPair (swapPair p) = p :=
  Prod.ext rfl rfl

/-- Right homogeneous parabolic shear `(x, w) ↦ (x + w, w)` (corresponds to prepending `.R`). -/
def shearR (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.1 + p.2, p.2)

/-- Left homogeneous parabolic shear `(x, w) ↦ (x, x + w)` (corresponds to prepending `.L`). -/
def shearL (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.1, p.1 + p.2)

@[simp]
theorem swapPair_shearR (p : ℕ × ℕ) : swapPair (shearR p) = shearL (swapPair p) :=
  Prod.ext rfl (Nat.add_comm p.1 p.2)

@[simp]
theorem swapPair_shearL (p : ℕ × ℕ) : swapPair (shearL p) = shearR (swapPair p) :=
  Prod.ext (Nat.add_comm p.1 p.2) rfl

@[simp]
theorem evalPair_cons_R_eq_shearR (w : SBWord) :
    SternBrocot.evalPair (.R :: w) = shearR (SternBrocot.evalPair w) := rfl

@[simp]
theorem evalPair_cons_L_eq_shearL (w : SBWord) :
    SternBrocot.evalPair (.L :: w) = shearL (SternBrocot.evalPair w) := rfl

/-- Strictly positive quadrant predicate `0 < x ∧ 0 < w` on `ℕ × ℕ`. -/
def PosPair (p : ℕ × ℕ) : Prop :=
  0 < p.1 ∧ 0 < p.2

/-- Primitive cone predicate `0 < x ∧ 0 < w ∧ gcd(x, w) = 1` on `ℕ × ℕ`. -/
def IsPrimitivePair (p : ℕ × ℕ) : Prop :=
  0 < p.1 ∧ 0 < p.2 ∧ Nat.Coprime p.1 p.2

theorem posPair_one : PosPair (1, 1) := ⟨Nat.one_pos, Nat.one_pos⟩

theorem isPrimitivePair_one : IsPrimitivePair (1, 1) :=
  ⟨Nat.one_pos, Nat.one_pos, by decide⟩

theorem PosPair.swap {p : ℕ × ℕ} (hp : PosPair p) : PosPair (swapPair p) :=
  ⟨hp.2, hp.1⟩

theorem PosPair.shearR {p : ℕ × ℕ} (hp : PosPair p) : PosPair (shearR p) :=
  ⟨Nat.add_pos_left hp.1 p.2, hp.2⟩

theorem PosPair.shearL {p : ℕ × ℕ} (hp : PosPair p) : PosPair (shearL p) :=
  ⟨hp.1, Nat.add_pos_left hp.1 p.2⟩

theorem IsPrimitivePair.posPair {p : ℕ × ℕ} (hp : IsPrimitivePair p) : PosPair p :=
  ⟨hp.1, hp.2.1⟩

theorem IsPrimitivePair.swap {p : ℕ × ℕ} (hp : IsPrimitivePair p) :
    IsPrimitivePair (swapPair p) := by
  refine ⟨hp.2.1, hp.1, ?_⟩
  unfold Nat.Coprime
  rw [Nat.gcd_comm]
  exact hp.2.2

theorem IsPrimitivePair.shearR {p : ℕ × ℕ} (hp : IsPrimitivePair p) :
    IsPrimitivePair (shearR p) := by
  refine ⟨Nat.add_pos_left hp.1 p.2, hp.2.1, ?_⟩
  unfold Nat.Coprime
  dsimp only [ConstructiveContinuum.shearR]
  rw [SternBrocot.gcd_add_self_left]
  exact hp.2.2

theorem IsPrimitivePair.shearL {p : ℕ × ℕ} (hp : IsPrimitivePair p) :
    IsPrimitivePair (shearL p) := by
  refine ⟨hp.1, Nat.add_pos_left hp.1 p.2, ?_⟩
  unfold Nat.Coprime
  dsimp only [ConstructiveContinuum.shearL]
  rw [SternBrocot.gcd_add_self_right]
  exact hp.2.2

theorem isPrimitivePair_evalPair (w : SBWord) :
    IsPrimitivePair (SternBrocot.evalPair w) :=
  let ⟨ha, hb⟩ := SternBrocot.evalPair_pos w
  ⟨ha, hb, SternBrocot.evalPair_coprime w⟩

/-- Finite binary pruning plan (stopping tree) specifying where homogeneous branching halts as
a frontier leaf (`leaf`) versus splits into `shearR` and `shearL` children (`branch tR tL`). -/
inductive CutTree : Type
  | leaf : CutTree
  | branch (tR tL : CutTree) : CutTree
  deriving DecidableEq, Repr

namespace CutTree

/-- Mirror reflection swapping `R`- and `L`-subtrees at every level. -/
def mirror : CutTree → CutTree
  | .leaf => .leaf
  | .branch tR tL => .branch tL.mirror tR.mirror

@[simp]
theorem mirror_mirror (t : CutTree) : t.mirror.mirror = t := by
  induction t with
  | leaf => rfl
  | branch tR tL ihR ihL => simp [mirror, ihR, ihL]

/-- Complete uniform binary pruning shell of depth `d` (`2^d` frontier leaves). -/
def uniform : ℕ → CutTree
  | 0 => .leaf
  | d + 1 => .branch (uniform d) (uniform d)

@[simp]
theorem mirror_uniform (d : ℕ) : (uniform d).mirror = uniform d := by
  induction d with
  | zero => rfl
  | succ k ih => simp [uniform, mirror, ih]

/-- Fuel-bounded adaptive pruning plan splitting `p` whenever `split? p = true`. -/
def byPred : ℕ → (ℕ × ℕ → Bool) → ℕ × ℕ → CutTree
  | 0, _, _ => .leaf
  | fuel + 1, split?, p =>
    if split? p then
      .branch (byPred fuel split? (shearR p)) (byPred fuel split? (shearL p))
    else
      .leaf

/-- Adaptive pruning plan induced by the shared multiplicative word-length budget
`L_×(x) + L_×(w) ≤ B`, halting immediately once a state exceeds budget `B`. -/
def bySharedBudget (fuel B : ℕ) (p : ℕ × ℕ) : CutTree :=
  byPred fuel (fun q => decide (SternBrocot.natPairBudget q.1 q.2 ≤ B)) p

theorem mirror_byPred_swap {fuel : ℕ} {split? : ℕ × ℕ → Bool}
    (hsym : ∀ q, split? (swapPair q) = split? q) (p : ℕ × ℕ) :
    (byPred fuel split? (swapPair p)).mirror = byPred fuel split? p := by
  induction fuel generalizing p with
  | zero => rfl
  | succ k ih =>
    unfold byPred
    rw [hsym p]
    split
    · simp only [mirror, ← swapPair_shearR, ← swapPair_shearL, ih]
    · rfl

/-- Any swap-symmetric adaptive budget rule produces a mirror-symmetric `CutTree` when rooted
on the diagonal `(x, x)` (`σ = 1/2`). -/
theorem mirror_byPred_diag {fuel : ℕ} {split? : ℕ × ℕ → Bool}
    (hsym : ∀ q, split? (swapPair q) = split? q) (x : ℕ) :
    (byPred fuel split? (x, x)).mirror = byPred fuel split? (x, x) :=
  mirror_byPred_swap hsym (x, x)

theorem mirror_bySharedBudget_diag (fuel B x : ℕ) :
    (bySharedBudget fuel B (x, x)).mirror = bySharedBudget fuel B (x, x) := by
  apply mirror_byPred_diag
  intro q
  unfold SternBrocot.natPairBudget swapPair
  dsimp only
  rw [Nat.add_comm]

/-- Frontier leaves in `(ℕ × ℕ)` generated from root `p` along pruning plan `t`. -/
def frontierNodes : CutTree → ℕ × ℕ → List (ℕ × ℕ)
  | .leaf, p => [p]
  | .branch tR tL, p => tR.frontierNodes (shearR p) ++ tL.frontierNodes (shearL p)

/-- Internal branching nodes in `(ℕ × ℕ)` visited prior to halting along `t`. -/
def internalNodes : CutTree → ℕ × ℕ → List (ℕ × ℕ)
  | .leaf, _ => []
  | .branch tR tL, p => p :: (tR.internalNodes (shearR p) ++ tL.internalNodes (shearL p))

/-- Frontier leaves in `SBWord` generated from root word `w` along pruning plan `t`. -/
def frontierWords : CutTree → SBWord → List SBWord
  | .leaf, w => [w]
  | .branch tR tL, w => tR.frontierWords (.R :: w) ++ tL.frontierWords (.L :: w)

/-- Exact binary tree leaf-to-branch Euler count: `|frontier| = |internal| + 1`. -/
theorem length_frontierNodes_eq_internal_add_one (t : CutTree) (p : ℕ × ℕ) :
    (t.frontierNodes p).length = (t.internalNodes p).length + 1 := by
  induction t generalizing p with
  | leaf => rfl
  | branch tR tL ihR ihL =>
    simp only [frontierNodes, internalNodes, List.length_append, List.length_cons, ihR, ihL]
    omega

/-- `evalPair` intertwines `frontierWords` with `frontierNodes` identically. -/
theorem frontierNodes_evalPair (t : CutTree) (w : SBWord) :
    t.frontierNodes (SternBrocot.evalPair w) =
      (t.frontierWords w).map SternBrocot.evalPair := by
  induction t generalizing w with
  | leaf => rfl
  | branch tR tL ihR ihL =>
    simp only [frontierNodes, frontierWords, List.map_append,
      ← evalPair_cons_R_eq_shearR, ← evalPair_cons_L_eq_shearL, ihR, ihL]

theorem frontierNodes_mirror_swap (t : CutTree) (p : ℕ × ℕ) :
    t.mirror.frontierNodes (swapPair p) = ((t.frontierNodes p).map swapPair).reverse := by
  induction t generalizing p with
  | leaf => rfl
  | branch tR tL ihR ihL =>
    simp only [mirror, frontierNodes, ← swapPair_shearL, ← swapPair_shearR,
      ihL, ihR, List.map_append, List.reverse_append]

theorem mem_frontierNodes_posPair {t : CutTree} {p q : ℕ × ℕ}
    (hp : PosPair p) (hq : q ∈ t.frontierNodes p) : PosPair q := by
  induction t generalizing p with
  | leaf =>
    simp only [frontierNodes, List.mem_singleton] at hq
    rwa [hq]
  | branch tR tL ihR ihL =>
    rcases List.mem_append.mp hq with hR | hL
    · exact ihR hp.shearR hR
    · exact ihL hp.shearL hL

theorem mem_frontierNodes_primitive {t : CutTree} {p q : ℕ × ℕ}
    (hp : IsPrimitivePair p) (hq : q ∈ t.frontierNodes p) : IsPrimitivePair q := by
  induction t generalizing p with
  | leaf =>
    simp only [frontierNodes, List.mem_singleton] at hq
    rwa [hq]
  | branch tR tL ihR ihL =>
    rcases List.mem_append.mp hq with hR | hL
    · exact ihR hp.shearR hR
    · exact ihL hp.shearL hL

private theorem exists_prefix_of_mem_frontierWords {t : CutTree} {w u : SBWord}
    (hu : u ∈ t.frontierWords w) : ∃ pre : SBWord, u = pre ++ w := by
  induction t generalizing w with
  | leaf =>
    simp only [frontierWords, List.mem_singleton] at hu
    exact ⟨[], by simp [hu]⟩
  | branch tR tL ihR ihL =>
    rcases List.mem_append.mp hu with hR | hL
    · obtain ⟨pre, rfl⟩ := ihR hR
      exact ⟨pre ++ [.R], by simp [List.append_assoc]⟩
    · obtain ⟨pre, rfl⟩ := ihL hL
      exact ⟨pre ++ [.L], by simp [List.append_assoc]⟩

private theorem snoc_inj {α : Type*} {l₁ l₂ : List α} {a b : α}
    (h : l₁ ++ [a] = l₂ ++ [b]) : l₁ = l₂ ∧ a = b := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil =>
      simp only [List.nil_append, List.cons.injEq, and_true] at h
      exact ⟨rfl, h⟩
    | cons _ ys =>
      have hlen := congrArg List.length h
      simp only [List.nil_append, List.cons_append,
        List.length_cons, List.length_append] at hlen
      omega
  | cons x xs ih =>
    cases l₂ with
    | nil =>
      have hlen := congrArg List.length h
      simp only [List.cons_append, List.length_cons, List.length_append,
         List.nil_append] at hlen
      omega
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, htail⟩ := h
      obtain ⟨rfl, rfl⟩ := ih htail
      exact ⟨rfl, rfl⟩

private theorem append_cancel_right_eq {α : Type*} {l₁ l₂ s : List α}
    (h : l₁ ++ s = l₂ ++ s) : l₁ = l₂ := by
  induction s generalizing l₁ l₂ with
  | nil => simpa using h
  | cons a ts ih =>
    have h' : (l₁ ++ [a]) ++ ts = (l₂ ++ [a]) ++ ts := by
      simpa [List.append_assoc] using h
    exact (snoc_inj (ih h')).1

private theorem nodup_append_of_disjoint {α : Type*} {l₁ l₂ : List α}
    (d₁ : l₁.Nodup) (d₂ : l₂.Nodup) (hdj : ∀ x, x ∈ l₁ → x ∈ l₂ → False) :
    (l₁ ++ l₂).Nodup := by
  induction d₁ with
  | nil => simpa using d₂
  | @cons a as ha_ne _ ih =>
    rw [List.cons_append]
    refine List.Pairwise.cons ?_
      (ih fun x hx1 hx2 => hdj x (List.mem_cons.mpr (Or.inr hx1)) hx2)
    intro b hb
    rcases List.mem_append.mp hb with hbas | hbl₂
    · exact ha_ne b hbas
    · intro heq
      subst heq
      exact hdj a (List.mem_cons.mpr (Or.inl rfl)) hbl₂

private theorem nodup_map_of_injective {α β : Type*} {f : α → β}
    (hf : Function.Injective f) {l : List α} (hl : l.Nodup) :
    (l.map f).Nodup := by
  induction hl with
  | nil => exact List.Pairwise.nil
  | @cons a _ ha_ne _ ih =>
    rw [List.map_cons]
    refine List.Pairwise.cons ?_ ih
    intro b hb heq
    rcases List.mem_map.mp hb with ⟨x, hx, rfl⟩
    exact ha_ne x hx (hf heq)

/-- Every `frontierWords t w` list consists of pairwise distinct words (`Nodup`). -/
theorem nodup_frontierWords (t : CutTree) (w : SBWord) : (t.frontierWords w).Nodup := by
  induction t generalizing w with
  | leaf =>
    exact List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil
  | branch tR tL ihR ihL =>
    refine nodup_append_of_disjoint (ihR (.R :: w)) (ihL (.L :: w)) ?_
    intro u huR huL
    obtain ⟨p₁, hp₁⟩ := exists_prefix_of_mem_frontierWords huR
    obtain ⟨p₂, hp₂⟩ := exists_prefix_of_mem_frontierWords huL
    have heq : (p₁ ++ [.R]) ++ w = (p₂ ++ [.L]) ++ w := by
      calc
        (p₁ ++ [.R]) ++ w = p₁ ++ (.R :: w) := List.append_assoc p₁ [.R] w
        _ = u := hp₁.symm
        _ = p₂ ++ (.L :: w) := hp₂
        _ = (p₂ ++ [.L]) ++ w := by simp [List.append_assoc]
    have hstep := (snoc_inj (append_cancel_right_eq heq)).2
    exact SBStep.noConfusion hstep

/-- Every `frontierNodes t p` starting from a primitive root `p` has no duplicate points. -/
theorem nodup_frontierNodes_of_primitive {p : ℕ × ℕ} (hp : IsPrimitivePair p) (t : CutTree) :
    (t.frontierNodes p).Nodup := by
  have heval : SternBrocot.evalPair (SternBrocot.pairToWord p.1 p.2) = p :=
    SternBrocot.evalPair_pairToWord hp.1 hp.2.1 hp.2.2
  rw [← heval, frontierNodes_evalPair]
  exact nodup_map_of_injective SternBrocot.evalPair_injective (nodup_frontierWords t _)

end CutTree

/-! ### 2. Homogeneous Kirchhoff Law, Frontier Flux Conservation & Discrete Gauss Law -/

namespace HomogeneousKirchhoff

/-- Outgoing homogeneous two-branch sum `Ψ(x + w, w) + Ψ(x, x + w)`. -/
def kirchhoffOut {M : Type*} [AddCommMonoid M] (Ψ : ℕ × ℕ → M) (p : ℕ × ℕ) : M :=
  Ψ (shearR p) + Ψ (shearL p)

/-- Three-term Kirchhoff conservation on an invariant subset `S : ℕ × ℕ → Prop`. -/
def IsKirchhoffOn {M : Type*} [AddCommMonoid M]
    (S : ℕ × ℕ → Prop) (Ψ : ℕ × ℕ → M) : Prop :=
  ∀ p, S p → Ψ p = kirchhoffOut Ψ p

/-- Three-term Kirchhoff conservation across the positive quadrant `PosPair`:
`Ψ(x, w) = Ψ(x + w, w) + Ψ(x, x + w)` for all `x, w > 0`. -/
def IsKirchhoff {M : Type*} [AddCommMonoid M] (Ψ : ℕ × ℕ → M) : Prop :=
  IsKirchhoffOn PosPair Ψ

/-- Three-term Kirchhoff conservation on the primitive cone `IsPrimitivePair`. -/
def IsPrimKirchhoff {M : Type*} [AddCommMonoid M] (Ψ : ℕ × ℕ → M) : Prop :=
  IsKirchhoffOn IsPrimitivePair Ψ

/-- Three-term Kirchhoff conservation directly on `SBWord` (`Φ w = Φ (.R :: w) + Φ (.L :: w)`). -/
def IsWordKirchhoff {M : Type*} [AddCommMonoid M] (Φ : SBWord → M) : Prop :=
  ∀ w : SBWord, Φ w = Φ (.R :: w) + Φ (.L :: w)

/-- Local Kirchhoff source defect `Ψ(x, w) - (Ψ(x + w, w) + Ψ(x, x + w))` in an `AddCommGroup`. -/
def kirchhoffDefect {G : Type*} [AddCommGroup G] (Ψ : ℕ × ℕ → G) (p : ℕ × ℕ) : G :=
  Ψ p - kirchhoffOut Ψ p

theorem IsKirchhoff.isPrimKirchhoff {M : Type*} [AddCommMonoid M] {Ψ : ℕ × ℕ → M}
    (h : IsKirchhoff Ψ) : IsPrimKirchhoff Ψ :=
  fun p hp => h p hp.posPair

theorem IsPrimKirchhoff.toWord {M : Type*} [AddCommMonoid M] {Ψ : ℕ × ℕ → M}
    (h : IsPrimKirchhoff Ψ) : IsWordKirchhoff (fun w => Ψ (SternBrocot.evalPair w)) :=
  fun w => h (SternBrocot.evalPair w) (isPrimitivePair_evalPair w)

theorem kirchhoffDefect_eq_zero_iff {G : Type*} [AddCommGroup G]
    (Ψ : ℕ × ℕ → G) (p : ℕ × ℕ) :
    kirchhoffDefect Ψ p = 0 ↔ Ψ p = kirchhoffOut Ψ p :=
  sub_eq_zero

/-- **Generic Frontier Flux Conservation Theorem**:
On any shear-closed domain `S`, a Kirchhoff flow `Ψ` over any `AddCommMonoid` has its exact
root value preserved across every finite pruning frontier `t : CutTree` (zero tail error). -/
theorem frontier_sum_eq_root_on {M : Type*} [AddCommMonoid M]
    {S : ℕ × ℕ → Prop} (hSR : ∀ p, S p → S (shearR p)) (hSL : ∀ p, S p → S (shearL p))
    {Ψ : ℕ × ℕ → M} (hK : IsKirchhoffOn S Ψ)
    (t : CutTree) {p : ℕ × ℕ} (hp : S p) :
    ((t.frontierNodes p).map Ψ).sum = Ψ p := by
  induction t generalizing p with
  | leaf =>
    simp [CutTree.frontierNodes]
  | branch tR tL ihR ihL =>
    simp only [CutTree.frontierNodes, List.map_append, List.sum_append]
    rw [ihR (hSR p hp), ihL (hSL p hp), ← kirchhoffOut, ← hK p hp]

/-- **Positive-Quadrant Frontier Conservation Theorem**:
If `IsKirchhoff Ψ` holds on `PosPair`, then `∑_{q ∈ frontierNodes t p} Ψ q = Ψ p` identically. -/
theorem frontier_sum_eq_root {M : Type*} [AddCommMonoid M]
    {Ψ : ℕ × ℕ → M} (hK : IsKirchhoff Ψ) (t : CutTree) {p : ℕ × ℕ} (hp : PosPair p) :
    ((t.frontierNodes p).map Ψ).sum = Ψ p :=
  frontier_sum_eq_root_on (fun _ h => h.shearR) (fun _ h => h.shearL) hK t hp

/-- **Primitive-Cone Frontier Conservation Theorem**:
If `IsPrimKirchhoff Ψ` holds on `IsPrimitivePair`, then `∑_{q ∈ frontierNodes t p} Ψ q = Ψ p`. -/
theorem frontier_sum_eq_root_prim {M : Type*} [AddCommMonoid M]
    {Ψ : ℕ × ℕ → M} (hK : IsPrimKirchhoff Ψ) (t : CutTree)
    {p : ℕ × ℕ} (hp : IsPrimitivePair p) :
    ((t.frontierNodes p).map Ψ).sum = Ψ p :=
  frontier_sum_eq_root_on (fun _ h => h.shearR) (fun _ h => h.shearL) hK t hp

/-- **Stern–Brocot Word Frontier Conservation Theorem**:
If `IsWordKirchhoff Φ`, then `∑_{u ∈ frontierWords t w} Φ u = Φ w` for every `t` and `w`. -/
theorem frontierWords_sum_eq_root {M : Type*} [AddCommMonoid M]
    {Φ : SBWord → M} (hK : IsWordKirchhoff Φ) (t : CutTree) (w : SBWord) :
    ((t.frontierWords w).map Φ).sum = Φ w := by
  induction t generalizing w with
  | leaf => simp [CutTree.frontierWords]
  | branch tR tL ihR ihL =>
    simp only [CutTree.frontierWords, List.map_append, List.sum_append]
    rw [ihR (.R :: w), ihL (.L :: w), ← hK w]

/-- **Discrete Gauss–Divergence Theorem on `CutTree`**:
For *any* function `Ψ : ℕ × ℕ → G` into an `AddCommGroup` (even with symmetry-breaking sources),
the root value equals the frontier flux sum plus the exact sum of internal Kirchhoff defects. -/
theorem kirchhoff_gauss_law {G : Type*} [AddCommGroup G]
    (Ψ : ℕ × ℕ → G) (t : CutTree) (p : ℕ × ℕ) :
    Ψ p = ((t.frontierNodes p).map Ψ).sum +
      ((t.internalNodes p).map (kirchhoffDefect Ψ)).sum := by
  induction t generalizing p with
  | leaf =>
    simp [CutTree.frontierNodes, CutTree.internalNodes]
  | branch tR tL ihR ihL =>
    simp only [CutTree.frontierNodes, CutTree.internalNodes,
      List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    set FR := ((tR.frontierNodes (shearR p)).map Ψ).sum
    set FL := ((tL.frontierNodes (shearL p)).map Ψ).sum
    set DR := ((tR.internalNodes (shearR p)).map (kirchhoffDefect Ψ)).sum
    set DL := ((tL.internalNodes (shearL p)).map (kirchhoffDefect Ψ)).sum
    calc
      Ψ p = kirchhoffDefect Ψ p + (Ψ (shearR p) + Ψ (shearL p)) :=
        (sub_add_cancel (Ψ p) (kirchhoffOut Ψ p)).symm
      _ = kirchhoffDefect Ψ p + ((FR + DR) + (FL + DL)) := by
        rw [ihR (shearR p), ihL (shearL p)]
      _ = kirchhoffDefect Ψ p + (FR + (DR + (FL + DL))) := by rw [add_assoc]
      _ = kirchhoffDefect Ψ p + (FR + (FL + (DR + DL))) := by rw [add_left_comm DR FL]
      _ = kirchhoffDefect Ψ p + ((FR + FL) + (DR + DL)) := by rw [← add_assoc FR FL]
      _ = (FR + FL) + (kirchhoffDefect Ψ p + (DR + DL)) := add_left_comm _ _ _

theorem kirchhoff_gauss_sub {G : Type*} [AddCommGroup G]
    (Ψ : ℕ × ℕ → G) (t : CutTree) (p : ℕ × ℕ) :
    Ψ p - ((t.frontierNodes p).map Ψ).sum =
      ((t.internalNodes p).map (kirchhoffDefect Ψ)).sum := by
  rw [kirchhoff_gauss_law Ψ t p, add_sub_cancel_left]

/-! ### 3. Even Symmetric / Odd Antisymmetric Channel Decomposition -/

/-- Even (swap-symmetric) channel predicate `Ψ(w, x) = Ψ(x, w)`. -/
def IsEvenPairFn (Ψ : ℕ × ℕ → ℚ) : Prop :=
  ∀ p : ℕ × ℕ, Ψ (swapPair p) = Ψ p

/-- Odd (swap-antisymmetric) channel predicate `Ψ(w, x) = -Ψ(x, w)`. -/
def IsOddPairFn (Ψ : ℕ × ℕ → ℚ) : Prop :=
  ∀ p : ℕ × ℕ, Ψ (swapPair p) = -Ψ p

/-- Even symmetric channel projection `(Ψ(x, w) + Ψ(w, x)) / 2`. -/
def evenPart (Ψ : ℕ × ℕ → ℚ) (p : ℕ × ℕ) : ℚ :=
  (Ψ p + Ψ (swapPair p)) / 2

/-- Odd antisymmetric channel projection `(Ψ(x, w) - Ψ(w, x)) / 2`. -/
def oddPart (Ψ : ℕ × ℕ → ℚ) (p : ℕ × ℕ) : ℚ :=
  (Ψ p - Ψ (swapPair p)) / 2

@[simp]
theorem evenPart_add_oddPart (Ψ : ℕ × ℕ → ℚ) (p : ℕ × ℕ) :
    evenPart Ψ p + oddPart Ψ p = Ψ p := by
  unfold evenPart oddPart
  ring

theorem isEven_evenPart (Ψ : ℕ × ℕ → ℚ) : IsEvenPairFn (evenPart Ψ) := fun p => by
  unfold evenPart swapPair
  ring

theorem isOdd_oddPart (Ψ : ℕ × ℕ → ℚ) : IsOddPairFn (oddPart Ψ) := fun p => by
  unfold oddPart swapPair
  ring

theorem IsOddPairFn.diag_eq_zero {Ψ : ℕ × ℕ → ℚ} (hodd : IsOddPairFn Ψ) (x : ℕ) :
    Ψ (x, x) = 0 := by
  have h := hodd (x, x)
  change Ψ (x, x) = -Ψ (x, x) at h
  linarith

@[simp]
theorem oddPart_diag (Ψ : ℕ × ℕ → ℚ) (x : ℕ) : oddPart Ψ (x, x) = 0 :=
  (isOdd_oddPart Ψ).diag_eq_zero x

@[simp]
theorem evenPart_diag (Ψ : ℕ × ℕ → ℚ) (x : ℕ) : evenPart Ψ (x, x) = Ψ (x, x) := by
  unfold evenPart swapPair
  ring

/-- `kirchhoffOut` is equivariant under branch swap `swapPair`. -/
theorem kirchhoffOut_swapPair (Ψ : ℕ × ℕ → ℚ) (p : ℕ × ℕ) :
    kirchhoffOut Ψ (swapPair p) = kirchhoffOut (fun q => Ψ (swapPair q)) p := by
  unfold kirchhoffOut
  rw [← swapPair_shearL, ← swapPair_shearR, add_comm]

theorem kirchhoffDefect_swapPair (Ψ : ℕ × ℕ → ℚ) (p : ℕ × ℕ) :
    kirchhoffDefect Ψ (swapPair p) = kirchhoffDefect (fun q => Ψ (swapPair q)) p := by
  unfold kirchhoffDefect
  rw [kirchhoffOut_swapPair]

/-- `kirchhoffOut` commutes with `evenPart`. -/
theorem kirchhoffOut_evenPart (Ψ : ℕ × ℕ → ℚ) (p : ℕ × ℕ) :
    kirchhoffOut (evenPart Ψ) p = evenPart (kirchhoffOut Ψ) p := by
  unfold kirchhoffOut evenPart
  rw [swapPair_shearR, swapPair_shearL]
  ring

/-- `kirchhoffOut` commutes with `oddPart`. -/
theorem kirchhoffOut_oddPart (Ψ : ℕ × ℕ → ℚ) (p : ℕ × ℕ) :
    kirchhoffOut (oddPart Ψ) p = oddPart (kirchhoffOut Ψ) p := by
  unfold kirchhoffOut oddPart
  rw [swapPair_shearR, swapPair_shearL]
  ring

theorem kirchhoffDefect_evenPart (Ψ : ℕ × ℕ → ℚ) (p : ℕ × ℕ) :
    kirchhoffDefect (evenPart Ψ) p = evenPart (kirchhoffDefect Ψ) p := by
  unfold kirchhoffDefect
  rw [kirchhoffOut_evenPart]
  unfold evenPart
  ring

theorem kirchhoffDefect_oddPart (Ψ : ℕ × ℕ → ℚ) (p : ℕ × ℕ) :
    kirchhoffDefect (oddPart Ψ) p = oddPart (kirchhoffDefect Ψ) p := by
  unfold kirchhoffDefect
  rw [kirchhoffOut_oddPart]
  unfold oddPart
  ring

/-- **Even / Odd Channel Decoupling Theorem**:
A flow `Ψ : ℕ × ℕ → ℚ` satisfies `IsKirchhoff` on `PosPair` if and only if its `evenPart`
and `oddPart` each satisfy `IsKirchhoff` independently. -/
theorem isKirchhoff_iff_even_and_odd (Ψ : ℕ × ℕ → ℚ) :
    IsKirchhoff Ψ ↔ IsKirchhoff (evenPart Ψ) ∧ IsKirchhoff (oddPart Ψ) := by
  constructor
  · intro hK
    constructor
    · intro p hp
      rw [← kirchhoffDefect_eq_zero_iff, kirchhoffDefect_evenPart]
      unfold evenPart
      rw [(kirchhoffDefect_eq_zero_iff Ψ p).mpr (hK p hp),
          (kirchhoffDefect_eq_zero_iff Ψ (swapPair p)).mpr (hK (swapPair p) hp.swap)]
      ring
    · intro p hp
      rw [← kirchhoffDefect_eq_zero_iff, kirchhoffDefect_oddPart]
      unfold oddPart
      rw [(kirchhoffDefect_eq_zero_iff Ψ p).mpr (hK p hp),
          (kirchhoffDefect_eq_zero_iff Ψ (swapPair p)).mpr (hK (swapPair p) hp.swap)]
      ring
  · rintro ⟨hEven, hOdd⟩ p hp
    calc
      Ψ p = evenPart Ψ p + oddPart Ψ p := (evenPart_add_oddPart Ψ p).symm
      _ = kirchhoffOut (evenPart Ψ) p + kirchhoffOut (oddPart Ψ) p := by
            rw [hEven p hp, hOdd p hp]
      _ = evenPart (kirchhoffOut Ψ) p + oddPart (kirchhoffOut Ψ) p := by
            rw [kirchhoffOut_evenPart, kirchhoffOut_oddPart]
      _ = kirchhoffOut Ψ p := evenPart_add_oddPart (kirchhoffOut Ψ) p

/-- Primitive-cone analogue of Even / Odd Channel Decoupling. -/
theorem isPrimKirchhoff_iff_even_and_odd (Ψ : ℕ × ℕ → ℚ) :
    IsPrimKirchhoff Ψ ↔ IsPrimKirchhoff (evenPart Ψ) ∧ IsPrimKirchhoff (oddPart Ψ) := by
  constructor
  · intro hK
    constructor
    · intro p hp
      rw [← kirchhoffDefect_eq_zero_iff, kirchhoffDefect_evenPart]
      unfold evenPart
      rw [(kirchhoffDefect_eq_zero_iff Ψ p).mpr (hK p hp),
          (kirchhoffDefect_eq_zero_iff Ψ (swapPair p)).mpr (hK (swapPair p) hp.swap)]
      ring
    · intro p hp
      rw [← kirchhoffDefect_eq_zero_iff, kirchhoffDefect_oddPart]
      unfold oddPart
      rw [(kirchhoffDefect_eq_zero_iff Ψ p).mpr (hK p hp),
          (kirchhoffDefect_eq_zero_iff Ψ (swapPair p)).mpr (hK (swapPair p) hp.swap)]
      ring
  · rintro ⟨hEven, hOdd⟩ p hp
    calc
      Ψ p = evenPart Ψ p + oddPart Ψ p := (evenPart_add_oddPart Ψ p).symm
      _ = kirchhoffOut (evenPart Ψ) p + kirchhoffOut (oddPart Ψ) p := by
            rw [hEven p hp, hOdd p hp]
      _ = evenPart (kirchhoffOut Ψ) p + oddPart (kirchhoffOut Ψ) p := by
            rw [kirchhoffOut_evenPart, kirchhoffOut_oddPart]
      _ = kirchhoffOut Ψ p := evenPart_add_oddPart (kirchhoffOut Ψ) p

/-- **Diagonal Automatic Balance of Odd Functions (`σ = 1/2`)**:
Every odd function `Ψ(w, x) = -Ψ(x, w)` has zero Kirchhoff defect along the diagonal `(x, x)`. -/
theorem IsOddPairFn.kirchhoffDefect_diag_eq_zero {Ψ : ℕ × ℕ → ℚ}
    (hodd : IsOddPairFn Ψ) (x : ℕ) :
    kirchhoffDefect Ψ (x, x) = 0 := by
  unfold kirchhoffDefect kirchhoffOut shearR shearL
  have h0 : Ψ (x, x) = 0 := hodd.diag_eq_zero x
  have hswap : Ψ (x, x + x) = -Ψ (x + x, x) := hodd (x + x, x)
  linarith

/-- For an even Kirchhoff function, root value at `(x, x)` halves into `Ψ(2x, x) = Ψ(x, x) / 2`. -/
theorem IsEvenPairFn.kirchhoff_diag_halving {Ψ : ℕ × ℕ → ℚ}
    (heven : IsEvenPairFn Ψ) (hK : Ψ (x, x) = kirchhoffOut Ψ (x, x)) :
    Ψ (x + x, x) = Ψ (x, x) / 2 := by
  unfold kirchhoffOut shearR shearL at hK
  have hsym : Ψ (x, x + x) = Ψ (x + x, x) := heven (x + x, x)
  linarith

/-- Mirror-duality of frontier sums over any `AddCommMonoid`. -/
theorem frontier_sum_mirror_swap {M : Type*} [AddCommMonoid M]
    (Ψ : ℕ × ℕ → M) (t : CutTree) (p : ℕ × ℕ) :
    ((t.mirror.frontierNodes (swapPair p)).map Ψ).sum =
      ((t.frontierNodes p).map (fun q => Ψ (swapPair q))).sum := by
  induction t generalizing p with
  | leaf => rfl
  | branch tR tL ihR ihL =>
    simp only [CutTree.mirror, CutTree.frontierNodes, List.map_append, List.sum_append,
      ← swapPair_shearL, ← swapPair_shearR, ihL, ihR]
    exact add_comm _ _

private theorem list_sum_map_neg {α : Type*} (f : α → ℚ) (l : List α) :
    (l.map (fun x => -f x)).sum = -(l.map f).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private theorem list_sum_map_add {α : Type*} (f g : α → ℚ) (l : List α) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-- **Symmetric Frontier Annihilation of the Odd Channel**:
On any mirror-symmetric pruning plan `t.mirror = t` rooted at `(x, x)`, every odd function
sums to `0` across the frontier (even without assuming `IsKirchhoff`!). -/
theorem frontier_sum_eq_zero_of_odd_of_mirror {Ψ : ℕ × ℕ → ℚ} (hodd : IsOddPairFn Ψ)
    {t : CutTree} (ht : t.mirror = t) (x : ℕ) :
    ((t.frontierNodes (x, x)).map Ψ).sum = 0 := by
  have hmir := frontier_sum_mirror_swap Ψ t (x, x)
  change ((t.mirror.frontierNodes (x, x)).map Ψ).sum =
    ((t.frontierNodes (x, x)).map (fun q => Ψ (swapPair q))).sum at hmir
  have hneg : (t.frontierNodes (x, x)).map (fun q => Ψ (swapPair q)) =
      (t.frontierNodes (x, x)).map (fun q => -Ψ q) := by
    apply List.map_congr_left
    intro q _
    exact hodd q
  rw [ht, hneg, list_sum_map_neg] at hmir
  linarith

/-- On any mirror-symmetric cut rooted at `(x, x)`, total frontier flux equals the even-channel
frontier flux identically. -/
theorem frontier_sum_eq_evenPart_of_mirror (Ψ : ℕ × ℕ → ℚ)
    {t : CutTree} (ht : t.mirror = t) (x : ℕ) :
    ((t.frontierNodes (x, x)).map Ψ).sum =
      ((t.frontierNodes (x, x)).map (evenPart Ψ)).sum := by
  have hdecomp : (t.frontierNodes (x, x)).map Ψ =
      (t.frontierNodes (x, x)).map (fun q => evenPart Ψ q + oddPart Ψ q) := by
    apply List.map_congr_left
    intro q _
    exact (evenPart_add_oddPart Ψ q).symm
  rw [hdecomp, list_sum_map_add,
      frontier_sum_eq_zero_of_odd_of_mirror (isOdd_oddPart Ψ) ht x, add_zero]

/-! ### 4. Canonical Closed-Form Rational Witnesses (`hypDensity` & `chiralKirchhoff`) -/

/-- **Canonical Even Kirchhoff Witness**: Homogeneous hyperbolic density `1 / (x * w) ∈ ℚ`
(corresponding to the weight-`2` invariant measure `s = 1` without series truncation). -/
def hypDensity (p : ℕ × ℕ) : ℚ :=
  1 / ((p.1 : ℚ) * (p.2 : ℚ))

@[simp]
theorem hypDensity_one : hypDensity (1, 1) = 1 := by
  norm_num [hypDensity]

theorem isEven_hypDensity : IsEvenPairFn hypDensity := fun p => by
  unfold hypDensity swapPair
  dsimp only
  rw [mul_comm]

theorem hypDensity_pos {p : ℕ × ℕ} (hp : PosPair p) : 0 < hypDensity p := by
  have hx : (0 : ℚ) < (p.1 : ℚ) := Nat.cast_pos.mpr hp.1
  have hw : (0 : ℚ) < (p.2 : ℚ) := Nat.cast_pos.mpr hp.2
  unfold hypDensity
  positivity

/-- Exact three-term Kirchhoff identity `1/(xw) = 1/((x+w)w) + 1/(x(x+w))` on `PosPair`. -/
theorem isKirchhoff_hypDensity : IsKirchhoff hypDensity := by
  intro p hp
  unfold kirchhoffOut hypDensity shearR shearL
  dsimp only
  push_cast
  set xq : ℚ := (p.1 : ℚ)
  set wq : ℚ := (p.2 : ℚ)
  have hx : 0 < xq := Nat.cast_pos.mpr hp.1
  have hw : 0 < wq := Nat.cast_pos.mpr hp.2
  have hx0 : xq ≠ 0 := ne_of_gt hx
  have hw0 : wq ≠ 0 := ne_of_gt hw
  have hxw0 : xq + wq ≠ 0 := ne_of_gt (add_pos hx hw)
  have hd : xq * wq * (xq + wq) ≠ 0 := mul_ne_zero (mul_ne_zero hx0 hw0) hxw0
  apply mul_right_cancel₀ hd
  have hL : 1 / (xq * wq) * (xq * wq * (xq + wq)) = xq + wq := by
    calc
      1 / (xq * wq) * (xq * wq * (xq + wq))
        = (1 / (xq * wq) * (xq * wq)) * (xq + wq) := by ring
      _ = 1 * (xq + wq) := by rw [one_div_mul_cancel (mul_ne_zero hx0 hw0)]
      _ = xq + wq := one_mul _
  have hR1 : 1 / ((xq + wq) * wq) * (xq * wq * (xq + wq)) = xq := by
    calc
      1 / ((xq + wq) * wq) * (xq * wq * (xq + wq))
        = (1 / ((xq + wq) * wq) * ((xq + wq) * wq)) * xq := by ring
      _ = 1 * xq := by rw [one_div_mul_cancel (mul_ne_zero hxw0 hw0)]
      _ = xq := one_mul _
  have hR2 : 1 / (xq * (xq + wq)) * (xq * wq * (xq + wq)) = wq := by
    calc
      1 / (xq * (xq + wq)) * (xq * wq * (xq + wq))
        = (1 / (xq * (xq + wq)) * (xq * (xq + wq))) * wq := by ring
      _ = 1 * wq := by rw [one_div_mul_cancel (mul_ne_zero hx0 hxw0)]
      _ = wq := one_mul _
  rw [add_mul, hL, hR1, hR2]

/-- On *any* finite pruning frontier `t : CutTree` rooted at `(1, 1)`, the exact finite sum
`∑_{(a,b) ∈ frontierNodes t (1,1)} 1 / (a * b)` equals `1`. -/
theorem frontier_sum_hypDensity_one (t : CutTree) :
    ((t.frontierNodes (1, 1)).map hypDensity).sum = 1 := by
  rw [frontier_sum_eq_root isKirchhoff_hypDensity t posPair_one, hypDensity_one]

/-- Chiral subtree sign (`0` at root `[]`, `+2` on `.R`-descendants, `-2` on `.L`-descendants). -/
def signLast : SBWord → ℚ
  | [] => 0
  | [.R] => 2
  | [.L] => -2
  | _ :: ws => signLast ws

theorem signLast_cons_of_ne_nil (s : SBStep) {ws : SBWord} (hws : ws ≠ []) :
    signLast (s :: ws) = signLast ws := by
  cases ws with
  | nil => exact absurd rfl hws
  | cons _ _ => cases s <;> rfl

theorem signLast_flipWord (w : SBWord) :
    signLast (SternBrocot.flipWord w) = -signLast w := by
  induction w with
  | nil => simp [signLast]
  | cons s ws ih =>
    cases ws with
    | nil =>
      cases s <;> simp [SternBrocot.flipWord, SternBrocot.flipStep, signLast]
    | cons s₂ ws₂ =>
      rw [SternBrocot.flipWord_cons,
          signLast_cons_of_ne_nil (SternBrocot.flipStep s) (by simp [SternBrocot.flipWord]),
          signLast_cons_of_ne_nil s (by simp), ih]

private theorem pairToWord_ne_nil_of_ne {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    SternBrocot.pairToWord a b ≠ [] := by
  by_cases hlt : a < b
  · rw [SternBrocot.pairToWord_lt ha hlt]
    simp
  · have hgt : b < a := by omega
    rw [SternBrocot.pairToWord_gt hb hgt]
    simp

/-- **Canonical Odd Kirchhoff Witness**: Chiral antisymmetric flow `signLast(w_SB) / (x * w)`,
carrying unit positive charge `+1` on `(2, 1)`-descendants and `-1` on `(1, 2)`-descendants. -/
def chiralKirchhoff (p : ℕ × ℕ) : ℚ :=
  signLast (SternBrocot.pairToWord p.1 p.2) * hypDensity p

@[simp]
theorem chiralKirchhoff_two_one : chiralKirchhoff (2, 1) = 1 := by
  have hw : SternBrocot.pairToWord 2 1 = [.R] := SternBrocot.pairToWord_evalPair [.R]
  unfold chiralKirchhoff hypDensity
  rw [hw]
  norm_num [signLast]

@[simp]
theorem chiralKirchhoff_one_two : chiralKirchhoff (1, 2) = -1 := by
  have hw : SternBrocot.pairToWord 1 2 = [.L] := SternBrocot.pairToWord_evalPair [.L]
  unfold chiralKirchhoff hypDensity
  rw [hw]
  norm_num [signLast]

theorem isOdd_chiralKirchhoff : IsOddPairFn chiralKirchhoff := by
  intro p
  by_cases h0 : p.1 = 0 ∨ p.2 = 0
  · rcases h0 with hx0 | hw0
    · unfold chiralKirchhoff hypDensity swapPair
      dsimp only
      rw [hx0]
      ring
    · unfold chiralKirchhoff hypDensity swapPair
      dsimp only
      rw [hw0]
      ring
  · have hx : 0 < p.1 := by omega
    have hw : 0 < p.2 := by omega
    unfold chiralKirchhoff
    rw [isEven_hypDensity p]
    dsimp only [swapPair]
    rw [SternBrocot.pairToWord_swap hx hw, signLast_flipWord]
    ring

/-- **Exact Kirchhoff Conservation of `chiralKirchhoff`** across the entire positive quadrant. -/
theorem isKirchhoff_chiralKirchhoff : IsKirchhoff chiralKirchhoff := by
  intro p hp
  by_cases heq : p.1 = p.2
  · rcases p with ⟨x, w⟩
    dsimp only at heq
    subst heq
    have hself := isOdd_chiralKirchhoff.kirchhoffDefect_diag_eq_zero x
    exact (kirchhoffDefect_eq_zero_iff chiralKirchhoff (x, x)).mp hself
  · have hx : 0 < p.1 := hp.1
    have hw : 0 < p.2 := hp.2
    have hne_nil := pairToWord_ne_nil_of_ne hx hw heq
    have hwR : SternBrocot.pairToWord (p.1 + p.2) p.2 =
        .R :: SternBrocot.pairToWord p.1 p.2 := by
      rw [SternBrocot.pairToWord_gt hw (by omega)]
      have hsub : p.1 + p.2 - p.2 = p.1 := by omega
      rw [hsub]
    have hwL : SternBrocot.pairToWord p.1 (p.1 + p.2) =
        .L :: SternBrocot.pairToWord p.1 p.2 := by
      rw [SternBrocot.pairToWord_lt hx (by omega)]
      have hsub : p.1 + p.2 - p.1 = p.2 := by omega
      rw [hsub]
    unfold kirchhoffOut chiralKirchhoff shearR shearL
    dsimp only
    rw [hwR, hwL, signLast_cons_of_ne_nil .R hne_nil, signLast_cons_of_ne_nil .L hne_nil,
        ← mul_add]
    congr 1
    exact isKirchhoff_hypDensity p hp

/-- On *any* pruning plan `t : CutTree`, the right-branch frontier rooted at `(2, 1)` carries
exact unit chiral charge `+1`, while `(1, 2)` carries `-1`. -/
theorem frontier_sum_chiralKirchhoff_subtrees (t : CutTree) :
    ((t.frontierNodes (2, 1)).map chiralKirchhoff).sum = 1 ∧
      ((t.frontierNodes (1, 2)).map chiralKirchhoff).sum = -1 := by
  constructor
  · rw [frontier_sum_eq_root isKirchhoff_chiralKirchhoff t ⟨by omega, by omega⟩,
        chiralKirchhoff_two_one]
  · rw [frontier_sum_eq_root isKirchhoff_chiralKirchhoff t ⟨by omega, by omega⟩,
        chiralKirchhoff_one_two]

/-! ### 5. Compile-Time Kernel Sanity Witnesses (`rfl` / `decide`) -/

-- 1. Uniform depth-3 frontier (`8` leaves): exact rational conservation `= 1` & chiral cancellation
example : (((CutTree.uniform 3).frontierNodes (1, 1)).map hypDensity).sum = 1 :=
  frontier_sum_hypDensity_one (CutTree.uniform 3)

example : (((CutTree.uniform 3).frontierNodes (1, 1)).map chiralKirchhoff).sum = 0 :=
  frontier_sum_eq_zero_of_odd_of_mirror isOdd_chiralKirchhoff (CutTree.mirror_uniform 3) 1

-- 2. Adaptive shared-budget cut (`B = 2, fuel = 6`): `(12, 5)` halted on frontier, exact sum `= 1`
private theorem wordLen_ofPosNat_prime_hk {p : ℕ} (hp : Nat.Prime p) :
    (PrimeVec.ofPosNat p).wordLen = 1 := by
  rw [PrimeVec.ofPosNat_prime ⟨p, hp⟩, PrimeVec.wordLen_single]; rfl

example : (12, 5) ∈ (CutTree.bySharedBudget 6 2 (1, 1)).frontierNodes (1, 1) := by
  have h2 : (PrimeVec.ofPosNat 2).wordLen = 1 := wordLen_ofPosNat_prime_hk (by decide)
  have h3 : (PrimeVec.ofPosNat 3).wordLen = 1 := wordLen_ofPosNat_prime_hk (by decide)
  have h5 : (PrimeVec.ofPosNat 5).wordLen = 1 := wordLen_ofPosNat_prime_hk (by decide)
  have h7 : (PrimeVec.ofPosNat 7).wordLen = 1 := wordLen_ofPosNat_prime_hk (by decide)
  have h12 : (PrimeVec.ofPosNat 12).wordLen = 3 := by
    have heq : (12 : ℕ) = 2 * 2 * 3 := rfl
    rw [heq, PrimeVec.ofPosNat_mul (by omega) (by omega),
        PrimeVec.ofPosNat_mul (by omega) (by omega),
        PrimeVec.wordLen_add_of_nonneg
          (fun q => by rw [PrimeVec.add_apply]; have := PrimeVec.ofPosNat_nonneg 2 q; omega)
          (PrimeVec.ofPosNat_nonneg 3),
        PrimeVec.wordLen_add_of_nonneg
          (PrimeVec.ofPosNat_nonneg 2) (PrimeVec.ofPosNat_nonneg 2),
        h2, h3]
  have hb11 : SternBrocot.natPairBudget 1 1 ≤ 2 := by simp [SternBrocot.natPairBudget]
  have hb21 : SternBrocot.natPairBudget 2 1 ≤ 2 := by simp [SternBrocot.natPairBudget, h2]
  have hb23 : SternBrocot.natPairBudget 2 3 ≤ 2 := by simp [SternBrocot.natPairBudget, h2, h3]
  have hb25 : SternBrocot.natPairBudget 2 5 ≤ 2 := by simp [SternBrocot.natPairBudget, h2, h5]
  have hb75 : SternBrocot.natPairBudget 7 5 ≤ 2 := by simp [SternBrocot.natPairBudget, h7, h5]
  have hb125 : ¬ SternBrocot.natPairBudget 12 5 ≤ 2 := by simp [SternBrocot.natPairBudget, h12, h5]
  unfold CutTree.bySharedBudget
  -- R: (1,1) -> (2,1)
  rw [CutTree.byPred, ite_eq_left (decide_eq_true hb11), CutTree.frontierNodes]
  apply List.mem_append_left
  rw [show shearR (1, 1) = (2, 1) from rfl]
  -- L: (2,1) -> (2,3)
  rw [CutTree.byPred, ite_eq_left (decide_eq_true hb21), CutTree.frontierNodes]
  apply List.mem_append_right
  rw [show shearL (2, 1) = (2, 3) from rfl]
  -- L: (2,3) -> (2,5)
  rw [CutTree.byPred, ite_eq_left (decide_eq_true hb23), CutTree.frontierNodes]
  apply List.mem_append_right
  rw [show shearL (2, 3) = (2, 5) from rfl]
  -- R: (2,5) -> (7,5)
  rw [CutTree.byPred, ite_eq_left (decide_eq_true hb25), CutTree.frontierNodes]
  apply List.mem_append_left
  rw [show shearR (2, 5) = (7, 5) from rfl]
  -- R: (7,5) -> (12,5) (halted)
  rw [CutTree.byPred, ite_eq_left (decide_eq_true hb75), CutTree.frontierNodes]
  apply List.mem_append_left
  rw [show shearR (7, 5) = (12, 5) from rfl]
  rw [CutTree.byPred, ite_eq_right (by simp [hb125]), CutTree.frontierNodes]
  exact List.mem_singleton_self _

example : (((CutTree.bySharedBudget 6 2 (1, 1)).frontierNodes (1, 1)).map hypDensity).sum = 1 :=
  frontier_sum_hypDensity_one (CutTree.bySharedBudget 6 2 (1, 1))

example :
    (((CutTree.bySharedBudget 6 2 (1, 1)).frontierNodes (1, 1)).map chiralKirchhoff).sum = 0 :=
  frontier_sum_eq_zero_of_odd_of_mirror isOdd_chiralKirchhoff
    (CutTree.mirror_bySharedBudget_diag 6 2 1) 1

example :
    (((CutTree.bySharedBudget 5 2 (2, 1)).frontierNodes (2, 1)).map chiralKirchhoff).sum = 1 :=
  (frontier_sum_chiralKirchhoff_subtrees (CutTree.bySharedBudget 5 2 (2, 1))).1

end HomogeneousKirchhoff

end ConstructiveContinuum
