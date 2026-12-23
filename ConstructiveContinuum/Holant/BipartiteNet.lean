/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Core.CubicalBochner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Purely Rational 2D Bipartite Holant Networks & `K_{2,2}` Ring Distributivity (`BipartiteNet`)

File path: `ConstructiveContinuum/Holant/BipartiteNet.lean`

This file constructs Layer-6 (`Holant/`) bipartite contraction networks strictly over `ℕ` and `ℚ`,
replacing exponential `N^d` dense tensor arrays with vertex degrees on 2D bipartite graphs:

1. **Structural Product & Multi-Radix Contraction (`prodRange`, `sumConfigs`)**: Fuel-free
   evaluation and the master Cartesian ring-distributivity identity (`∏ ∑ = ∑ ∏`).
2. **Strict Bipartite Network (`BipartiteNet`) & Holographic Open Ports (`OpenBipartiteNet`)**:
   Left bank of `𝔾_m` synchronizing `COPY` gates paired with right bank of `𝔾_a` `ADD` gates,
   preserving open boundary ports prior to screen readout (`Iron Law 2`).
3. **Levi Incidence Star Equivalence & `GL_r(ℚ)` Holographic Gauge Invariance**: Absorbing
   arbitrary tensor order `d` into bipartite degree with bond dimension `r`, invariant under
   exact rational basis changes `G · G_inv = I_r` (`zero √-1`).
4. **`K_{2,2}` Bialgebra Cross-Rewiring & Punctured Wedge Obstruction**: Graph-theoretic avatar
   of ring distributivity (`K22_bialgebra_rewiring`), plus determinant (`det2x2 ≠ 0`) and mixed
   second-difference obstructions against waist factorization `f(a)·g(b)` and additive splitting
   `Φ_A(a) + Φ_B(b)`.
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Holant

/-! ### 1. Structural Products, Multi-Radix Configurations & Master `∏∑ = ∑∏` Identity -/

/-- Structural finite product `∏_{i = 0}^{n - 1} f i` in `ℚ` (`rfl`-reducible, zero `Finset`). -/
def prodRange : ℕ → (ℕ → ℚ) → ℚ
  | 0, _ => 1
  | n + 1, f => prodRange n f * f n

@[simp]
theorem prodRange_zero (f : ℕ → ℚ) : prodRange 0 f = 1 := rfl

@[simp]
theorem prodRange_succ (n : ℕ) (f : ℕ → ℚ) :
    prodRange (n + 1) f = prodRange n f * f n := rfl

theorem prodRange_succ_left (n : ℕ) (f : ℕ → ℚ) :
    prodRange (n + 1) f = f 0 * prodRange n (fun i => f (i + 1)) := by
  induction n with
  | zero =>
    simp only [prodRange]
    ring
  | succ m ih =>
    rw [prodRange_succ (m + 1) f, ih, prodRange_succ m]
    ring

theorem prodRange_congr {n : ℕ} {f g : ℕ → ℚ} (h : ∀ i < n, f i = g i) :
    prodRange n f = prodRange n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [prodRange_succ]
    rw [ih (fun i hi => h i (by omega)), h m (by omega)]

theorem prodRange_eq_one {n : ℕ} {f : ℕ → ℚ} (h : ∀ i < n, f i = 1) :
    prodRange n f = 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [prodRange_succ, ih (fun i hi => h i (by omega)), h m (by omega), mul_one]

/-- Domain-validity predicate `∀ u, cfg[u] < doms[u]` for multi-radix state lists. -/
def ValidConfig : List ℕ → List ℕ → Prop
  | [], [] => True
  | d :: ds, s :: ss => s < d ∧ ValidConfig ds ss
  | _, _ => False

/-- Structural nested sum `∑_{s₀ < d₀} ⋯ ∑_{s_{k-1} < d_{k-1}} F [s₀, ..., s_{k-1}]` in `ℚ`. -/
def sumConfigs : List ℕ → (List ℕ → ℚ) → ℚ
  | [], F => F []
  | d :: ds, F =>
    CubicalPrim.sumRange d (fun s => sumConfigs ds (fun rest => F (s :: rest)))

@[simp]
theorem sumConfigs_nil (F : List ℕ → ℚ) : sumConfigs [] F = F [] := rfl

@[simp]
theorem sumConfigs_cons (d : ℕ) (ds : List ℕ) (F : List ℕ → ℚ) :
    sumConfigs (d :: ds) F =
      CubicalPrim.sumRange d (fun s => sumConfigs ds (fun rest => F (s :: rest))) := rfl

theorem sumConfigs_congr {doms : List ℕ} {F G : List ℕ → ℚ}
    (h : ∀ cfg, ValidConfig doms cfg → F cfg = G cfg) :
    sumConfigs doms F = sumConfigs doms G := by
  induction doms generalizing F G with
  | nil => exact h [] trivial
  | cons d ds ih =>
    dsimp only [sumConfigs]
    apply CubicalPrim.sumRange_congr
    intro s hs
    exact ih (fun rest hrest => h (s :: rest) ⟨hs, hrest⟩)

theorem sumConfigs_mul_left (doms : List ℕ) (c : ℚ) (F : List ℕ → ℚ) :
    sumConfigs doms (fun cfg => c * F cfg) = c * sumConfigs doms F := by
  induction doms generalizing F with
  | nil => rfl
  | cons d ds ih =>
    dsimp only [sumConfigs]
    rw [← CubicalPrim.sumRange_mul_left]
    apply CubicalPrim.sumRange_congr
    intro s _
    exact ih (fun rest => F (s :: rest))

theorem sumConfigs_append (doms₁ doms₂ : List ℕ) (F : List ℕ → ℚ) :
    sumConfigs (doms₁ ++ doms₂) F =
      sumConfigs doms₁ (fun cfg₁ => sumConfigs doms₂ (fun cfg₂ => F (cfg₁ ++ cfg₂))) := by
  induction doms₁ generalizing F with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.cons_append, sumConfigs_cons]
    apply CubicalPrim.sumRange_congr
    intro s _
    exact ih (fun rest => F (s :: rest))

/-- **Master Cartesian Ring-Distributivity Identity (`∏ ∑ = ∑ ∏`)**:
Multiplying finite sums across `doms.length` branches equals summing branchwise products over
all joint configurations `cfg` in `doms`. -/
theorem prodRange_sumRange_eq_sumConfigs_prodRange
    (doms : List ℕ) (term : ℕ → ℕ → ℚ) :
    prodRange doms.length
      (fun u => CubicalPrim.sumRange (CubicalPrim.getAt 0 doms u) (fun s => term u s)) =
    sumConfigs doms
      (fun cfg => prodRange doms.length (fun u => term u (CubicalPrim.getAt 0 cfg u))) := by
  induction doms generalizing term with
  | nil => rfl
  | cons d ds ih =>
    dsimp only [List.length_cons, sumConfigs]
    rw [prodRange_succ_left]
    dsimp only [CubicalPrim.getAt]
    rw [ih (fun u s => term (u + 1) s), ← CubicalPrim.sumRange_mul_right]
    apply CubicalPrim.sumRange_congr
    intro s _
    rw [← sumConfigs_mul_left]
    apply sumConfigs_congr
    intro rest _
    rw [prodRange_succ_left]
    rfl

/-! ### 2. Strict Bipartite Network (`BipartiteNet`) & Open-Port Holographic Evaluation -/

/-- Strict 2D bipartite contraction network `G = (U_copy ⊔ V_add, E)` over `ℚ`:
- Left bank (`U_copy`): `copyDoms.length` multiplicative `COPY` (`𝔾_m`) gates synchronizing
  state `s_u ∈ {0, ..., copyDoms[u] - 1}` with node weight `copyWeight u s_u`;
- Right bank (`V_add`): `numAdd` additive `ADD` (`𝔾_a`) gates summing incoming signals
  `edgeWeight u v s_u` plus `addBias v`. -/
structure BipartiteNet where
  /-- Domain radices `[d₀, ..., d_{n_L - 1}]` of left `COPY` (`𝔾_m`) gates. -/
  copyDoms : List ℕ
  /-- Number `n_R` of right `ADD` (`𝔾_a`) summation gates. -/
  numAdd     : ℕ
  /-- Multiplicative node weight `λ_u(s)` at left `COPY` gate `u` in state `s`. -/
  copyWeight : ℕ → ℕ → ℚ
  /-- Constant additive bias `c_v` at right `ADD` gate `v`. -/
  addBias    : ℕ → ℚ
  /-- Bipartite wire signal sent from `COPY` gate `u` (in state `s`) into `ADD` gate `v`. -/
  edgeWeight : ℕ → ℕ → ℕ → ℚ

/-- Output of right `ADD` gate `v` under left `COPY` configuration `cfg`. -/
def addGateEval (N : BipartiteNet) (cfg : List ℕ) (v : ℕ) : ℚ :=
  N.addBias v +
    CubicalPrim.sumRange N.copyDoms.length
      (fun u => N.edgeWeight u v (CubicalPrim.getAt 0 cfg u))

/-- Multiplicative `𝔾_m` weight of a single `COPY` configuration `cfg`. -/
def configWeight (N : BipartiteNet) (cfg : List ℕ) : ℚ :=
  prodRange N.copyDoms.length (fun u => N.copyWeight u (CubicalPrim.getAt 0 cfg u)) *
    prodRange N.numAdd (fun v => addGateEval N cfg v)

/-- Exact `∑ ∏` contraction evaluator of a closed `BipartiteNet`. -/
def holantEval (N : BipartiteNet) : ℚ :=
  sumConfigs N.copyDoms (configWeight N)

/-- **Holographic Open-Port Bipartite Network (`OpenBipartiteNet`)**:
Splits `COPY` variables into uncontracted external boundary ports (`openDoms`) and internal
contracted `COPY` variables (`internalDoms`),
preventing premature scalar collapse (`Iron Law 2`). -/
structure OpenBipartiteNet where
  /-- Domain radices of open boundary ports `∂` (kept uncontracted in intermediate layers). -/
  openDoms : List ℕ
  /-- Domain radices of internal `COPY` nodes `I` (summed out during contraction). -/
  internalDoms : List ℕ
  /-- Number of right `ADD` gates. -/
  numAdd       : ℕ
  /-- Internal `COPY` weight `λ_u(s)` (`u < internalDoms.length`). -/
  internalCopyWeight : ℕ → ℕ → ℚ
  /-- Bias at `ADD` gate `v` conditioned on boundary port configuration `portCfg`. -/
  openAddBias  : List ℕ → ℕ → ℚ
  /-- Wire signal from internal `COPY` node `u` (in state `s`) to `ADD` gate `v` under `portCfg`. -/
  openEdgeWeight : List ℕ → ℕ → ℕ → ℕ → ℚ

/-- Fiber `BipartiteNet` obtained by clamping open boundary ports to `portCfg`. -/
def OpenBipartiteNet.toClosedFiber (ON : OpenBipartiteNet) (portCfg : List ℕ) : BipartiteNet where
  copyDoms   := ON.internalDoms
  numAdd     := ON.numAdd
  copyWeight := ON.internalCopyWeight
  addBias    := ON.openAddBias portCfg
  edgeWeight := ON.openEdgeWeight portCfg

/-- **Holographic Boundary Evaluation (`openHolantEval`)**:
Returns the full boundary response function `List ℕ → ℚ` on `openDoms` without scalar collapse. -/
def openHolantEval (ON : OpenBipartiteNet) (portCfg : List ℕ) : ℚ :=
  holantEval (ON.toClosedFiber portCfg)

/-- Final screen readout closing open boundary ports against boundary weights `portWeight`. -/
def closeOpenNet (ON : OpenBipartiteNet) (portWeight : ℕ → ℕ → ℚ) : ℚ :=
  sumConfigs ON.openDoms fun portCfg =>
    prodRange ON.openDoms.length (fun p => portWeight p (CubicalPrim.getAt 0 portCfg p)) *
      openHolantEval ON portCfg

theorem ValidConfig.length_eq {doms cfg : List ℕ} (h : ValidConfig doms cfg) :
    cfg.length = doms.length := by
  induction doms generalizing cfg with
  | nil =>
    cases cfg with
    | nil => rfl
    | cons _ _ => exact False.elim h
  | cons d ds ih =>
    cases cfg with
    | nil => exact False.elim h
    | cons s ss => exact congrArg (· + 1) (ih h.2)

/-- **Holographic Boundary-Closure Equivalence**:
Contracting internal nodes first (`openHolantEval`) and closing boundary ports at readout
(`closeOpenNet`) equals joint contraction over `openDoms ++ internalDoms` identically. -/
theorem closeOpenNet_eq_joint (ON : OpenBipartiteNet) (portWeight : ℕ → ℕ → ℚ) :
    closeOpenNet ON portWeight =
      sumConfigs (ON.openDoms ++ ON.internalDoms) (fun fullCfg =>
        let portCfg := fullCfg.take ON.openDoms.length
        let intCfg  := fullCfg.drop ON.openDoms.length
        prodRange ON.openDoms.length (fun p => portWeight p (CubicalPrim.getAt 0 portCfg p)) *
          configWeight (ON.toClosedFiber portCfg) intCfg) := by
  unfold closeOpenNet openHolantEval holantEval
  rw [sumConfigs_append]
  apply sumConfigs_congr
  intro portCfg hport
  rw [← sumConfigs_mul_left]
  have hlen : portCfg.length = ON.openDoms.length := hport.length_eq
  apply sumConfigs_congr
  intro intCfg _
  have htake : (portCfg ++ intCfg).take ON.openDoms.length = portCfg := by
    rw [← hlen, List.take_left]
  have hdrop : (portCfg ++ intCfg).drop ON.openDoms.length = intCfg := by
    rw [← hlen, List.drop_left]
  dsimp only
  rw [htake, hdrop]

/-! ### 3. Levi Incidence Star Equivalence & `GL_r(ℚ)` Holographic Gauge Invariance -/

/-- Direct evaluation of a rank-`r`, order-`d` CP tensor
`T(idx) = ∑_{α < r} bondWeight(α) * ∏_{m < d} factor(m, α, idx[m])`. -/
def cpTensorEval (d r : ℕ) (bondWeight : ℕ → ℚ)
    (factor : ℕ → ℕ → ℕ → ℚ) (idx : List ℕ) : ℚ :=
  CubicalPrim.sumRange r fun α =>
    bondWeight α * prodRange d (fun m => factor m α (CubicalPrim.getAt 0 idx m))

/-- **2D Levi Incidence Star Network (`leviStarOpenNet`)**:
Absorbs tensor order `d = modeDoms.length` as the degree of a *single* internal `COPY` hub of
bond dimension `r` (`internalDoms = [r]`) wired to `d` factor `ADD` ports. -/
def leviStarOpenNet (modeDoms : List ℕ) (r : ℕ) (bondWeight : ℕ → ℚ)
    (factor : ℕ → ℕ → ℕ → ℚ) : OpenBipartiteNet where
  openDoms           := modeDoms
  internalDoms       := [r]
  numAdd             := modeDoms.length
  internalCopyWeight := fun _ α => bondWeight α
  openAddBias        := fun _ _ => 0
  openEdgeWeight     := fun portCfg _ m α => factor m α (CubicalPrim.getAt 0 portCfg m)

/-- **Levi Incidence Star Equivalence Theorem**:
Evaluating the 2D bipartite Levi star network at any open port index `idx` reproduces the
arbitrary-order `d` CP tensor `cpTensorEval` identically (`rank = bond dimension r`). -/
theorem leviStar_openHolantEval_eq_cpTensorEval
    (modeDoms : List ℕ) (r : ℕ) (bondWeight : ℕ → ℚ)
    (factor : ℕ → ℕ → ℕ → ℚ) (idx : List ℕ) :
    openHolantEval (leviStarOpenNet modeDoms r bondWeight factor) idx =
      cpTensorEval modeDoms.length r bondWeight factor idx := by
  unfold openHolantEval holantEval leviStarOpenNet OpenBipartiteNet.toClosedFiber cpTensorEval
  dsimp only [sumConfigs]
  apply CubicalPrim.sumRange_congr
  intro α _
  unfold configWeight addGateEval
  dsimp only [List.length_singleton, prodRange, CubicalPrim.sumRange, CubicalPrim.getAt]
  rw [one_mul]
  congr 1
  apply prodRange_congr
  intro m _
  ring

/-- General `m × n` bilinear bipartite coupling `∑_{i < m} ∑_{j < n} W(i, j) * a_i * b_j`. -/
def biCycleForm (m n : ℕ) (W : ℕ → ℕ → ℚ) (a b : ℕ → ℚ) : ℚ :=
  CubicalPrim.sumRange m (fun i =>
    CubicalPrim.sumRange n (fun j => W i j * a i * b j))

/-- Two-branch `BipartiteNet` (`copyDoms = [r]`, `numAdd = 2`) contracting left vector `a` (`m`)
and right vector `b` (`n`) across rank-`r` Levi factors `L (m × r)` and `R (r × n)`. -/
def leviBilinearNet (m n r : ℕ) (L R : ℕ → ℕ → ℚ) (a b : ℕ → ℚ) : BipartiteNet where
  copyDoms   := [r]
  numAdd     := 2
  copyWeight := fun _ _ => 1
  addBias    := fun _ => 0
  edgeWeight := fun _ v α =>
    if v = 0 then
      CubicalPrim.sumRange m (fun i => a i * L i α)
    else
      CubicalPrim.sumRange n (fun j => R α j * b j)

/-- **Bilinear Levi Star Factorization Theorem**:
Contracting `a` and `b` across `W(i, j) = ∑_{α < r} L(i, α) R(α, j)` equals `holantEval` of
the rank-`r` two-branch `leviBilinearNet`. -/
theorem biCycleForm_eq_leviBilinearNet (m n r : ℕ) (L R : ℕ → ℕ → ℚ) (a b : ℕ → ℚ) :
    biCycleForm m n (fun i j => CubicalPrim.sumRange r (fun α => L i α * R α j)) a b =
      holantEval (leviBilinearNet m n r L R a b) := by
  unfold biCycleForm holantEval
  have hrhs : sumConfigs (leviBilinearNet m n r L R a b).copyDoms
      (configWeight (leviBilinearNet m n r L R a b)) =
      CubicalPrim.sumRange r (fun α =>
        CubicalPrim.sumRange m (fun i => a i * L i α) *
          CubicalPrim.sumRange n (fun j => R α j * b j)) := by
    dsimp only [leviBilinearNet, sumConfigs]
    apply CubicalPrim.sumRange_congr
    intro α _
    unfold configWeight addGateEval
    dsimp only [List.length_singleton, prodRange, CubicalPrim.sumRange, CubicalPrim.getAt]
    simp only [↓reduceIte, Nat.one_ne_zero]
    ring
  rw [hrhs]
  have hlhs : CubicalPrim.sumRange m (fun i =>
      CubicalPrim.sumRange n (fun j =>
        CubicalPrim.sumRange r (fun α => L i α * R α j) * a i * b j)) =
      CubicalPrim.sumRange r (fun α =>
        CubicalPrim.sumRange m (fun i =>
          CubicalPrim.sumRange n (fun j => (a i * L i α) * (R α j * b j)))) := by
    trans CubicalPrim.sumRange m (fun i =>
      CubicalPrim.sumRange r (fun α =>
        CubicalPrim.sumRange n (fun j => (a i * L i α) * (R α j * b j))))
    · apply CubicalPrim.sumRange_congr
      intro i _
      rw [← CubicalPrim.sumRange_comm]
      apply CubicalPrim.sumRange_congr
      intro j _
      rw [← CubicalPrim.sumRange_mul_right, ← CubicalPrim.sumRange_mul_right]
      apply CubicalPrim.sumRange_congr
      intro α _
      ring
    · exact CubicalPrim.sumRange_comm m r _
  rw [hlhs]
  apply CubicalPrim.sumRange_congr
  intro α _
  have hpull : CubicalPrim.sumRange m (fun i =>
      CubicalPrim.sumRange n (fun j => (a i * L i α) * (R α j * b j))) =
      CubicalPrim.sumRange m (fun i =>
        (a i * L i α) * CubicalPrim.sumRange n (fun j => R α j * b j)) := by
    apply CubicalPrim.sumRange_congr
    intro i _
    exact CubicalPrim.sumRange_mul_left n (a i * L i α) _
  rw [hpull, CubicalPrim.sumRange_mul_right]

/-- Purely rational `r × r` matrix right-inverse predicate `G · G_inv = I_r` (`GL_r(ℚ)` gauge). -/
def IsRightInvMat (r : ℕ) (G G_inv : ℕ → ℕ → ℚ) : Prop :=
  ∀ α < r, ∀ γ < r,
    CubicalPrim.sumRange r (fun β => G α β * G_inv β γ) = if α = γ then 1 else 0

/-- Right-multiply left Levi factor `L` by rational gauge matrix `G`: `(L · G)(i, β)`. -/
def gaugeLeftFactor (r : ℕ) (L G : ℕ → ℕ → ℚ) (i β : ℕ) : ℚ :=
  CubicalPrim.sumRange r (fun α => L i α * G α β)

/-- Left-multiply right Levi factor `R` by inverse gauge `G_inv`: `(G_inv · R)(β, j)`. -/
def gaugeRightFactor (r : ℕ) (G_inv R : ℕ → ℕ → ℚ) (β j : ℕ) : ℚ :=
  CubicalPrim.sumRange r (fun γ => G_inv β γ * R γ j)

/-- **Purely Rational Valiant Holographic Gauge Invariance (`GL_r(ℚ)`)**:
Inserting any invertible rational matrix pair `(G, G_inv)` (`G · G_inv = I_r`, zero `√-1`) on
the internal bond wire leaves `holantEval (leviBilinearNet ...)` identically invariant. -/
theorem leviBilinear_gauge_invariance (m n r : ℕ) (L R G G_inv : ℕ → ℕ → ℚ)
    (hinv : IsRightInvMat r G G_inv) (a b : ℕ → ℚ) :
    holantEval (leviBilinearNet m n r (gaugeLeftFactor r L G) (gaugeRightFactor r G_inv R) a b) =
      holantEval (leviBilinearNet m n r L R a b) := by
  rw [← biCycleForm_eq_leviBilinearNet, ← biCycleForm_eq_leviBilinearNet]
  unfold biCycleForm
  apply CubicalPrim.sumRange_congr
  intro i _
  apply CubicalPrim.sumRange_congr
  intro j _
  have hbond : CubicalPrim.sumRange r
      (fun β => gaugeLeftFactor r L G i β * gaugeRightFactor r G_inv R β j) =
      CubicalPrim.sumRange r (fun α => L i α * R α j) := by
    unfold gaugeLeftFactor gaugeRightFactor
    have h1 : CubicalPrim.sumRange r (fun β =>
        CubicalPrim.sumRange r (fun α => L i α * G α β) *
        CubicalPrim.sumRange r (fun γ => G_inv β γ * R γ j)) =
        CubicalPrim.sumRange r (fun α =>
          CubicalPrim.sumRange r (fun γ =>
            (L i α * R γ j) * CubicalPrim.sumRange r (fun β => G α β * G_inv β γ))) := by
      trans CubicalPrim.sumRange r (fun β =>
        CubicalPrim.sumRange r (fun α =>
          CubicalPrim.sumRange r (fun γ => (L i α * R γ j) * (G α β * G_inv β γ))))
      · apply CubicalPrim.sumRange_congr
        intro β _
        rw [← CubicalPrim.sumRange_mul_right]
        apply CubicalPrim.sumRange_congr
        intro α _
        rw [← CubicalPrim.sumRange_mul_left]
        apply CubicalPrim.sumRange_congr
        intro γ _
        ring
      · rw [CubicalPrim.sumRange_comm r r]
        apply CubicalPrim.sumRange_congr
        intro α _
        rw [CubicalPrim.sumRange_comm r r]
        apply CubicalPrim.sumRange_congr
        intro γ _
        exact CubicalPrim.sumRange_mul_left r (L i α * R γ j) _
    rw [h1]
    apply CubicalPrim.sumRange_congr
    intro α hα
    have hcollapse : CubicalPrim.sumRange r (fun γ =>
        (L i α * R γ j) * CubicalPrim.sumRange r (fun β => G α β * G_inv β γ)) =
        CubicalPrim.sumRange r (fun γ => if α = γ then L i α * R γ j else 0) := by
      apply CubicalPrim.sumRange_congr
      intro γ hγ
      rw [hinv α hα γ hγ]
      split <;> ring
    rw [hcollapse, CubicalPrim.sumRange_ite_eq hα]
  dsimp only; rw [hbond]

/-! ### 4. `K_{2,2}` Bialgebra Cross-Rewiring & Punctured Wedge Obstructions -/

/-- General multi-branch **single-waist tree network** (`copyDoms = [1]`, `numAdd = doms.length`,
`β₁ = 0`): sums each branch `u` via an `ADD` gate first, then multiplies at 1 waist `COPY` gate. -/
def waistMultiNet (doms : List ℕ) (inputs : ℕ → ℕ → ℚ) : BipartiteNet where
  copyDoms   := [1]
  numAdd     := doms.length
  copyWeight := fun _ _ => 1
  addBias    := fun v => CubicalPrim.sumRange (CubicalPrim.getAt 0 doms v) (fun s => inputs v s)
  edgeWeight := fun _ _ _ => 0

/-- General multi-branch **cross-cycle network** (`copyDoms = doms`, `numAdd = 0`): copies every
branch state across the complete multipartite graph and sums all cross-products. -/
def cycleMultiNet (doms : List ℕ) (inputs : ℕ → ℕ → ℚ) : BipartiteNet where
  copyDoms   := doms
  numAdd     := 0
  copyWeight := inputs
  addBias    := fun _ => 0
  edgeWeight := fun _ _ _ => 0

/-- **General Multi-Branch Bialgebra Rewiring Theorem**:
The single-waist `ADD`-then-`COPY` network (`waistMultiNet`) evaluates identically to the
expanded `COPY`-then-`ADD` cross-wired network (`cycleMultiNet`). -/
theorem multi_bialgebra_rewiring (doms : List ℕ) (inputs : ℕ → ℕ → ℚ) :
    holantEval (waistMultiNet doms inputs) = holantEval (cycleMultiNet doms inputs) := by
  unfold holantEval
  have hlhs : sumConfigs (waistMultiNet doms inputs).copyDoms
      (configWeight (waistMultiNet doms inputs)) =
      prodRange doms.length
        (fun v => CubicalPrim.sumRange (CubicalPrim.getAt 0 doms v) (fun s => inputs v s)) := by
    dsimp only [waistMultiNet, sumConfigs, CubicalPrim.sumRange, configWeight, addGateEval,
      List.length_singleton, prodRange, CubicalPrim.getAt]
    rw [zero_add, mul_one, one_mul]
    apply prodRange_congr
    intro v _
    ring
  have hrhs : sumConfigs (cycleMultiNet doms inputs).copyDoms
      (configWeight (cycleMultiNet doms inputs)) =
      sumConfigs doms
        (fun cfg => prodRange doms.length (fun u => inputs u (CubicalPrim.getAt 0 cfg u))) := by
    dsimp only [cycleMultiNet]
    apply sumConfigs_congr
    intro cfg _
    unfold configWeight
    dsimp only [prodRange]
    exact mul_one _
  rw [hlhs, hrhs]
  exact prodRange_sumRange_eq_sumConfigs_prodRange doms inputs

/-- Canonical `2 × 2` single-waist (`β₁ = 0`) bipartite network
for inputs `(a₀, a₁)` and `(b₀, b₁)`. -/
def K22WaistNet (a₀ a₁ b₀ b₁ : ℚ) : BipartiteNet :=
  waistMultiNet [2, 2] (fun u s =>
    if u = 0 then (if s = 0 then a₀ else a₁) else (if s = 0 then b₀ else b₁))

/-- Canonical `K_{2,2}` (`β₁ = 1` four-cycle) bipartite network
for inputs `(a₀, a₁)` and `(b₀, b₁)`. -/
def K22CycleNet (a₀ a₁ b₀ b₁ : ℚ) : BipartiteNet :=
  cycleMultiNet [2, 2] (fun u s =>
    if u = 0 then (if s = 0 then a₀ else a₁) else (if s = 0 then b₀ else b₁))

theorem holantEval_K22WaistNet (a₀ a₁ b₀ b₁ : ℚ) :
    holantEval (K22WaistNet a₀ a₁ b₀ b₁) = (a₀ + a₁) * (b₀ + b₁) := by
  unfold K22WaistNet waistMultiNet holantEval configWeight addGateEval
  dsimp only [sumConfigs, CubicalPrim.sumRange, prodRange, List.length_cons,
    List.length_nil, CubicalPrim.getAt]
  simp only [↓reduceIte, Nat.one_ne_zero]
  ring

theorem holantEval_K22CycleNet (a₀ a₁ b₀ b₁ : ℚ) :
    holantEval (K22CycleNet a₀ a₁ b₀ b₁) = a₀ * b₀ + a₀ * b₁ + a₁ * b₀ + a₁ * b₁ := by
  unfold K22CycleNet cycleMultiNet holantEval configWeight
  dsimp only [sumConfigs, CubicalPrim.sumRange, prodRange, List.length_cons,
    List.length_nil, CubicalPrim.getAt]
  simp only [↓reduceIte, Nat.one_ne_zero]
  ring

/-- **`K_{2,2}` Bialgebra Cross-Rewiring Theorem (`K22_bialgebra_rewiring`)**:
The graph-theoretic avatar of ring distributivity: rewiring the `β₁ = 0` single-waist
`ADD`-then-`COPY` network into the `β₁ = 1` `K_{2,2}` `COPY`-then-`ADD` cycle preserves
`holantEval` identically and expands `(a₀ + a₁)(b₀ + b₁) = a₀b₀ + a₀b₁ + a₁b₀ + a₁b₁`. -/
theorem K22_bialgebra_rewiring (a₀ a₁ b₀ b₁ : ℚ) :
    holantEval (K22WaistNet a₀ a₁ b₀ b₁) = holantEval (K22CycleNet a₀ a₁ b₀ b₁) ∧
      holantEval (K22CycleNet a₀ a₁ b₀ b₁) = a₀ * b₀ + a₀ * b₁ + a₁ * b₀ + a₁ * b₁ :=
  ⟨multi_bialgebra_rewiring [2, 2] _, holantEval_K22CycleNet a₀ a₁ b₀ b₁⟩

/-- `2 × 2` Shoelace / wedge determinant
`W(0,0) W(1,1) - W(0,1) W(1,0)` of a `K_{2,2}` weight table. -/
def det2x2 (W : ℕ → ℕ → ℚ) : ℚ :=
  W 0 0 * W 1 1 - W 0 1 * W 1 0

/-- Arithmetic punctured `K_{2,2}` weight table (`[[1, 1], [1, 0]]`, pruning the `(1, 1)` wire). -/
def puncturedK22Weight (i j : ℕ) : ℚ :=
  if i = 0 ∧ j = 0 then 1
  else if i = 0 ∧ j = 1 then 1
  else if i = 1 ∧ j = 0 then 1
  else 0

@[simp]
theorem det2x2_puncturedK22Weight : det2x2 puncturedK22Weight = -1 := by
  norm_num [det2x2, puncturedK22Weight]


theorem biCycleForm_two (W : ℕ → ℕ → ℚ) (a b : ℕ → ℚ) :
    biCycleForm 2 2 W a b =
      W 0 0 * a 0 * b 0 + W 0 1 * a 0 * b 1 +
      W 1 0 * a 1 * b 0 + W 1 1 * a 1 * b 1 := by
  dsimp only [biCycleForm, CubicalPrim.sumRange]
  ring

/-- **Non-Linear Waist Obstruction Theorem (`no_waist_of_det2_ne_zero`)**:
Whenever a `K_{2,2}` coupling `W` has non-zero wedge determinant `det2x2 W ≠ 0` (such as
`puncturedK22Weight`), `biCycleForm 2 2 W` cannot factor through *any* single-waist product
`f(a) * g(b)` — not even for arbitrary non-linear functions `f, g : (ℕ → ℚ) → ℚ`! -/
theorem no_waist_of_det2_ne_zero {W : ℕ → ℕ → ℚ} (hdet : det2x2 W ≠ 0) :
    ¬ ∃ (f g : (ℕ → ℚ) → ℚ), ∀ a b : ℕ → ℚ, biCycleForm 2 2 W a b = f a * g b := by
  rintro ⟨f, g, hfg⟩
  let e₀ : ℕ → ℚ := fun k => if k = 0 then 1 else 0
  let e₁ : ℕ → ℚ := fun k => if k = 1 then 1 else 0
  have he00 : e₀ 0 = 1 := rfl
  have he01 : e₀ 1 = 0 := rfl
  have he10 : e₁ 0 = 0 := rfl
  have he11 : e₁ 1 = 1 := rfl
  have h00 : W 0 0 = f e₀ * g e₀ := by
    have h := hfg e₀ e₀; rw [biCycleForm_two, he00, he01] at h; linarith
  have h01 : W 0 1 = f e₀ * g e₁ := by
    have h := hfg e₀ e₁; rw [biCycleForm_two, he00, he01, he10, he11] at h; linarith
  have h10 : W 1 0 = f e₁ * g e₀ := by
    have h := hfg e₁ e₀; rw [biCycleForm_two, he00, he01, he10, he11] at h; linarith
  have h11 : W 1 1 = f e₁ * g e₁ := by
    have h := hfg e₁ e₁; rw [biCycleForm_two, he10, he11] at h; linarith
  apply hdet
  unfold det2x2
  rw [h00, h01, h10, h11]
  ring

/-- **Mixed Second-Difference Identity for `biCycleForm`**:
`F(a, b) - F(a, 0) - F(0, b) + F(0, 0) = F(a, b)` identically, providing a direct obstruction
against any additive decomposition `Φ_A(a) + Φ_B(b)`. -/
theorem mixed_diff_biCycleForm (m n : ℕ) (W : ℕ → ℕ → ℚ) (a b : ℕ → ℚ) :
    let z : ℕ → ℚ := fun _ => 0
    biCycleForm m n W a b - biCycleForm m n W a z -
      biCycleForm m n W z b + biCycleForm m n W z z =
    biCycleForm m n W a b := by
  dsimp only
  have haz : biCycleForm m n W a (fun _ => 0) = 0 := by
    unfold biCycleForm
    apply CubicalPrim.sumRange_eq_zero
    intro i _
    apply CubicalPrim.sumRange_eq_zero
    intro j _
    ring
  have hzb : biCycleForm m n W (fun _ => 0) b = 0 := by
    unfold biCycleForm
    apply CubicalPrim.sumRange_eq_zero
    intro i _
    apply CubicalPrim.sumRange_eq_zero
    intro j _
    ring
  have hzz : biCycleForm m n W (fun _ => 0) (fun _ => 0) = 0 := by
    unfold biCycleForm
    apply CubicalPrim.sumRange_eq_zero
    intro i _
    apply CubicalPrim.sumRange_eq_zero
    intro j _
    ring
  rw [haz, hzb, hzz]
  ring

/-- **Non-Linear Additive-Split Obstruction Theorem**:
Whenever `biCycleForm m n W a₀ b₀ ≠ 0` at a single witness pair `(a₀, b₀)`, no additive
splitting `Φ_A(a) + Φ_B(b)` (even non-homomorphic!) can represent `biCycleForm m n W`. -/
theorem no_additive_split_of_biCycleForm_ne_zero {m n : ℕ} {W : ℕ → ℕ → ℚ}
    {a₀ b₀ : ℕ → ℚ} (hne : biCycleForm m n W a₀ b₀ ≠ 0) :
    ¬ ∃ (Φ_A Φ_B : (ℕ → ℚ) → ℚ), ∀ a b : ℕ → ℚ,
        biCycleForm m n W a b = Φ_A a + Φ_B b := by
  rintro ⟨Φ_A, Φ_B, hsplit⟩
  let z : ℕ → ℚ := fun _ => 0
  have hmd := mixed_diff_biCycleForm m n W a₀ b₀
  dsimp only at hmd
  rw [hsplit a₀ b₀, hsplit a₀ z, hsplit z b₀, hsplit z z] at hmd
  have h0 : Φ_A a₀ + Φ_B b₀ - (Φ_A a₀ + Φ_B z) - (Φ_A z + Φ_B b₀) + (Φ_A z + Φ_B z) = 0 := by
    ring
  rw [h0, ← hsplit a₀ b₀] at hmd
  exact hne hmd.symm

/-! ### 5. Compile-Time Kernel Sanity Witnesses (`decide` / `norm_num`) -/

-- (1) Concrete `K_{2,2}` bialgebra rewiring check on rational inputs:
example :
    holantEval (K22WaistNet (3 / 2) (5 / 3) (7 / 5) (-1 / 2)) = 57 / 20 ∧
      holantEval (K22CycleNet (3 / 2) (5 / 3) (7 / 5) (-1 / 2)) = 57 / 20 := by
  rw [holantEval_K22WaistNet, holantEval_K22CycleNet]
  norm_num

-- (2) Order-`4`, rank-`2` Levi Incidence Star check (`zero` 4D array):
example :
    let factor : ℕ → ℕ → ℕ → ℚ := fun m α s => ((m + 1 + α + s : ℕ) : ℚ)
    let bw : ℕ → ℚ := fun α => if α = 0 then 1 / 2 else 1 / 3
    openHolantEval (leviStarOpenNet [3, 3, 3, 3] 2 bw factor) [1, 0, 2, 1] =
      cpTensorEval 4 2 bw factor [1, 0, 2, 1] :=
  leviStar_openHolantEval_eq_cpTensorEval [3, 3, 3, 3] 2 _ _ [1, 0, 2, 1]

-- (3) `(3, 4, 5)` Pythagorean Cayley rotor `GL₂(ℚ)` gauge invariance on `leviBilinearNet`:
def pythagGauge : ℕ → ℕ → ℚ
  | 0, 0 => 3 / 5
  | 0, 1 => -4 / 5
  | 1, 0 => 4 / 5
  | 1, 1 => 3 / 5
  | _, _ => 0

def pythagGaugeInv : ℕ → ℕ → ℚ
  | 0, 0 => 3 / 5
  | 0, 1 => 4 / 5
  | 1, 0 => -4 / 5
  | 1, 1 => 3 / 5
  | _, _ => 0

theorem isRightInvMat_pythagGauge : IsRightInvMat 2 pythagGauge pythagGaugeInv := by
  intro α hα γ hγ
  rcases Nat.lt_succ_iff_lt_or_eq.mp hα with hα0 | rfl
  · have rfl_α : α = 0 := by omega
    subst rfl_α
    rcases Nat.lt_succ_iff_lt_or_eq.mp hγ with hγ0 | rfl
    · have rfl_γ : γ = 0 := by omega
      subst rfl_γ
      norm_num [CubicalPrim.sumRange, pythagGauge, pythagGaugeInv]
    · norm_num [CubicalPrim.sumRange, pythagGauge, pythagGaugeInv]
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hγ with hγ0 | rfl
    · have rfl_γ : γ = 0 := by omega
      subst rfl_γ
      norm_num [CubicalPrim.sumRange, pythagGauge, pythagGaugeInv]
    · norm_num [CubicalPrim.sumRange, pythagGauge, pythagGaugeInv]

-- (4) Punctured `K_{2,2}` simultaneously defeats waist factorization AND additive splitting:
theorem puncturedK22_no_waist :
    ¬ ∃ (f g : (ℕ → ℚ) → ℚ), ∀ a b : ℕ → ℚ,
        biCycleForm 2 2 puncturedK22Weight a b = f a * g b :=
  no_waist_of_det2_ne_zero (by rw [det2x2_puncturedK22Weight]; norm_num)

theorem puncturedK22_no_additive_split :
    ¬ ∃ (Φ_A Φ_B : (ℕ → ℚ) → ℚ), ∀ a b : ℕ → ℚ,
        biCycleForm 2 2 puncturedK22Weight a b = Φ_A a + Φ_B b := by
  refine no_additive_split_of_biCycleForm_ne_zero (a₀ := fun _ => 1) (b₀ := fun _ => 1) ?_
  norm_num [biCycleForm, CubicalPrim.sumRange, puncturedK22Weight]

end Holant

end ConstructiveContinuum
