/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Holant.BipartiteNet
public import ConstructiveContinuum.Clifford.SchurInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Open-Port Feedback Networks & Holographic `O(n³)` Schur Elimination (`OpenSchurHolant`)

File path: `ConstructiveContinuum/Holant/OpenSchurHolant.lean`

This file couples Layer-6 `BipartiteNet` open boundary ports with Layer-5 `Clifford/SchurInverse`,
compressing arbitrary internal `β₁ ≥ 1` feedback loops `I` (`Fin m`) into exact boundary effective
operators on `∂` (`Fin p`) with zero pivoting and zero information loss (`Iron Law 2`):

1. **Cast-Free Block Splitting (`inlPort`, `inrInt`, `joinVec`, `CBlock`)**: Right-peeling
   `finSum_snoc` and `m`-inductive `finSum_split_add` avoiding `Fin.cast` overhead.
2. **Open-Port Feedback Network (`OpenPortNet p m`) & `effBoundaryOp`**:
   `H_eff(∂) = K_∂∂ + K_∂I · schurInv(1 - K_II) · K_I∂`.
3. **Three Holographic Equivalence Theorems**:
   - **Theorem A (`openPort_transfer_holographic`)**: Unique internal loop solution and exact
     boundary transfer equivalence;
   - **Theorem B (`isStrictlyAccretive_subblocks_of_full`)**: Strict accretivity of `1 - K_full`
     descends intact to both `1 - K_II` and `1 - H_eff(∂)`;
   - **Theorem C (`global_schurInv_topLeft_eq_effBoundary_schurInv`)**: The `p × p` boundary block
     of `schurInv(1 - K_full)` equals `schurInv(1 - H_eff(∂))` identically.
4. **Rational Bridge to `BipartiteNet` (`effBoundary_rat_bilinear_eq_biCycleForm`)**: Unconditional
   alignment between `effBoundaryOp` boundary inner products and `biCycleForm`.
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Holant

open Valuation Valuation.RatComplex Horizon Clifford

/-! ### 1. Right-Peeling `finSum`, Cast-Free `Fin (p + m)` Splitting & `sumRange` Bridge -/

@[simp]
theorem finSum_zero_len {R : Type*} [AddCommMonoid R] (f : Fin 0 → R) :
    finSum f = 0 := rfl

theorem finSum_succ_left {R : Type*} [AddCommMonoid R] {n : ℕ} (f : Fin (n + 1) → R) :
    finSum f = f 0 + finSum (fun j : Fin n => f j.succ) := rfl

/-- Embed `Fin n` into `Fin (n + 1)` preserving `.val` (`0 .. n - 1`). -/
def finCastSucc {n : ℕ} (i : Fin n) : Fin (n + 1) :=
  ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩

/-- Last index `n` inside `Fin (n + 1)`. -/
def finLast (n : ℕ) : Fin (n + 1) :=
  ⟨n, Nat.lt_succ_self n⟩

/-- Right-peeling formula for `finSum` over `Fin (n + 1)`. -/
theorem finSum_snoc {R : Type*} [AddCommMonoid R] :
    {n : ℕ} → (f : Fin (n + 1) → R) →
    finSum f = finSum (fun i : Fin n => f (finCastSucc i)) + f (finLast n)
  | 0, f => by
    rw [finSum_succ_left, finSum_zero_len, finSum_zero_len,
        add_zero (f 0), zero_add (f (finLast 0))]
    exact congrArg f (Fin.ext rfl)
  | n + 1, f => by
    rw [finSum_succ_left f,
        finSum_succ_left (fun i : Fin (n + 1) => f (finCastSucc i)),
        finSum_snoc (fun j : Fin (n + 1) => f j.succ)]
    have h0 : f 0 = f (finCastSucc 0) := congrArg f (Fin.ext rfl)
    have hsucc : finSum (fun i : Fin n => f (finCastSucc i).succ) =
        finSum (fun i : Fin n => f (finCastSucc i.succ)) :=
      finSum_congr fun i => congrArg f (Fin.ext rfl)
    have hlast : f (finLast n).succ = f (finLast (n + 1)) :=
      congrArg f (Fin.ext rfl)
    rw [h0, hsucc, hlast, add_assoc]

/-- Left-block injection `Fin p → Fin (p + m)` (`0 .. p - 1`, open boundary ports `∂`). -/
def inlPort {p m : ℕ} (i : Fin p) : Fin (p + m) :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p m)⟩

/-- Right-block injection `Fin m → Fin (p + m)` (`p .. p + m - 1`, internal loop nodes `I`). -/
def inrInt {p m : ℕ} (k : Fin m) : Fin (p + m) :=
  ⟨p + k.val, Nat.add_lt_add_left k.isLt p⟩

/-- Cast-free block-sum decomposition over `Fin (p + m)` proved by induction on `m`. -/
theorem finSum_split_add {R : Type*} [AddCommMonoid R] (p : ℕ) :
    {m : ℕ} → (f : Fin (p + m) → R) →
    finSum f = finSum (fun i : Fin p => f (inlPort i)) + finSum (fun k : Fin m => f (inrInt k))
  | 0, f => by
    rw [finSum_zero_len, add_zero (finSum fun i : Fin p => f (inlPort i))]
    exact finSum_congr fun i => congrArg f (Fin.ext rfl)
  | m + 1, f => by
    rw [finSum_snoc f]
    change finSum (fun idx : Fin (p + m) => f (finCastSucc idx)) + f (finLast (p + m)) = _
    rw [finSum_split_add p (fun idx : Fin (p + m) => f (finCastSucc idx)),
        finSum_snoc (fun k : Fin (m + 1) => f (inrInt k))]
    have hL : finSum (fun i : Fin p => f (finCastSucc (inlPort i))) =
        finSum (fun i : Fin p => f (inlPort i)) :=
      finSum_congr fun i => congrArg f (Fin.ext rfl)
    have hM : finSum (fun k : Fin m => f (finCastSucc (inrInt k))) =
        finSum (fun k : Fin m => f (inrInt (finCastSucc k))) :=
      finSum_congr fun k => congrArg f (Fin.ext rfl)
    have hR : f (finLast (p + m)) = f (inrInt (finLast m)) :=
      congrArg f (Fin.ext rfl)
    rw [hL, hM, hR, add_assoc]

/-- Exact alignment between `Horizon.finSum` (`Fin n → ℚ`) and `CubicalPrim.sumRange`. -/
theorem finSum_eq_sumRange : {n : ℕ} → (g : ℕ → ℚ) →
    finSum (fun i : Fin n => g i.val) = CubicalPrim.sumRange n g
  | 0, _ => rfl
  | n + 1, g => by
    rw [finSum_snoc, CubicalPrim.sumRange_succ, ← finSum_eq_sumRange g]
    rfl

theorem finSum_re : {n : ℕ} → (f : Fin n → RatComplex) →
    (finSum f).re = finSum (fun i => (f i).re)
  | 0, _ => zero_re
  | _ + 1, f => by
    rw [finSum_succ_left, finSum_succ_left, add_re, finSum_re]

/-! ### 2. Rectangular Blocks `CBlock`, Vector Gluing `joinVec` & 4-Block Matrices -/

/-- Concatenate boundary vector `u : CVec p` and
internal vector `w : CVec m` into `CVec (p + m)`. -/
def joinVec {p m : ℕ} (u : CVec p) (w : CVec m) : CVec (p + m) :=
  fun idx =>
    if h : idx.val < p then
      u ⟨idx.val, h⟩
    else
      w ⟨idx.val - p, by have := idx.isLt; omega⟩

/-- Project `CVec (p + m)` onto open boundary ports `CVec p`. -/
def projPort {p m : ℕ} (v : CVec (p + m)) : CVec p :=
  fun i => v (inlPort i)

/-- Project `CVec (p + m)` onto internal loop nodes `CVec m`. -/
def projInt {p m : ℕ} (v : CVec (p + m)) : CVec m :=
  fun k => v (inrInt k)

@[simp]
theorem joinVec_inlPort {p m : ℕ} (u : CVec p) (w : CVec m) (i : Fin p) :
    joinVec u w (inlPort i) = u i := by
  unfold joinVec inlPort
  simp [i.isLt]

@[simp]
theorem joinVec_inrInt {p m : ℕ} (u : CVec p) (w : CVec m) (k : Fin m) :
    joinVec u w (inrInt k) = w k := by
  unfold joinVec inrInt
  have hnot : ¬ (p + k.val < p) := by omega
  simp [hnot]

@[simp]
theorem projPort_joinVec {p m : ℕ} (u : CVec p) (w : CVec m) :
    projPort (joinVec u w) = u := by
  funext i
  exact joinVec_inlPort u w i

@[simp]
theorem projInt_joinVec {p m : ℕ} (u : CVec p) (w : CVec m) :
    projInt (joinVec u w) = w := by
  funext k
  exact joinVec_inrInt u w k

@[simp]
theorem joinVec_proj {p m : ℕ} (v : CVec (p + m)) :
    joinVec (projPort v) (projInt v) = v := by
  funext idx
  unfold joinVec projPort projInt inlPort inrInt
  split
  · exact congrArg v (Fin.ext rfl)
  · next hnot =>
    apply congrArg v
    apply Fin.ext
    dsimp only
    omega

theorem vecDot_joinVec {p m : ℕ} (u₁ u₂ : CVec p) (w₁ w₂ : CVec m) :
    vecDot (joinVec u₁ w₁) (joinVec u₂ w₂) = vecDot u₁ u₂ + vecDot w₁ w₂ := by
  unfold vecDot
  rw [finSum_split_add p]
  simp only [joinVec_inlPort, joinVec_inrInt]

theorem vecNormSq_joinVec {p m : ℕ} (u : CVec p) (w : CVec m) :
    vecNormSq (joinVec u w) = vecNormSq u + vecNormSq w := by
  unfold vecNormSq
  rw [finSum_split_add p]
  simp only [joinVec_inlPort, joinVec_inrInt]

@[simp]
theorem vecDot_zero_right {n : ℕ} (u : CVec n) : vecDot u (fun _ => 0) = 0 := by
  unfold vecDot
  simp only [mul_zero]
  exact finSum_zero

@[simp]
theorem vecDot_zero_left {n : ℕ} (v : CVec n) : vecDot (fun _ => 0) v = 0 := by
  unfold vecDot
  simp only [conj_zero, zero_mul]
  exact finSum_zero

@[simp]
theorem vecNormSq_zero (n : ℕ) : vecNormSq (fun _ : Fin n => (0 : RatComplex)) = 0 := by
  unfold vecNormSq
  simp only [normSq_zero]
  exact finSum_zero

theorem matVec_sub {n : ℕ} (A B : CMat n) (v : CVec n) :
    matVec (A - B) v = fun i => matVec A v i - matVec B v i := by
  rw [sub_eq_add_neg, matVec_add, matVec_neg]
  funext i
  exact (sub_eq_add_neg _ _).symm

@[simp]
theorem matVec_zero_right {n : ℕ} (A : CMat n) : matVec A (fun _ => 0) = fun _ => 0 := by
  funext i
  unfold matVec
  simp only [mul_zero]
  exact finSum_zero

/-- Rectangular `rows × cols` matrix over `RatComplex`. -/
structure CBlock (rows cols : ℕ) where
  toFun : Fin rows → Fin cols → RatComplex

namespace CBlock

instance (r c : ℕ) : CoeFun (CBlock r c) (fun _ => Fin r → Fin c → RatComplex) where
  coe := CBlock.toFun

@[simp] theorem toFun_eq_coe {r c : ℕ} (B : CBlock r c) : B.toFun = B := rfl
@[simp] theorem mk_apply {r c : ℕ} (f : Fin r → Fin c → RatComplex) (i : Fin r) (j : Fin c) :
    (CBlock.mk f) i j = f i j := rfl

@[ext]
theorem ext {r c : ℕ} {A B : CBlock r c} (h : ∀ i j, A i j = B i j) : A = B := by
  cases A; cases B; simp only [mk.injEq]; funext i j; exact h i j

instance (r c : ℕ) : Zero (CBlock r c) := ⟨⟨fun _ _ => 0⟩⟩
instance (r c : ℕ) : Add (CBlock r c) := ⟨fun A B => ⟨fun i j => A i j + B i j⟩⟩
instance (r c : ℕ) : Neg (CBlock r c) := ⟨fun A => ⟨fun i j => -A i j⟩⟩
instance (r c : ℕ) : Sub (CBlock r c) := ⟨fun A B => ⟨fun i j => A i j - B i j⟩⟩

@[simp] theorem zero_apply {r c : ℕ} (i : Fin r) (j : Fin c) : (0 : CBlock r c) i j = 0 := rfl
@[simp] theorem neg_apply {r c : ℕ} (A : CBlock r c) (i : Fin r) (j : Fin c) :
    (-A) i j = -A i j := rfl

end CBlock

/-- Rectangular matrix–vector action `(B v)_i = ∑_{j : Fin c} B_{i, j} v_j`. -/
def blockVec {r c : ℕ} (B : CBlock r c) (v : CVec c) : CVec r :=
  fun i => finSum fun j => B i j * v j

/-- Rectangular matrix multiplication `(A · B)_{i, k} = ∑_{j : Fin b} A_{i, j} B_{j, k}`. -/
def blockMul {a b c : ℕ} (A : CBlock a b) (B : CBlock b c) : CBlock a c :=
  CBlock.mk fun i k => finSum fun j => A i j * B j k

/-- Conjugate transpose `B† : CBlock c r` of `B : CBlock r c`. -/
def blockDag {r c : ℕ} (B : CBlock r c) : CBlock c r :=
  CBlock.mk fun j i => (B i j).conj

/-- View a square `CMat n` as `CBlock n n`. -/
def cmatToBlock {n : ℕ} (M : CMat n) : CBlock n n :=
  CBlock.mk M.toFun

/-- View a square `CBlock n n` as `CMat n`. -/
def blockToCMat {n : ℕ} (B : CBlock n n) : CMat n :=
  CMat.mk B.toFun

@[simp]
theorem blockVec_zero_right {r c : ℕ} (B : CBlock r c) :
    blockVec B (fun _ => 0) = fun _ => 0 := by
  funext i
  unfold blockVec
  simp only [mul_zero]
  exact finSum_zero

theorem blockVec_neg {r c : ℕ} (B : CBlock r c) (v : CVec c) :
    blockVec (-B) v = fun i => -blockVec B v i := by
  funext i
  unfold blockVec
  simp only [CBlock.neg_apply, neg_mul, finSum_neg]

theorem blockVec_blockMul {a b c : ℕ} (A : CBlock a b) (B : CBlock b c) (v : CVec c) :
    blockVec (blockMul A B) v = blockVec A (blockVec B v) := by
  funext i
  unfold blockVec blockMul
  have h1 : (fun k : Fin b => A i k * finSum (fun j => B k j * v j)) =
      (fun k : Fin b => finSum (fun j => A i k * (B k j * v j))) := by
    funext k
    exact (finSum_mul_left (A i k) (fun j => B k j * v j)).symm
  have h2 : (fun j : Fin c => finSum (fun k => A i k * B k j) * v j) =
      (fun j : Fin c => finSum (fun k => A i k * (B k j * v j))) := by
    funext j
    rw [← finSum_mul_right]
    apply finSum_congr
    intro k
    exact mul_assoc (A i k) (B k j) (v j)
  rw [h2, h1, finSum_comm]

/-- Assemble a `(p + m) × (p + m)` square matrix from four blocks `(A_pp, A_pI, A_Ip, A_II)`. -/
def CMat.ofFourBlocks {p m : ℕ}
    (A_pp : CMat p) (A_pI : CBlock p m) (A_Ip : CBlock m p) (A_II : CMat m) : CMat (p + m) :=
  CMat.mk fun r c =>
    if hr : r.val < p then
      if hc : c.val < p then
        A_pp ⟨r.val, hr⟩ ⟨c.val, hc⟩
      else
        A_pI ⟨r.val, hr⟩ ⟨c.val - p, by have := c.isLt; omega⟩
    else
      if hc : c.val < p then
        A_Ip ⟨r.val - p, by have := r.isLt; omega⟩ ⟨c.val, hc⟩
      else
        A_II ⟨r.val - p, by have := r.isLt; omega⟩ ⟨c.val - p, by have := c.isLt; omega⟩

@[simp]
theorem ofFourBlocks_inl_inl {p m : ℕ}
    (A_pp : CMat p) (A_pI : CBlock p m) (A_Ip : CBlock m p) (A_II : CMat m) (i j : Fin p) :
    CMat.ofFourBlocks A_pp A_pI A_Ip A_II (inlPort i) (inlPort j) = A_pp i j := by
  unfold CMat.ofFourBlocks inlPort
  simp [i.isLt, j.isLt]

@[simp]
theorem ofFourBlocks_inl_inr {p m : ℕ}
    (A_pp : CMat p) (A_pI : CBlock p m) (A_Ip : CBlock m p) (A_II : CMat m)
    (i : Fin p) (l : Fin m) :
    CMat.ofFourBlocks A_pp A_pI A_Ip A_II (inlPort i) (inrInt l) = A_pI i l := by
  unfold CMat.ofFourBlocks inlPort inrInt
  have hnl : ¬ (p + l.val < p) := by omega
  simp [i.isLt, hnl]

@[simp]
theorem ofFourBlocks_inr_inl {p m : ℕ}
    (A_pp : CMat p) (A_pI : CBlock p m) (A_Ip : CBlock m p) (A_II : CMat m)
    (k : Fin m) (j : Fin p) :
    CMat.ofFourBlocks A_pp A_pI A_Ip A_II (inrInt k) (inlPort j) = A_Ip k j := by
  unfold CMat.ofFourBlocks inlPort inrInt
  have hnk : ¬ (p + k.val < p) := by omega
  simp [hnk, j.isLt]

@[simp]
theorem ofFourBlocks_inr_inr {p m : ℕ}
    (A_pp : CMat p) (A_pI : CBlock p m) (A_Ip : CBlock m p) (A_II : CMat m) (k l : Fin m) :
    CMat.ofFourBlocks A_pp A_pI A_Ip A_II (inrInt k) (inrInt l) = A_II k l := by
  unfold CMat.ofFourBlocks inrInt
  have hnk : ¬ (p + k.val < p) := by omega
  have hnl : ¬ (p + l.val < p) := by omega
  simp [hnk, hnl]

theorem matVec_ofFourBlocks {p m : ℕ}
    (A_pp : CMat p) (A_pI : CBlock p m) (A_Ip : CBlock m p) (A_II : CMat m)
    (u : CVec p) (w : CVec m) :
    matVec (CMat.ofFourBlocks A_pp A_pI A_Ip A_II) (joinVec u w) =
      joinVec (fun i => matVec A_pp u i + blockVec A_pI w i)
              (fun k => blockVec A_Ip u k + matVec A_II w k) := by
  rw [← joinVec_proj (matVec (CMat.ofFourBlocks A_pp A_pI A_Ip A_II) (joinVec u w))]
  congr 1
  · funext i
    unfold projPort matVec blockVec
    rw [finSum_split_add p]
    simp only [ofFourBlocks_inl_inl, ofFourBlocks_inl_inr, joinVec_inlPort, joinVec_inrInt]
  · funext k
    unfold projInt matVec blockVec
    rw [finSum_split_add p]
    simp only [ofFourBlocks_inr_inl, ofFourBlocks_inr_inr, joinVec_inlPort, joinVec_inrInt]

theorem one_sub_ofFourBlocks {p m : ℕ}
    (K_pp : CMat p) (K_pI : CBlock p m) (K_Ip : CBlock m p) (K_II : CMat m) :
    (1 : CMat (p + m)) - CMat.ofFourBlocks K_pp K_pI K_Ip K_II =
      CMat.ofFourBlocks (1 - K_pp) (-K_pI) (-K_Ip) (1 - K_II) := by
  apply CMat.ext
  intro r c
  simp only [CMat.sub_apply, CMat.one_apply, CMat.ofFourBlocks, CMat.mk_apply]
  by_cases hr : r.val < p <;> by_cases hc : c.val < p
  · simp only [hr, hc, ↓reduceDIte]
    congr 1
    by_cases hrc : r = c
    · subst hrc; simp
    · have hne : (⟨r.val, hr⟩ : Fin p) ≠ ⟨c.val, hc⟩ := by
        intro h
        have hv : r.val = c.val := Fin.mk.inj h
        exact hrc (Fin.ext hv)
      simp [hrc, hne]
  · have hrc : r ≠ c := fun h => hc (h ▸ hr)
    simp only [hr, hc, hrc, ↓reduceDIte, ↓reduceIte, CBlock.neg_apply, zero_sub]
  · have hrc : r ≠ c := fun h => hr (h.symm ▸ hc)
    simp only [hr, hc, hrc, ↓reduceDIte, ↓reduceIte, CBlock.neg_apply, zero_sub]
  · simp only [hr, hc, ↓reduceDIte]
    congr 1
    by_cases hrc : r = c
    · subst hrc; simp
    · have hne : (⟨r.val - p, by have := r.isLt; omega⟩ : Fin m) ≠
          ⟨c.val - p, by have := c.isLt; omega⟩ := by
        intro h
        have hv : r.val - p = c.val - p := congrArg Fin.val h
        exact hrc (Fin.ext (by omega))
      simp [hrc, hne]

/-! ### 3. Open-Port Feedback Network (`OpenPortNet`) & Three Holographic Equivalence Theorems -/

/-- Open-port linear/Kirchhoff feedback network with `p` external boundary ports `∂` and `m`
internal loop nodes `I` (allowing arbitrary cycle rank `β₁ ≥ 1`). -/
structure OpenPortNet (p m : ℕ) where
  /-- Direct boundary-to-boundary coupling `∂ ← ∂`. -/
  K_pp : CMat p
  /-- Internal-to-boundary readout block `∂ ← I`. -/
  K_pI : CBlock p m
  /-- Boundary-to-internal injection block `I ← ∂`. -/
  K_Ip : CBlock m p
  /-- Internal feedback loop block `I ← I` (`β₁ ≥ 1` cycles). -/
  K_II : CMat m

/-- Full `(p + m) × (p + m)` coupling matrix `K_full` of an `OpenPortNet`. -/
def OpenPortNet.fullMat {p m : ℕ} (N : OpenPortNet p m) : CMat (p + m) :=
  CMat.ofFourBlocks N.K_pp N.K_pI N.K_Ip N.K_II

/-- **Schur-Eliminated Boundary Effective Operator (`effBoundaryOp`)**:
`H_eff(∂) = K_∂∂ + K_∂I · schurInv(1 - K_II) · K_I∂ : CMat p`, packing all infinite internal
loop walks `∑_{k ≥ 0} K_II^k` into an exact `O(m³)` boundary operator. -/
def OpenPortNet.effBoundaryOp {p m : ℕ} (N : OpenPortNet p m) : CMat p :=
  N.K_pp + blockToCMat (blockMul N.K_pI (blockMul (cmatToBlock (schurInv (1 - N.K_II))) N.K_Ip))

theorem matVec_effBoundaryOp {p m : ℕ} (N : OpenPortNet p m) (x_p : CVec p) :
    matVec N.effBoundaryOp x_p =
      fun i =>
        matVec N.K_pp x_p i +
          blockVec N.K_pI
            (matVec (schurInv (1 - N.K_II)) (blockVec N.K_Ip x_p)) i := by
  unfold OpenPortNet.effBoundaryOp
  rw [matVec_add]
  funext i
  congr 1
  change
    blockVec
      (blockMul N.K_pI
        (blockMul (cmatToBlock (schurInv (1 - N.K_II))) N.K_Ip))
      x_p i = _
  rw [blockVec_blockMul, blockVec_blockMul]
  rfl

/-- **Theorem A (`openPort_transfer_holographic` — Input–Output Transfer Equivalence)**:
Whenever `IsStrictlyAccretive (1 - N.K_II)`, for every boundary input `x_p : CVec p`:
1. `x_I = schurInv (1 - N.K_II) · (K_Ip x_p)` solves `(1 - K_II) x_I = K_Ip x_p`;
2. `x_I` is the *unique* internal loop equilibrium;
3. The boundary output `K_pp x_p + K_pI x_I` equals `matVec N.effBoundaryOp x_p` identically. -/
theorem openPort_transfer_holographic {p m : ℕ} (N : OpenPortNet p m)
    (hII : IsStrictlyAccretive (1 - N.K_II)) (x_p : CVec p) :
    let x_I := matVec (schurInv (1 - N.K_II)) (blockVec N.K_Ip x_p)
    matVec (1 - N.K_II) x_I = blockVec N.K_Ip x_p ∧
      (∀ z : CVec m, matVec (1 - N.K_II) z = blockVec N.K_Ip x_p → z = x_I) ∧
      (fun i => matVec N.K_pp x_p i + blockVec N.K_pI x_I i) =
        matVec N.effBoundaryOp x_p := by
  dsimp only
  set x_I := matVec (schurInv (1 - N.K_II)) (blockVec N.K_Ip x_p)
  refine ⟨?_, ?_, (matVec_effBoundaryOp N x_p).symm⟩
  · dsimp only [x_I]
    rw [← matVec_mul, mul_schurInv hII, matVec_one]
  · intro z hz
    calc
      z = matVec 1 z := (matVec_one z).symm
      _ = matVec (schurInv (1 - N.K_II) * (1 - N.K_II)) z := by rw [schurInv_mul hII]
      _ = matVec (schurInv (1 - N.K_II)) (matVec (1 - N.K_II) z) := matVec_mul _ _ z
      _ = x_I := by rw [hz]

/-- Master Schur-Lift Identity: lifting `x_p` with internal equilibrium `x_I` annihilates the
internal residual of `1 - N.fullMat` and
projects the boundary residual onto `1 - N.effBoundaryOp`. -/
theorem matVec_one_sub_fullMat_lift {p m : ℕ} (N : OpenPortNet p m)
    (hII : IsStrictlyAccretive (1 - N.K_II)) (x_p : CVec p) :
    let x_I := matVec (schurInv (1 - N.K_II)) (blockVec N.K_Ip x_p)
    matVec (1 - N.fullMat) (joinVec x_p x_I) =
      joinVec (matVec (1 - N.effBoundaryOp) x_p) (fun _ => 0) := by
  dsimp only
  set x_I := matVec (schurInv (1 - N.K_II)) (blockVec N.K_Ip x_p)
  have hsol := (openPort_transfer_holographic N hII x_p).1
  unfold OpenPortNet.fullMat
  rw [one_sub_ofFourBlocks, matVec_ofFourBlocks]
  congr 1
  · funext i
    rw [matVec_sub, matVec_sub, matVec_one, blockVec_neg, matVec_effBoundaryOp]
    dsimp only
    ring
  · funext k
    rw [blockVec_neg, hsol]
    exact neg_add_cancel _

/-- **Theorem B (`isStrictlyAccretive_subblocks_of_full` — Accretivity Inheritance)**:
Whenever the global system `1 - N.fullMat` is strictly accretive, *both* the internal loop
resolvent `1 - N.K_II` and the boundary effective resolvent `1 - N.effBoundaryOp` are strictly
accretive! -/
theorem isStrictlyAccretive_subblocks_of_full {p m : ℕ} {N : OpenPortNet p m}
    (hFull : IsStrictlyAccretive (1 - N.fullMat)) :
    IsStrictlyAccretive (1 - N.K_II) ∧
      IsStrictlyAccretive (1 - N.effBoundaryOp) := by
  have hII : IsStrictlyAccretive (1 - N.K_II) := by
    intro w
    let v : CVec (p + m) := joinVec (fun _ => 0) w
    have hnorm : vecNormSq v = vecNormSq w := by
      dsimp only [v]
      rw [vecNormSq_joinVec, vecNormSq_zero, zero_add]
    have hact : matVec (1 - N.fullMat) v =
        joinVec (fun i => -blockVec N.K_pI w i) (matVec (1 - N.K_II) w) := by
      dsimp only [v]
      unfold OpenPortNet.fullMat
      rw [one_sub_ofFourBlocks, matVec_ofFourBlocks, matVec_zero_right,
          blockVec_zero_right, blockVec_neg]
      congr 1 <;> funext idx <;> simp
    have hdot : vecDot v (matVec (1 - N.fullMat) v) = vecDot w (matVec (1 - N.K_II) w) := by
      rw [hact]
      dsimp only [v]
      rw [vecDot_joinVec, vecDot_zero_left, zero_add]
    have hacc := hFull v
    rwa [hnorm, hdot] at hacc
  refine ⟨hII, ?_⟩
  intro x_p
  let x_I := matVec (schurInv (1 - N.K_II)) (blockVec N.K_Ip x_p)
  let v : CVec (p + m) := joinVec x_p x_I
  have hnorm_le : vecNormSq x_p ≤ vecNormSq v := by
    dsimp only [v]
    rw [vecNormSq_joinVec]
    linarith [vecNormSq_nonneg x_I]
  have hdot : vecDot v (matVec (1 - N.fullMat) v) =
      vecDot x_p (matVec (1 - N.effBoundaryOp) x_p) := by
    dsimp only [v]
    rw [matVec_one_sub_fullMat_lift N hII x_p, vecDot_joinVec, vecDot_zero_right, add_zero]
  have hacc := hFull v
  rw [hdot] at hacc
  exact le_trans hnorm_le hacc

/-- Standard basis vector `e_j` on `Fin n`. -/
def basisCVec {n : ℕ} (j : Fin n) : CVec n :=
  fun k => if k = j then 1 else 0

private theorem matVec_basisCVec {n : ℕ} (A : CMat n) (i j : Fin n) :
    matVec A (basisCVec j) i = A i j := by
  unfold matVec basisCVec
  have h : (fun k : Fin n => A i k * (if k = j then 1 else 0)) =
      (fun k : Fin n => if k = j then A i k else 0) := by
    funext k
    split <;> simp
  rw [h, finSum_ite_eq]

private theorem joinVec_basisCVec_zero {p m : ℕ} (j : Fin p) :
    joinVec (basisCVec j) (fun _ : Fin m => (0 : RatComplex)) = basisCVec (inlPort j) := by
  funext idx
  unfold joinVec basisCVec inlPort
  split
  · next h =>
    by_cases hjeq : (⟨idx.val, h⟩ : Fin p) = j
    · have hval : idx.val = j.val := congrArg Fin.val hjeq
      have hidx : idx = ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right p m)⟩ :=
        Fin.ext hval
      simp [hidx]
    · have hidx : idx ≠ ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right p m)⟩ := by
        intro heq
        have hval : idx.val = j.val := congrArg Fin.val heq
        exact hjeq (Fin.ext hval)
      simp [hjeq, hidx]
  · next hnot =>
    have hidx : idx ≠ ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right p m)⟩ := by
      intro heq
      have hv : idx.val = j.val := congrArg Fin.val heq
      exact hnot (hv ▸ j.isLt)
    simp [hidx]

/-- **Theorem C (`global_schurInv_topLeft_eq_effBoundary_schurInv` — Exact Boundary Resolvent)**:
Whenever `IsStrictlyAccretive (1 - N.fullMat)`:
1. Solving `(1 - K_full) v = (b_p, 0)` globally via `(p + m) × (p + m)` `schurInv` and projecting
   onto `∂` yields `matVec (schurInv (1 - N.effBoundaryOp)) b_p` identically;
2. The top-left `p × p` block of `schurInv (1 - N.fullMat)` equals `schurInv (1 - N.effBoundaryOp)`
   entry-by-entry with zero error. -/
theorem global_schurInv_topLeft_eq_effBoundary_schurInv {p m : ℕ} {N : OpenPortNet p m}
    (hFull : IsStrictlyAccretive (1 - N.fullMat)) :
    (∀ b_p : CVec p,
      projPort (matVec (schurInv (1 - N.fullMat)) (joinVec b_p (fun _ => 0))) =
        matVec (schurInv (1 - N.effBoundaryOp)) b_p) ∧
    (∀ i j : Fin p,
      schurInv (1 - N.fullMat) (inlPort i) (inlPort j) =
        schurInv (1 - N.effBoundaryOp) i j) := by
  obtain ⟨hII, hEff⟩ := isStrictlyAccretive_subblocks_of_full hFull
  have hvec : ∀ b_p : CVec p,
      projPort (matVec (schurInv (1 - N.fullMat)) (joinVec b_p (fun _ => 0))) =
        matVec (schurInv (1 - N.effBoundaryOp)) b_p := by
    intro b_p
    let x_p := matVec (schurInv (1 - N.effBoundaryOp)) b_p
    let x_I := matVec (schurInv (1 - N.K_II)) (blockVec N.K_Ip x_p)
    have hbp : matVec (1 - N.effBoundaryOp) x_p = b_p := by
      dsimp only [x_p]
      rw [← matVec_mul, mul_schurInv hEff, matVec_one]
    have hlift := matVec_one_sub_fullMat_lift N hII x_p
    dsimp only at hlift
    rw [hbp] at hlift
    have hsolve : joinVec x_p x_I =
        matVec (schurInv (1 - N.fullMat)) (joinVec b_p (fun _ => 0)) := by
      calc
        joinVec x_p x_I = matVec 1 (joinVec x_p x_I) := (matVec_one _).symm
        _ = matVec (schurInv (1 - N.fullMat) * (1 - N.fullMat)) (joinVec x_p x_I) := by
              rw [schurInv_mul hFull]
        _ = matVec (schurInv (1 - N.fullMat)) (matVec (1 - N.fullMat) (joinVec x_p x_I)) :=
              matVec_mul _ _ _
        _ = matVec (schurInv (1 - N.fullMat)) (joinVec b_p (fun _ => 0)) := by rw [hlift]
    have hproj := congrArg projPort hsolve
    rw [projPort_joinVec] at hproj
    exact hproj.symm
  refine ⟨hvec, ?_⟩
  intro i j
  have hj := congrFun (hvec (basisCVec j)) i
  unfold projPort at hj
  rw [joinVec_basisCVec_zero, matVec_basisCVec, matVec_basisCVec] at hj
  exact hj

/-- Turnkey skew-Hermitian sufficiency: if `K† = -K`, then `1 - K` is strictly accretive. -/
theorem isStrictlyAccretive_one_sub_of_skew {n : ℕ} {K : CMat n} (hK : IsSkewHermitian K) :
    IsStrictlyAccretive (1 - K) := by
  have hneg : IsSkewHermitian (-K) := by
    unfold IsSkewHermitian at hK ⊢
    rw [matDag_neg, hK, neg_neg]
  rw [sub_eq_add_neg]
  exact isStrictlyAccretive_one_add_of_skew hneg

/-! ### 4. Unconditional Rational Bridge to `BipartiteNet` (`biCycleForm`) -/

private theorem ofRat_one_eq : ofRat 1 = 1 := by
  have h := conj_mul_self (1 : RatComplex)
  rwa [conj_one, one_mul, normSq_one] at h

private theorem ofRat_zero_eq : ofRat 0 = 0 := by
  have h := ofRat_add 0 0
  rw [zero_add] at h
  calc
    ofRat 0 = ofRat 0 + 0 := (add_zero _).symm
    _ = ofRat 0 + (ofRat 0 - ofRat 0) := by rw [sub_self]
    _ = (ofRat 0 + ofRat 0) - ofRat 0 := (add_sub_assoc _ _ _).symm
    _ = ofRat 0 - ofRat 0 := by rw [← h]
    _ = 0 := sub_self _

/-- Exact scalar real-part extraction `(ofRat q * z).re = q * z.re` proved via Cauchy's additive
equation on `ℚ →+ ℚ` using only `SchurInverse`-exported `RatComplex` lemmas. -/
theorem re_ofRat_mul (q : ℚ) (z : RatComplex) :
    (ofRat q * z).re = q * z.re := by
  let φ₁ : ℚ →+ ℚ :=
    { toFun := fun r => (ofRat r * z).re
      map_zero' := by rw [ofRat_zero_eq, zero_mul, zero_re]
      map_add' := fun a b => by rw [ofRat_add, add_mul, add_re] }
  let φ₂ : ℚ →+ ℚ :=
    { toFun := fun r => r * z.re
      map_zero' := zero_mul z.re
      map_add' := fun a b => add_mul a b z.re }
  have h1 : φ₁ 1 = φ₂ 1 := by
    change (ofRat 1 * z).re = 1 * z.re
    rw [ofRat_one_eq, one_mul, one_mul]
  have hd_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hrat : q.den • q = q.num • (1 : ℚ) := by
    rw [nsmul_eq_mul, zsmul_eq_mul, mul_one]
    conv_lhs => arg 2; rw [← Rat.num_div_den q]
    exact mul_div_cancel₀ _ hd_ne
  have hsmul : q.den • φ₁ q = q.den • φ₂ q := by
    calc
      q.den • φ₁ q = φ₁ (q.den • q) := (map_nsmul φ₁ q.den q).symm
      _ = φ₁ (q.num • (1 : ℚ)) := by rw [hrat]
      _ = q.num • φ₁ 1 := map_zsmul φ₁ q.num 1
      _ = q.num • φ₂ 1 := by rw [h1]
      _ = φ₂ (q.num • (1 : ℚ)) := (map_zsmul φ₂ q.num 1).symm
      _ = φ₂ (q.den • q) := by rw [← hrat]
      _ = q.den • φ₂ q := map_nsmul φ₂ q.den q
  rw [nsmul_eq_mul, nsmul_eq_mul] at hsmul
  exact mul_left_cancel₀ hd_ne hsmul

theorem re_mul_ofRat (z : RatComplex) (q : ℚ) :
    (z * ofRat q).re = z.re * q := by
  rw [mul_comm z (ofRat q), re_ofRat_mul, mul_comm]

/-- Embed a `ℕ → ℚ` signal into `CVec n` (`im = 0`). -/
def ofRatVec {n : ℕ} (u : ℕ → ℚ) : CVec n :=
  fun i => ofRat (u i.val)

/-- Construct a purely rational `OpenPortNet p m` directly from `ℚ`-valued coupling tables. -/
def ofRatOpenPortNet {p m : ℕ}
    (K_pp : ℕ → ℕ → ℚ) (K_pI : ℕ → ℕ → ℚ)
    (K_Ip : ℕ → ℕ → ℚ) (K_II : ℕ → ℕ → ℚ) : OpenPortNet p m where
  K_pp := CMat.mk fun i j => ofRat (K_pp i.val j.val)
  K_pI := CBlock.mk fun i k => ofRat (K_pI i.val k.val)
  K_Ip := CBlock.mk fun k j => ofRat (K_Ip k.val j.val)
  K_II := CMat.mk fun k l => ofRat (K_II k.val l.val)

/-- Extract the total `ℕ → ℕ → ℚ` real-part weight table from any `M : CMat p`. -/
def cmatReTable {p : ℕ} (M : CMat p) (i j : ℕ) : ℚ :=
  if h : i < p ∧ j < p then (M ⟨i, h.1⟩ ⟨j, h.2⟩).re else 0

/-- Unconditional quadratic/bilinear readout bridge for *any* `M : CMat p`:
`(vecDot (ofRatVec u) (matVec M (ofRatVec v))).re = biCycleForm p p (cmatReTable M) u v`. -/
theorem re_vecDot_ofRatVec_eq_biCycleForm {p : ℕ} (M : CMat p) (u v : ℕ → ℚ) :
    (vecDot (ofRatVec u) (matVec M (ofRatVec v))).re =
      biCycleForm p p (cmatReTable M) u v := by
  unfold vecDot matVec ofRatVec biCycleForm
  rw [finSum_re]
  have hstep : finSum (fun i : Fin p =>
      ((ofRat (u i.val)).conj * finSum (fun j : Fin p => M i j * ofRat (v j.val))).re) =
      finSum (fun i : Fin p =>
        finSum (fun j : Fin p => cmatReTable M i.val j.val * u i.val * v j.val)) := by
    apply finSum_congr
    intro i
    rw [conj_ofRat, re_ofRat_mul, finSum_re]
    have hinner : finSum (fun j : Fin p => (M i j * ofRat (v j.val)).re) =
        finSum (fun j : Fin p => (M i j).re * v j.val) :=
      finSum_congr fun j => re_mul_ofRat (M i j) (v j.val)
    rw [hinner, ← finSum_mul_left]
    apply finSum_congr
    intro j
    unfold cmatReTable
    have hij : i.val < p ∧ j.val < p := ⟨i.isLt, j.isLt⟩
    simp only [hij, and_self, ↓reduceDIte, Fin.eta]
    ring
  rw [hstep]
  have houter : finSum (fun i : Fin p =>
      finSum (fun j : Fin p => cmatReTable M i.val j.val * u i.val * v j.val)) =
      finSum (fun i : Fin p =>
        CubicalPrim.sumRange p (fun j => cmatReTable M i.val j * u i.val * v j)) :=
    finSum_congr fun i =>
      finSum_eq_sumRange (fun j => cmatReTable M i.val j * u i.val * v j)
  rw [houter]
  exact finSum_eq_sumRange (fun i =>
    CubicalPrim.sumRange p (fun j => cmatReTable M i j * u i * v j))

/-- **Holographic Schur–Bipartite Bridge (`effBoundary_rat_bilinear_eq_biCycleForm`)**:
For *every* `N : OpenPortNet p m` and rational port signals `u, v : ℕ → ℚ`, the boundary effective
inner product `(vecDot (ofRatVec u) (matVec N.effBoundaryOp (ofRatVec v))).re` equals
`biCycleForm p p (cmatReTable N.effBoundaryOp) u v` identically. -/
theorem effBoundary_rat_bilinear_eq_biCycleForm {p m : ℕ} (N : OpenPortNet p m) (u v : ℕ → ℚ) :
    (vecDot (ofRatVec u) (matVec N.effBoundaryOp (ofRatVec v))).re =
      biCycleForm p p (cmatReTable N.effBoundaryOp) u v :=
  re_vecDot_ofRatVec_eq_biCycleForm N.effBoundaryOp u v

/-! ### 5. Compile-Time Kernel Sanity Witnesses (`p = 2` Ports, `m = 3` `β₁ = 1` Loop) -/

/-- Concrete skew-symmetric `OpenPortNet 2 3` whose internal `3 × 3` block `K_II` is a non-trivial
directed 3-cycle (`0 ↔ 1 ↔ 2 ↔ 0`, `β₁ = 1`), guaranteeing `1 - fullMat` is strictly accretive. -/
def demoCyclicOpenNet : OpenPortNet 2 3 :=
  ofRatOpenPortNet
    -- `K_pp` (`2 × 2` skew-symmetric)
    (fun i j => if i = 0 ∧ j = 1 then 1 / 2 else if i = 1 ∧ j = 0 then -1 / 2 else 0)
    -- `K_pI` (`2 × 3` readout)
    (fun i k => if i = 0 ∧ k = 0 then 1 else if i = 1 ∧ k = 2 then -1 else 0)
    -- `K_Ip = -K_pIᵀ` (`3 × 2` injection)
    (fun k j => if k = 0 ∧ j = 0 then -1 else if k = 2 ∧ j = 1 then 1 else 0)
    -- `K_II` (`3 × 3` directed 3-cycle, `β₁ = 1`)
    (fun k l =>
      if k = 0 ∧ l = 1 then 1 else if k = 1 ∧ l = 0 then -1
      else if k = 1 ∧ l = 2 then 1 else if k = 2 ∧ l = 1 then -1
      else if k = 2 ∧ l = 0 then 1 else if k = 0 ∧ l = 2 then -1
      else 0)

private theorem ofRat_neg_eq (q : ℚ) : ofRat (-q) = -ofRat q := by
  apply eq_neg_of_add_eq_zero_left
  rw [← ofRat_add, neg_add_cancel, ofRat_zero_eq]

/-- General skew-Hermitian criterion for purely rational `ofRatOpenPortNet`. -/
theorem isSkewHermitian_ofRatOpenPortNet {p m : ℕ}
    (K_pp K_pI K_Ip K_II : ℕ → ℕ → ℚ)
    (hpp : ∀ i < p, ∀ j < p, K_pp j i = -K_pp i j)
    (hII : ∀ k < m, ∀ l < m, K_II l k = -K_II k l)
    (hcross : ∀ i < p, ∀ k < m, K_Ip k i = -K_pI i k) :
    IsSkewHermitian (ofRatOpenPortNet (p := p) (m := m) K_pp K_pI K_Ip K_II).fullMat := by
  apply CMat.ext
  intro r c
  simp only [matDag, CMat.neg_apply, OpenPortNet.fullMat, ofRatOpenPortNet,
    CMat.ofFourBlocks, CMat.mk_apply]
  by_cases hr : r.val < p <;> by_cases hc : c.val < p
  · simp only [hr, hc, ↓reduceDIte, conj_ofRat]
    rw [hpp r.val hr c.val hc, ofRat_neg_eq]
  · simp only [hr, hc, ↓reduceDIte, conj_ofRat]
    rw [hcross r.val hr (c.val - p) (by have := c.isLt; omega), ofRat_neg_eq]
  · have hrc : K_pI c.val (r.val - p) = -K_Ip (r.val - p) c.val := by
      linarith [hcross c.val hc (r.val - p) (by have := r.isLt; omega)]
    simp only [hr, hc, ↓reduceDIte, conj_ofRat]
    rw [hrc, ofRat_neg_eq]
  · simp only [hr, hc, ↓reduceDIte, conj_ofRat]
    rw [hII (r.val - p) (by have := r.isLt; omega) (c.val - p) (by have := c.isLt; omega),
      ofRat_neg_eq]

theorem isSkewHermitian_demoCyclicOpenNet : IsSkewHermitian demoCyclicOpenNet.fullMat := by
  refine isSkewHermitian_ofRatOpenPortNet _ _ _ _ ?_ ?_ ?_
  · intro i hi j hj
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> norm_num
  · intro k hk l hl
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 by omega) with rfl | rfl | rfl <;> norm_num
  · intro i hi k hk
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> norm_num

theorem isStrictlyAccretive_demoCyclicOpenNet :
    IsStrictlyAccretive (1 - demoCyclicOpenNet.fullMat) :=
  isStrictlyAccretive_one_sub_of_skew isSkewHermitian_demoCyclicOpenNet

-- Kernel verification: `5 × 5` global `schurInv` top-left `2 × 2` block matches `2 × 2`
-- `schurInv (1 - effBoundaryOp)` entry-by-entry!
example :
    (∀ i j : Fin 2,
      schurInv (1 - demoCyclicOpenNet.fullMat) (inlPort i) (inlPort j) =
        schurInv (1 - demoCyclicOpenNet.effBoundaryOp) i j) :=
  (global_schurInv_topLeft_eq_effBoundary_schurInv isStrictlyAccretive_demoCyclicOpenNet).2

end Holant

end ConstructiveContinuum
