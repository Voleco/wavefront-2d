/-
Copyright (c) 2026 Jingwei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei, with AI assistance
-/
module

public import ConstructiveContinuum.Axiom1_State
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Defs

/-!
# 第三公理：拓扑紧化与奇数阶群
文件路径: ConstructiveContinuum/Axiom3_Compact.lean

引入有限预算 B 下的反周期边界条件，使底层的素数指数生活在奇数阶模环 Z_{2B+1} 中。
通过 B+1 次整数幂完美替代分数次幂（开平方）。
-/

@[expose] public section

-- 模 2B+1 的剩余类环
abbrev ExpRing (B : ℕ) := ZMod (2 * B + 1)

-- 紧化后的状态分量：素数指数生活在 Z_{2B+1} 中
abbrev CompactComponent (B : ℕ) := Primes →₀ ExpRing B

-- 紧化状态空间
structure CompactState (B : ℕ) where
  x : CompactComponent B
  w : CompactComponent B
  deriving DecidableEq


-- 核心代数奇迹：在 Z_{2B+1} 中的“精确开平方”算子
-- 注意：这里标记为 noncomputable 纯粹是因为 Mathlib 的 Finsupp.mapRange 底层依赖了经典判定。
-- 在数学本质上，这是一个完全有限且确定的代数算法。
noncomputable def exactSqrt {B : ℕ} (c : CompactComponent B) : CompactComponent B :=
  c.mapRange (fun x => (B + 1 : ExpRing B) * x) (mul_zero (B + 1 : ExpRing B))
