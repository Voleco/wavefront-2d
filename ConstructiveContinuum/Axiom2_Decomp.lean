/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen, with AI assistance
-/
module

public import ConstructiveContinuum.Axiom3_Compact

/-!
# 第二公理：正交对称分解与 [q, u] 坐标系
文件路径: ConstructiveContinuum/Axiom2_Decomp.lean

将任意状态唯一分解为对称投影 q（规模/模长）与反对称投影 u（偏度/相位）。
-/

@[expose] public section

-- 定义 [q, u] 坐标系
structure QU_Coordinate (B : ℕ) where
  q : CompactComponent B
  u : CompactComponent B
  deriving DecidableEq

-- 将 (x, w) 分解为 [q, u]
-- q = \sqrt{xw} (在加法表示下是 (x + w) / 2)
-- u = \sqrt{x/w} (在加法表示下是 (x - w) / 2)
-- 注意：这里标记为 noncomputable 纯粹是因为 Mathlib 的 Finsupp.mapRange 底层依赖了经典判定。
noncomputable def decompose {B : ℕ} (P : CompactState B) : QU_Coordinate B :=
  { q := exactSqrt (P.x + P.w),
    u := exactSqrt (P.x - P.w) }
