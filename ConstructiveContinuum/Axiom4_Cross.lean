/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen, with AI assistance
-/
module

public import ConstructiveContinuum.Axiom2_Decomp

/-!
# 第四公理：构造性 dlog 与原生代数乘法
文件路径: ConstructiveContinuum/Axiom4_Cross.lean

定义离散双曲面积算子 S_p(t)，并通过交叉整数次幂碰撞，
在纯有理数域内原生激发出负号，实现复数乘法的离散涌现。
-/

@[expose] public section

-- 离散对数算子 S_p(t)：提取在特定素数 p 上的指数 (字长净值)
def S {B : ℕ} (t : CompactComponent B) (p : Primes) : ExpRing B :=
  t p

-- 交叉幂次碰撞的单点作用 (q 分量)
def cross_q_exp {B : ℕ} (q1 u1 q2 u2 : CompactComponent B) (p : Primes) : ExpRing B :=
  -- 对应公式: (q3)^2 = (q1^2)^S(q2) * (u1^2)^-S(u2)
  (S q2 p) * (q1 p) - (S u2 p) * (u1 p)

-- 交叉幂次碰撞的单点作用 (u 分量)
def cross_u_exp {B : ℕ} (q1 u1 q2 u2 : CompactComponent B) (p : Primes) : ExpRing B :=
  -- 对应公式: (u3)^2 = (q1^2)^S(u2) * (u1^2)^S(q2)
  (S u2 p) * (q1 p) + (S q2 p) * (u1 p)

-- 组装成完整的交叉乘法 ⊗
-- 注意：这里标记为 noncomputable 纯粹是因为 Mathlib 的 Finsupp.mapRange 底层依赖了经典判定。
noncomputable def crossMultiply {B : ℕ} (P1 P2 : QU_Coordinate B) : QU_Coordinate B :=
  { q := Finsupp.onFinset (P1.q.support ∪ P1.u.support ∪ P2.q.support ∪ P2.u.support)
           (cross_q_exp P1.q P1.u P2.q P2.u) (by sorry), -- 证明支撑集有限
    u := Finsupp.onFinset (P1.q.support ∪ P1.u.support ∪ P2.q.support ∪ P2.u.support)
           (cross_u_exp P1.q P1.u P2.q P2.u) (by sorry) }
