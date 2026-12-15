/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 你的名字, with AI assistance
-/
module

public import ConstructiveContinuum.Basic
public import ConstructiveContinuum.Axiom1_State
public import ConstructiveContinuum.Axiom2_Decomp
public import ConstructiveContinuum.Axiom3_Compact
public import ConstructiveContinuum.Axiom4_Cross

/-!
# The Constructive Continuum (离散乘性连续统)

本项目致力于通过纯离散、代数与拓扑紧化的方式，在不依赖选择公理的前提下，
从底层构造出连续统和复结构。

本文件是整个库的总入口模块，导出了所有的公理与核心构造。
-/

@[expose] public section
