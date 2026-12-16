
# The Constructive Continuum (离散乘性连续统)

> **《离散乘性连续统与凯莱-克利福德环面构造纲领》**
>
> 本项目致力于通过纯离散、外代数与拓扑紧化的方式，在**数学本体论上不依赖选择公理（Axiom of Choice, AC）、不预设实数连续统与形式虚数单位 $i$** 的前提下，从素数生成网自底向上“生长”出连续统、复代数结构与精确幺正量子力学。这既是对黎曼（1854）离散流形纲领的现代实现，也为渐近谱理论（如 Strassen 谱）与无重整化物理计算提供了一套 **100% 算法可计算（`#eval` 与原生二进制可执行）** 的底层算术引擎。

---

## 🌟 核心理论 (Core Architecture)

传统解析数论与量子场论将平滑复平面 $\mathbb{C}$ 视为先验背景舞台，这种“先取连续极限、再做代数运算”的自顶向下范式不可避免地陷入 $0 \times \infty$ 奇点与紫外发散（平滑陷阱）。本项目反转运算次序，建立**“先保离散精确代数结构，最后取同步极限（Structure Before Limit）”**的四层架构：

1. **共享算力预算与原生双曲性 (`Core/`)**：在全体素数 $\mathbb{P}$ 生成的双分支自由阿贝尔群上施加共享凯莱字长预算 $L(x) + L(w) \le B$。无需预设非阿贝尔曲率，双曲坐标叶状结构（径向等积双曲线 $xw$ 与角向等比射线 $x/w$）及图论干涉天花板 $C(x,w) \le \min(L(x), L(w))$ 从资源竞争中自然涌现。
2. **离散凯莱-克利福德环面与无 $i$ 自旋 (`Torus/` & `Clifford/`)**：引入奇数阶模周期 $\mathbb{Z}_{2B+1}$（使开平方化为精确整数次幂 $x^{B+1}$，消除无理数与黎曼叶歧义）、原生辛对合 $J(x,w)=(w, x^{-1})$（$J^2 = \ominus \mathrm{Id}$）与有理凯莱旋子 $R_1(\tau)$，消除捏缩奇点并内生导出费米子 $4\pi$ 莫比乌斯自旋拓扑与**零浮点漂移的严格幺正演化**。
3. **素数基底有理对数与预极限域闭合 (`Valuation/`)**：利用素数显式构造性 $\mathbb{Z}$-基底（无需 Hamel 基与选择公理）及双曲鞋带行列式面积，定义孪生有理常数 $(\tilde{e}_B, \tilde{\pi}_B)$ 与有理离散对数 $\operatorname{DLog}_B : (\mathbb{Q}_{>0}, \times) \to (\mathbb{Q}, +)$。借助切比雪夫素数定理与 $q$-进赋值证明其在任意有限预算 $B$ 下**严格满射到 $\mathbb{Q}$**，在取极限之前即获得精确商域同构与**离散欧拉恒等式**。
4. **视界外代数通量与反重整化物理 (`Horizon/` & `Physics/`)**：在有限预算视界中通过多项式约分与离散裂项（Discrete Telescoping）代数消除反射奇点与圈图发散，导出奇 Zeta 值 $\zeta(3), \zeta(5)$ 的 $O(4^{-B})$ 严格有理夹逼界，并以跨视界高阶外代数楔积 $\Omega_M \in \bigwedge^{M+1}\mathbb{Z}^{M+1}$ 刻画有理数、代数数与超越数的**视界三分律**。

---

## ⚖️ 公理基石说明：计算纯净性现状与「纯 ZF（无 AC）」演进路线

本项目在逻辑基础与形式化工程上确立了明确的**近期铁律**与**远期公理重构目标**：

### 1. 我们的终极逻辑目标：`ZF`（经典排中律 `LEM`，但彻底剔除选择公理 `AC`）
在数学基础层面，本理论的目标公理系统是**不合选择公理的经典集合论/类型论（`ZF` / Classic Logic without Choice）**：
- **保留排中律（Law of Excluded Middle, $P \lor \neg P$）**：我们完全接受经典二值逻辑在命题真值判定上的清晰性；
- **拒绝选择公理（Axiom of Choice, AC）**：我们严格拒绝一切非构造性的无穷任意选择黑盒（如非构造性 Hamel 基、Zorn 引理黑盒、不可测集构造）。本框架中的所有基底（素数集 $\mathbb{P}$）、测度（有理哈尔赋值 $\mu_B$）与连续统逼近（二维有理戴德金分割）均由显式确定性算法给出。

### 2. 当前 Lean 4 工程现状：100% 算法可计算，但证明层暂借 `Mathlib4` 经典引理
在当前的 Lean 4 实现中，我们严格区分**「计算层（Data / `Type`）」**与**「证明层（Proof / `Prop`）」**：
- ✅ **计算层（已 100% 达成零妥协纯净性）**：核心库（`Core`、`Torus`、`Valuation`、`Clifford`、`Horizon`、`Physics`）中的所有数据类型、代数算子与物理演化函数**严禁使用 `noncomputable` 关键字，严禁导入 `Real` / `Complex` / `Float`**。所有算子均可直接通过 `#eval` 精确求值，或经由 Lean 编译器擦除证明项（Proof Erasure）后编译为原生 C + GMP 任意精度二进制程序。
- ⚠️ **证明层（当前仍存在隐式 `Classical.choice` 传递）**：如果你对当前库中的定理运行 `#print axioms`，仍会看到 `Classical.choice`。这**并非**因为我们的数学构造使用了选择公理，而是源于 Lean 4 标准库与 `Mathlib4` 的底层历史设计——在依赖类型论中，`Mathlib4` 未将排中律 `Classical.em` 设为独立原语，而是直接假设了更强的希尔伯特选择算子 `Classical.choice`，再通过 Diaconescu 定理由 `choice` 导出排中律。因此，只要在证明中调用了 `Mathlib4` 的基础数论或有限集（`Finset`）引理，其证明树就会被动染上 `Classical.choice`。

### 3. 社区共建倡议（Future Work：重造无 `AC` 的 `ZF` 基础轮子）
为了避免在项目初期陷入重写数万行初等代数与数论（如切比雪夫定理、$p$-进赋值）的工程泥潭，我们当前优先依托 `Mathlib4` 完成整套构造性数学与克利福德量子物理引擎的搭建。

**我们的长期开源愿景是与形式化数学社区携手，逐步推进底层去 `AC` 化重构：**
1. 以规范有序无重复列表（Canonical Sorted Lists）等纯构造性数据结构替换依赖经典商集的底层容器；
2. 将命题层的排中律（`LEM : ∀ P : Prop, P ∨ ¬P`）与类型层的选择算子（`Classical.choice`）在内核公理层面彻底解耦；
3. 最终将本仓库的全部定理迁移至纯粹的 **`ZF`（`propext` + `Quot.sound` + `LEM`，零 `Classical.choice`）** 基础轮子之上。欢迎对构造性数学与公理极小化感兴趣的社区伙伴共同参与！

---

## 🏗️ 仓库结构 (Repository Layout)

本项目采用核心形式化库、原生量子计算实验室、学术论文与可视化脚本相分离的现代化科研架构：

```text
wavefront-2d/
├── lakefile.toml                     -- Lake 工程配置（双库隔离 + qm-lab 原生二进制构建）
├── lean-toolchain                    -- Lean 4 版本锁定（v4.37.0-rc2，启用 module 系统）
├── ConstructiveContinuum.lean        -- 核心数学库根入口：汇总导出全部纯可计算模块（零 IO / 零 Float）
├── QuantumMain.lean                  -- CLI 可执行总入口：import 核心库与 QuantumDemos，导出 public def main
│
├── ConstructiveContinuum/            -- 【核心形式化数学与构造性物理库】
│   ├── Core/                         -- [第1层] 离散算力底座与共享预算几何
│   │   ├── PrimeVec.lean             -- 素数生成自由阿贝尔群（显式可计算支撑集）与正有理数求值
│   │   ├── WordMetric.lean           -- 凯莱字长度量 L(x)、离散间隙刚性 (L < 1 ↔ x = 1)
│   │   └── SharedBudget.lean         -- 共享预算滤过 V_B、配分扇区 Ω_B、Gromov 抵消因子 C(x,w) 与完美抵消定理
│   │
│   ├── Torus/                        -- [第2层] 离散克利福德环面与内生自旋
│   │   ├── OddModular.lean           -- Z_{2B+1} 奇数阶截断、无 2-挠精确整数开方 x^(B+1)、[q, u] 正交双射
│   │   ├── MobiusSpin.lean           -- 视界跨越 p^B · p ≡ p^(-B) 符号翻转与费米子 4π 双重遍历同调
│   │   └── SymplecticJ.lean          -- 无 i 辛对合 J(x,w)=(w,x⁻¹)、J² = ⊖Id、预算均分扇区 σ=1/2 唯一不变性
│   │
│   ├── Valuation/                    -- [第3层] 外代数测度、孪生常数与预极限域
│   │   ├── Shoelace.lean             -- ℚ² 二阶楔积行列式、有向多边形鞋带面积算子
│   │   ├── TwinConstants.lean        -- 预算驱动有理常数 (e_B, π_B) 与精确有理误差界
|   |   |
|   |   ├── HarmonicLog.lean       -- [拆分 1] 未归一化鞋带对数 wtLog 与正整数素因子分解嵌入
|   |   ├── LogCalibration.lean    -- [拆分 2] 纯有理正定性证明 (wtLog(e_B) > 0)、归一化 dLog 与有理哈尔测度
|   |   ├── ChebyshevPole.lean     -- [拆分 3] 切比雪夫孤立 q^M 极点引理 (Theorem 5.3 Step 1)
|   |   ├── DiscreteLog.lean       -- [拆分 4] 裴蜀子群满射判据 (Step 2 & 3) + 严格满射主定理收网
|   |   |
|   │   └── PreLimitField.lean        -- 分辨率商域 F_B ≅ ℚ²、诱导交叉乘法 ⊗_B、离散弧度与精确离散欧拉恒等式
│   │
│   ├── Clifford/                     -- [第4层] 有理克利福德代数与精确幺正运动学
│   │   ├── CayleyRotor.lean          -- 有理凯莱旋子 R_1(τ)、零误差模长守恒、离散三角函数 (cos_B, sin_B)
│   │   ├── GeometricProduct.lean     -- 有理克利福德代数 Cl_{p,q}(ℚ)（内积 = Gromov 收缩，外积 = 鞋带楔积）
│   │   └── ExactUnitary.lean         -- 无 i 算子凯莱变换 U = (I - τJH)(I + τJH)⁻¹ 及严格幺正定理 U†U = I
│   │
│   ├── Horizon/                      -- [第5层] 视界外代数通量与预极限消奇点（反重整化层）
│   │   ├── Dedekind2D.lean           -- 二维双曲扇形盒、纯序比较黑盒与有理区间套收缩
│   │   ├── ExteriorFlux.lean         -- 高阶外代数楔积 Ω_M、视界三分律框架与构造性超越数判据（引理 A）
│   │   ├── DiscreteGamma.lean        -- 有理高斯-欧拉算子 Γ_B(s) 与 0×∞ 反射奇点的形式多项式精确约分
│   │   |
|   │   ├── TelescopingKernel.lean      --  中心阶乘核 P_r(n)、裂项势 T_r(n) 与二项式恒等式
|   │   └── ZetaLadder.lean                --  ζ(3), ζ(5) 有理逼近子、严格嵌套区间与有限截断精确余项
│   │
│   ├── Physics/                      -- [第6层] 构造性量子物理定理层（纯数学证明，零 IO / 零 Float）
│   │   ├── BornBudget.lean           -- 共享预算配分 σ + (1-σ) = 1、Hopf 纤维化有理布洛赫球与有理玻恩定则
│   │   ├── CliffordOscillator.lean   -- 有限预算克利福德谐振子：从奇数阶环与离散间隙导出精确零点能（无紫外发散）
│   │   ├── DiracSpinor.lean          -- 纯有理狄拉克旋量代数与莫比乌斯边界 2π/4π 量子干涉定理
│   │   └── FiniteLoopRG.lean         -- 预极限圈图代数：用 DLog_B + Γ_B 裂项流替代 ad-hoc 紫外减除的收敛定理
│   │
│   ├── Bridge/                       -- [隔离边界层] 仅在此处允许接触 Mathlib 经典 ℝ/ℂ 做渐近对照
|   │   ├── RealZetaBridge.lean            --  N → ∞ 贯通定理：Z^(3), Z^(5) 无条件卡死真实 ζ(3), ζ(5)
|   │   ├── RealLogBridge.lean             --  Lemma 5.1 实对数夹逼、e_B → e 与 dLog B x → Real.log x
│   │   ├── SyncCompletion.lean       -- B → ∞ 三重同步完备化定理（与经典 Complex 域同构）
│   │   └── CriticalLine.lean         -- 共享预算完美抵消定理对临界线 Re(s)=1/2 的几何推论
│   │
│   └── Compute/                      -- [库内验证与公理追踪台]
│       ├── AxiomAudit.lean           -- 计算可构性检查（零 noncomputable / 零 Real）与 ZF 去 AC 迁移追踪清单
│       └── EvalBench.lean            -- 编辑器内轻量级 #eval 单元测试（e_B, π_B, ζ_B(5) 有理区间实时抽检）
│
├── QuantumDemos/                     -- 【可执行量子计算实验室（编译为原生 C + GMP 二进制程序）】
│   ├── Common/
│   │   ├── ExactMatrix.lean          -- 基于无分数 Bareiss 消元与矩阵快速幂的精确有理矩阵引擎
│   │   └── FloatBaseline.lean        -- 传统 IEEE-754 浮点 RK4 / 泰勒截断对照组（展示传统数值非幺正崩坏）
│   ├── Demo1_ZeroDriftUnitary.lean   -- [运动学] 百万步薛定谔演化：1/1 绝对概率守恒 vs 浮点幺正崩溃
│   ├── Demo2_MobiusSpinor4Pi.lean    -- [拓扑自旋] 无 i 纯有理斯特恩-革拉赫 / 2π 负号与 4π 复原干涉仪
│   ├── Demo3_DeltaScatteringRG.lean  -- [反重整化王牌] 二维 δ-势量子散射：无需紫外抵消项的精确束缚态与相移计算
│   └── Demo4_RabiBlochTrajectory.lean-- [量子比特操控] 有理凯莱旋子驱动拉比振荡，导出精确布洛赫球有理轨迹
│
├── paper/                            -- [LaTeX] 学术论文源码与排版输出
│   ├── Wavefronts_Dynamics_2D.tex    -- 核心理论手稿
│   └── figures/                      -- 自动生成的几何与物理演化图表目录
└── scripts/                          -- [Python] 几何可视化与辅助数值探索脚本
    └── remove_dup.py                 -- BibTeX 文献去重工具
```

---

## 🚀 快速开始 (Quick Start)

### 1. 形式化验证与编译 (Lean 4)
本项目基于 **Lean 4 (`v4.37.0-rc2`)** 模块系统构建：
```bash
# 拉取预编译的 Mathlib4 缓存（免去本地漫长编译）
lake exe cache get

# 编译核心构造性数学库
lake build

# （待 QuantumDemos 模块就绪后）编译并运行原生精确量子物理演示程序
lake exe qm-lab
```

### 2. 可视化与辅助脚本 (Python + uv)
本项目使用 [uv](https://github.com/astral-sh/uv) 管理 Python 环境以生成论文可视化图表。

---

## 📄 许可证 (License)

本项目采用**双重许可协议 (Dual Licensing)**：
- **软件代码** (所有 `.lean` 和 `.py` 文件) 采用 **[Apache License 2.0](LICENSE)** 协议。
- **学术文档与图表** (所有 `.tex`, `.pdf` 及图片文件) 采用 **[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)** (知识共享署名 4.0 国际) 协议。

## ✍️ 作者 (Authors)

- **Jingwei Chen** - *Initial work, Foundational Theory & Architecture*
- **AI Assistant (Gemini)** - *Code engineering & Lean 4 formalization support*
