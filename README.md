
# The Constructive Continuum (离散乘性连续统)

> **《离散乘性连续统与凯莱-克利福德环面构造纲领》**
>
> 本项目致力于通过纯离散、外代数与拓扑紧化的方式，在**数学本体论上不依赖选择公理（Axiom of Choice, AC）、不预设实数连续统与形式虚数单位 $i$** 的前提下，从素数生成网自底向上“生长”出连续统、复代数结构、构造性超越数判据与精确幺正量子力学。这既是对黎曼（1854）离散流形纲领的现代实现，也为渐近谱理论（如 Strassen 谱）与无重整化物理计算提供了一套 **100% 算法可计算（`#eval` 与原生二进制可执行）** 的底层算术引擎。

---

## 🌟 核心理论架构 (Core Architecture)

传统解析数论与量子场论将平滑复平面 $\mathbb{C}$ 视为先验背景舞台，这种“先取连续极限、再做代数运算”的自顶向下范式不可避免地陷入 $0 \times \infty$ 奇点与紫外发散（平滑陷阱）。本项目反转运算次序，建立**“先保离散精确代数结构，最后取同步极限（Structure Before Limit）”**的六层架构：

1. **共享算力预算与原生双曲性 (`Core/`)**：在全体素数 $\mathbb{P}$ 生成的双分支自由阿贝尔群上施加共享凯莱字长预算 $L(x) + L(w) \le B$。无需预设非阿贝尔曲率，双曲坐标叶状结构（径向等积双曲线 $xw$ 与角向等比射线 $x/w$）及图论干涉天花板 $C(x,w) \le \min(L(x), L(w))$ 从资源竞争中自然涌现，严格锁定完美相消仅能发生于预算平分扇区 $\sigma = 1/2$。
2. **离散凯莱-克利福德环面与无 $i$ 自旋 (`Torus/`)**：引入奇数阶模周期 $\mathbb{Z}_{2B+1}$（无二阶挠元，使开平方化为精确整数次幂 $x^{B+1}$，彻底消除无理数与黎曼叶歧义）与原生辛对合 $J(x,w)=(w, x^{-1})$（$J^2 = \ominus \mathrm{Id}$），消除捏缩奇点并内生导出费米子 $4\pi$ 莫比乌斯自旋双重遍历同调。
3. **素数基底有理对数与预极限域闭合 (`Valuation/`)**：利用素数显式构造性 $\mathbb{Z}$-基底（无需 Hamel 基与选择公理）、有理凯莱旋子 $R_1(\tau)$ 及双曲鞋带行列式面积，定义孪生有理常数 $(\tilde{e}_B, \tilde{\pi}_B)$ 与有理离散对数 $\operatorname{DLog}_B : (\mathbb{Q}_{>0}, \times) \to (\mathbb{Q}, +)$。借助切比雪夫素数定理与孤立 $q$-进极点证明其在任意有限预算 $B \ge 1$ 下**严格满射到 $\mathbb{Q}$**，在取极限之前即获得精确商域同构 $\mathcal{F}_B \cong \mathbb{Q}[X]/(X^2+1)$ 与**精确离散欧拉恒等式**。
4. **视界外代数通量、超越数判据与预极限消奇点 (`Horizon/`)**：
   - **二维乘性戴德金完备化**：纯通过有理序比较枚举有限波前多胞体 $V_B^{\mathrm{fin}}$，构造单调嵌套的双曲扇形盒并证明极限锁定定理；
   - **预极限奇点消除与奇 Zeta 维数阶梯**：通过有理高斯-欧拉算子 $\Gamma_B(s)$ 在赋值前多项式约分消除 $0 \times \infty$ 反射奇点；通过中心阶乘裂项势 $T_r(n)$ 导出 $\zeta(3), \zeta(5)$ 的 $O(4^{-B})$ 严格嵌套有理上下界（内生涌现截断 $\zeta(2)$ 权重）；
   - **视界三分律与外代数通量 $\Omega_M$**：以跨视界高阶外代数楔积 $\Omega_M \in \bigwedge^{M+1}\mathbb{Z}^{M+1} \cong \mathbb{Z}$ 将数的代数复杂度几何化——机器验证有理数在 $M=1$ 坍缩、二次代数数（佩尔-凯莱波前 $\sqrt{m^2+1}$）在 $M=1$ 持续喷发通量而在 $M=2$ 精确秩坍缩，并由整数离散间隙导出构造性超越数通用判据（引理 A）。
5. **有理克利福德几何代数与精确幺正动力学 (`Clifford/`)**：
   - **射影圆周群律与离散三角学**：构建覆盖南极点的齐次射影旋子与预算复合有理三角函数 $(\cos_B, \sin_B)$，在任意有理参数下零漂移满足 $\cos_B^2 + \sin_B^2 \equiv 1$；
   - **克利福德几何积与无 $i$ 泡利旋量**：在纯 $\mathbb{Q}$ 上建立平面克利福德代数 $\mathrm{Cl}_{2,0}(\mathbb{Q})$（将内积收缩与鞋带楔积统一为 $uv = u\cdot v + u\wedge v$）与三维泡利代数 $\mathrm{Cl}_{3,0}(\mathbb{Q})$（由三维体积伪标量 $I_3 = \sigma_1\sigma_2\sigma_3$ 内生导出 $I_3^2 = -1$），实现完全无需平方根的 $\mathrm{Spin}(2)/\mathrm{Spin}(3)$ 双重覆盖三明治旋转；
   - **零主元 $O(n^3)$ 舒尔求逆与离散诺特定理**：利用严格增生不变量（Strict Accretivity）实现零行交换、零选择公理的 $O(n^3)$ 数组记忆化分块 LDU 矩阵求逆 `schurInv`，构造任意维无 $i$ 算子凯莱演化 $U(\tau) = (I - \tau J H)(I + \tau J H)^{-1}$，无条件证明任意步数演化下的**绝对概率守恒**与**精确离散诺特荷/能量守恒**（$[Q, H] = 0 \implies [Q, U(\tau)] \equiv 0$）。
6. **外部经典连续统贯通桥与原生精确量子实验室 (`Bridge/` & `QuantumDemos/`)**：
   - 在物理隔离的 `Bridge/` 模块中，无条件证明 $\operatorname{DLog}_B \to \operatorname{Real.log}$、$\tilde{e}_B \to e$、有理裂项上下界严格卡死经典实数级数 $\zeta(3), \zeta(5)$，并将持续外代数通量判据无缝对接至 `Mathlib` 官方的经典无理性 `Irrational` 与超越性 `Transcendental ℚ α`；
   - 在可执行实验室 `QuantumDemos/` 中，将无 $i$ 算子凯莱变换编译为原生 C + GMP 二进制程序，展示百万步零浮点幺正漂移的量子演化。

---

## ⚖️ 公理基石说明：计算纯净性现状与「纯 ZF（无 AC）」演进路线

本项目在逻辑基础与形式化工程上确立了明确的**近期铁律**与**远期公理重构目标**：

### 1. 我们的终极逻辑目标：`ZF`（经典排中律 `LEM`，但彻底剔除选择公理 `AC`）
在数学基础层面，本理论的目标公理系统是**不含选择公理的经典集合论/类型论（`ZF` / Classical Logic without Choice）**：
- **保留排中律（Law of Excluded Middle, $P \lor \neg P$）**：我们完全接受经典二值逻辑在命题真值判定上的清晰性；
- **拒绝选择公理（Axiom of Choice, AC）**：我们严格拒绝一切非构造性的无穷任意选择黑盒（如非构造性 Hamel 基、Zorn 引理黑盒、非构造性 Siegel 引理辅助函数）。本框架中的所有基底（素数集 $\mathbb{P}$）、测度（有理哈尔赋值 $\mu_B$）、高阶外积行列式（`ringDet`）、任意维矩阵求逆（`schurInv`）与连续统逼近（二维有理戴德金分割）均由显式确定性算法给出。

### 2. 当前 Lean 4 工程现状：100% 算法可计算，证明层物理隔离外部 `Real`
在当前的 Lean 4 实现中，我们严格区分**「可计算内核层」**、**「经典桥接层」**与**「底层证明传递」**：
- ✅ **可计算内核层（已 100% 达成零妥协纯净性，由 `Compute/AxiomAudit.lean` 守护）**：主入口 `ConstructiveContinuum.lean` 汇总的全部核心模块（`Core`、`Torus`、`Valuation`、`Horizon`、`Clifford`）**严禁使用 `noncomputable` 关键字，严禁导入 `Real` / `Complex` / `Float`**。所有算子均可直接通过 `#eval` 精确求值，或经由 Lean 编译器擦除证明项后编译为原生 C + GMP 任意精度二进制程序。
- 🔒 **外部对照隔离区（`Bridge/`）**：仅在独立隔离的 `ConstructiveContinuum/Bridge/` 目录（不被主入口导入）中允许引用 `Mathlib` 的 `Real` 与 `Polynomial ℚ`，用于向经典数学界出具极限收敛与经典超越数判据的对齐证书。
- ⚠️ **证明层隐式传递说明**：对当前库中调用了 `Mathlib4`（如切比雪夫定理 `Nat.exists_prime_lt_and_le_two_mul` 或 `Finset`）的定理运行 `#print axioms` 仍会看到 `Classical.choice`。这并非源于本框架的数学构造，而是由于 `Mathlib4` 在依赖类型论中直接以希尔伯特选择算子 `Classical.choice` 作为底层原语（经 Diaconescu 定理导出排中律 `Classical.em`）。

### 3. 社区共建倡议（Future Work：重造无 `AC` 的 `ZF` 基础轮子）
我们的长期开源愿景是与形式化数学社区携手，逐步推进底层去 `AC` 化重构：
1. 以规范有序无重复列表（如已在 `Dedekind2D`、`ExteriorFlux` 与 `SchurInverse` 中落地的 `primeList`、`BoxedVec` 与结构递归 `finSum`）逐步替换依赖经典商集的底层容器；
2. 将命题层的排中律（`LEM`）与类型层的选择算子（`Classical.choice`）在基础引理层面彻底解耦；
3. 最终将全库定理迁移至纯粹的 **`ZF`（`propext` + `Quot.sound` + `LEM`，零 `Classical.choice`）** 基础轮子之上。

---

## 🏗️ 仓库结构与完成状态 (Repository Layout & Status)

目前核心五层构造性数学与克利福德动力学底座、经典实数贯通桥以及首套零漂移量子演化原型均已实现 **`0 error, 0 warning` 全量编译通过**（共计 **10,500+ 行** Lean 4 源码）：

```text
wavefront-2d/
├── .github/workflows/                -- CI 自动构建、缓存管理与版本发布流水线
├── lakefile.toml                     -- Lake 工程配置（核心数学库 + qm-lab 原生二进制构建）
├── lean-toolchain                    -- Lean 4 版本锁定（启用最新 module 系统）
├── ConstructiveContinuum.lean        -- 核心数学库根入口（100% 纯可计算，零 Real / 零 IO / 零 Float）
├── QuantumMain.lean                  -- 原生 CLI 可执行总入口（导出 public def main）
│
├── ConstructiveContinuum/            -- 【核心形式化数学库（已验证模块 ✅）】
│   ├── Core/                         -- [第1层] 离散算力底座与共享预算几何 ✅
│   │   ├── PrimeVec.lean             -- 素数生成自由阿贝尔群（显式可计算支撑集）与正有理数求值
│   │   ├── WordMetric.lean           -- 凯莱字长度量 L(x)、离散间隙刚性 (L < 1 ↔ x = 1) 与 Gromov 抵消等式
│   │   └── SharedBudget.lean         -- 共享预算滤过 V_B、配分扇区 Ω_B、拓扑残余下界与完美抵消定理
│   │
│   ├── Torus/                        -- [第2层] 离散克利福德环面与内生自旋 ✅
│   │   ├── OddModular.lean           -- Z_{2B+1} 奇数阶圆周、无 2-挠精确整数开方 half 与 [q, u] 正交双射
│   │   ├── MobiusSpin.lean           -- 视界跨越 +B → -B 符号翻转与费米子 2π 反号 / 4π 复原自旋同调
│   │   └── SymplecticJ.lean          -- 无 i 辛对合 J(x,w)=(w,x⁻¹)、J² = ⊖Id 及与完美抵消的主等价定理
│   │
│   ├── Valuation/                    -- [第3层] 外代数测度、孪生常数与预极限域 ✅
│   │   ├── Shoelace.lean             -- ℚ² 二阶楔积行列式、多边形鞋带面积算子与有理凯莱旋子 R₁(τ)
│   │   ├── TwinConstants.lean        -- 孪生有理常数 (e_B, π_B) 的几何/级数等价性与正定基准
│   │   ├── HarmonicLog.lean          -- 构造性整数素因子分解 (ofPosNat, dEVec) 与未归一化双曲鞋带对数 wtLog
│   │   ├── LogCalibration.lean       -- 纯有理对称配对 1/(8B²) 精化界、wtLog(e_B) > 0、归一化 dLog 与哈尔测度
│   │   ├── ChebyshevPole.lean        -- 基于切比雪夫定理的孤立 q^M 极点构造（零 padicValRat 依赖）
│   │   ├── DiscreteLog.lean          -- 通用裴蜀子群满射判据与预极限严格满射主定理 (dLog_B(ℚ_{>0}) = ℚ)
│   │   └── PreLimitField.lean        -- 无 i 平面域 RatComplex、分辨率商域 F_B 与精确离散欧拉恒等式
│   │
│   ├── Horizon/                      -- [第4层] 视界外代数通量、超越数判据与预极限消奇点 ✅
│   │   ├── Dedekind2D.lean           -- 有限波前多胞体 V_B^{fin} 枚举、纯序比较 Oracle2D、双曲扇形盒与极限锁定
│   │   ├── DiscreteGamma.lean        -- 有理高斯-欧拉算子 Γ_B(s) 与 0×∞ 反射奇点的预极限多项式精确消除
│   │   ├── TelescopingKernel.lean    -- 中心阶乘核 P_r(n)、有理裂项势 T_r(n) 与对角线二项式恒等式
│   │   ├── ZetaLadder.lean           -- ζ(3), ζ(5) 有理逼近子、O(4⁻ᴮ) 精确余项与均匀严格戴德金间隙
│   │   ├── ExteriorFlux.lean         -- 自包含拉普拉斯外积 Ω_M、无选择公理超平面秩坍缩与离散间隙排斥定理
│   │   └── HorizonTrichotomy.lean    -- 视界三分律构造验证：有理数 M=1 坍缩 vs 佩尔代数数 √(m²+1) M=2 坍缩
│   │
│   ├── Clifford/                     -- [第5层] 有理克利福德代数与精确幺正运动学 ✅
│   │   ├── CayleyRotor.lean          -- 射影/仿射凯莱旋子群律、离散三角函数 (cos_B, sin_B) 与零漂移恒等式
│   │   ├── GeometricProduct.lean     -- Cl_{2,0}(ℚ) 与三维无 i 泡利代数 Cl_{3,0}(ℚ)、无根号旋量三明治与布洛赫旋转
│   │   ├── SchurInverse.lean         -- 无选择公理、零主元 O(n³) 数组记忆化舒尔分块求逆 schurInv 与严格增生不变量
│   │   └── ExactUnitary.lean         -- 任意维无 i 算子凯莱演化 U(τ, H)、严格双边幺正性与精确离散诺特/能量守恒
│   │
│   ├── Bridge/                       -- [隔离边界层] 对接 Mathlib 经典 ℝ 与超越数定义 ✅
│   │   ├── RealLogBridge.lean        -- 证明 wtLog 实对数夹逼、e_B → exp(1) 及 dLog_B(x) → Real.log(x)
│   │   ├── RealZetaBridge.lean       -- N → ∞ 贯通定理：证明 Z^(3), Z^(5) 严格卡死经典实数级数 ζ(3), ζ(5)
│   │   └── RealTranscendenceBridge.lean -- 引理 A 贯通桥：持续外代数通量导出经典 Irrational 与 Transcendental ℚ α
│   │
│   └── Compute/                      -- [库内验证与公理审计台] ✅
│       ├── AxiomAudit.lean           -- 核心计算层零 noncomputable / 零 Real 守护见证
│       └── EvalBench.lean            -- 编辑器内轻量级 #eval 精确大有理数基准抽检
│
├── QuantumDemos/                     -- 【原生可执行量子计算实验室（编译为 C + GMP 二进制程序）】
│   ├── Common/
│   │   ├── ExactMatrix.lean          -- 精确有理矩阵/向量算术与凯莱求逆引擎 ✅
│   │   └── FloatBaseline.lean        -- 传统 IEEE-754 浮点积分对照组（展示非幺正模长漂移） ✅
│   └── Demo1_ZeroDriftUnitary.lean   -- [运动学演示] 深层量子演化：1/1 绝对概率守恒 vs 浮点幺正崩溃 ✅
│
├── paper/                            -- [LaTeX] 学术论文源码与编译成品
│   ├── Wavefronts Dynamics 2D.tex    -- 核心理论手稿源码
│   ├── Wavefronts Dynamics 2D.pdf    -- 论文 PDF 预印本
│   └── ref.bib                       -- 参考文献库
├── drafts/ & discussion/             -- 早期推导手稿、视界三分律构想与研究笔记
└── scripts/                          -- [Python + uv] 几何可视化与 BibTeX 文献整理脚本
```

---

## 🗺️ 下一阶段开发路线图 (Upcoming Roadmap)

在已完成五层核心底座（`Core`、`Torus`、`Valuation`、`Horizon`、`Clifford`）与经典贯通桥的基础上，后续研发重点聚焦于两大高阶方向：

- 🚧 **方向 A：构造性量子物理重构与无重整化模型 (`Physics/` & `QuantumDemos/`)**
  - **有理玻恩定则与 Hopf 纤维化 (`Physics/BornBudget.lean`)**：打通共享预算配分 $\sigma + (1-\sigma) = 1$、三维球面有理投影 $S^3(\mathbb{Q}) \to S^2(\mathbb{Q})$ 与布洛赫可观测量期望值；
  - **离散克利福德谐振子与狄拉克旋量干涉 (`CliffordOscillator.lean` / `DiracSpinor.lean` / `Demo2`)**：在有限预算 $\mathbb{Z}_{2B+1}$ 环面上重构无紫外发散的有限真空零点能，模拟莫比乌斯边界下的费米子 $2\pi$ 相消 / $4\pi$ 相长量子干涉；
  - **预极限圈图与无减除重整化流 (`FiniteLoopRG.lean` / `Demo3`)**：在二维 $\delta$-势量子散射中直接应用 `dLog_B` 与 `DiscreteGamma` 有理裂项流，展示无需人为减除无穷大抵消项的精确能标演化。
- 🚧 **方向 B：分母压缩与未解常数外代数探针 (`Horizon/Probes/`)**
  - 实现二项式/Padé 跨壳层波前叠加，跑通 $\operatorname{DLog}_\infty(2) = \ln 2$ 与 $\tilde{e}_\infty = e$ 在 `RealTranscendenceBridge` 下的完整自产无理性/超越性证明；
  - 搭建面向**欧拉-马歇罗尼常数 $\gamma$**（$\gamma_B = H_B^{(1)} - \widetilde{\operatorname{DLog}}_1(B)$）与高阶奇 Zeta 值的交互式外代数通量探针，探索共享分母压缩机制与分母增长阻碍定理。

---

## 🚀 快速开始 (Quick Start)

### 1. 编译与形式化验证 (Lean 4)
本项目基于最新 **Lean 4 模块系统** 构建：

```bash
# 拉取预编译的 Mathlib4 缓存（免去本地漫长编译）
lake exe cache get

# 全量编译核心构造性数学库、克利福德引擎、隔离桥接层与量子实验室
lake build

# 运行编译后的原生精确量子演化对比实验（零浮点幺正漂移演示）
lake exe qm-lab
```

### 2. 交互式精确有理计算抽检 (`#eval`)
你可以在 VS Code 中打开 `ConstructiveContinuum/Compute/EvalBench.lean` 查看实时 Infoview 输出，或直接在终端通过标准输入调用任意可计算算子：

```bash
lake env lean --stdin << 'EOF'
import ConstructiveContinuum.Horizon.ZetaLadder
import ConstructiveContinuum.Valuation.TwinConstants
import ConstructiveContinuum.Clifford.GeometricProduct

-- 1. 输出 B = 10 时 ζ(5) 经内核定理担保的精确有理上下界，以及孪生常数 (e_10, π_10)
#eval (ConstructiveContinuum.Horizon.zetaApprox5 10 9,
       ConstructiveContinuum.Horizon.zetaApprox5 10 10)
#eval (ConstructiveContinuum.Valuation.dE 10,
       ConstructiveContinuum.Valuation.dPi 10)

-- 2. 无根号三维泡利旋量三明治旋转（精确模长守恒 |x'|² = |x|²）
#eval ConstructiveContinuum.Clifford.Cl3.rodriguesCayley (1/2, 1/3, 1/6) (1, 0, 0)
EOF
```

### 3. 可视化与辅助脚本 (Python + uv)
本项目使用 [uv](https://github.com/astral-sh/uv) 管理 Python 环境以运行 `scripts/` 下的辅助工具。

---

## 📄 许可证 (License)

本项目采用**双重许可协议 (Dual Licensing)**：
- **软件代码** (所有 `.lean` 和 `.py` 文件) 采用 **[Apache License 2.0](LICENSE)** 协议。
- **学术文档与图表** (所有 `.tex`, `.pdf` 及图片文件) 采用 **[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)** (知识共享署名 4.0 国际) 协议。

## ✍️ 作者 (Authors)

- **Jingwei Chen** - *Initial work, Foundational Theory & Architecture*
- **AI Assistant (Gemini)** - *Code engineering & Lean 4 formalization support*
