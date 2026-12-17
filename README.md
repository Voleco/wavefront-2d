
# The Constructive Continuum (离散乘性连续统)

> **《离散乘性连续统与凯莱-克利福德环面构造纲领》**
>
> 本项目致力于通过纯离散、外代数与拓扑紧化的方式，在**数学本体论上不依赖选择公理（Axiom of Choice, AC）、不预设实数连续统与形式虚数单位 $i$** 的前提下，从素数生成网自底向上“生长”出连续统、复代数结构、构造性超越数判据、椭圆曲线 BSD 超越不变量与无重整化精确量子力学。这既是对黎曼（1854）离散流形纲领的现代实现，也为渐近谱理论（如 Strassen 谱）与精确物理计算提供了一套 **100% 算法可计算（`#eval` 与原生二进制可执行）** 的底层算术引擎。

---

## 🌟 核心理论架构 (Core Architecture)

传统解析数论、算术几何与量子场论将平滑复平面 $\mathbb{C}$ 视为先验背景舞台，这种“先取连续极限、再做代数运算”的自顶向下范式不可避免地陷入 $0 \times \infty$ 奇点与紫外发散（平滑陷阱）。本项目反转运算次序，建立**“先保离散精确代数结构，最后取同步极限（Structure Before Limit）”**的八层全栈架构：

1. **共享算力预算与原生双曲性 (`Core/`)**：在全体素数 $\mathbb{P}$ 生成的双分支自由阿贝尔群上施加共享凯莱字长预算 $L(x) + L(w) \le B$。无需预设非阿贝尔曲率，双曲坐标叶状结构（径向等积双曲线 $xw$ 与角向等比射线 $x/w$）及图论干涉天花板 $C(x,w) \le \min(L(x), L(w))$ 从资源竞争中自然涌现，严格锁定完美相消仅能发生于预算平分扇区 $\sigma = 1/2$。
2. **离散凯莱-克利福德环面与无 $i$ 自旋 (`Torus/`)**：引入奇数阶模周期 $\mathbb{Z}_{2B+1}$（无二阶挠元，使开平方化为精确整数次幂 $x^{B+1}$，彻底消除无理数与黎曼叶歧义）与原生辛对合 $J(x,w)=(w, x^{-1})$（$J^2 = \ominus \mathrm{Id}$），消除捏缩奇点并内生导出费米子 $4\pi$ 莫比乌斯自旋双重遍历同调。
3. **素数基底有理对数与预极限域闭合 (`Valuation/`)**：利用素数显式构造性 $\mathbb{Z}$-基底（无需 Hamel 基与选择公理）、有理凯莱旋子 $R_1(\tau)$ 及双曲鞋带行列式面积，定义孪生有理常数 $(\tilde{e}_B, \tilde{\pi}_B)$ 与有理离散对数 $\operatorname{DLog}_B : (\mathbb{Q}_{>0}, \times) \to (\mathbb{Q}, +)$。借助切比雪夫素数定理与孤立 $q$-进极点证明其在任意有限预算 $B \ge 1$ 下**严格满射到 $\mathbb{Q}$**，在取极限之前即获得精确商域同构 $\mathcal{F}_B \cong \mathbb{Q}[X]/(X^2+1)$ 与**精确离散欧拉恒等式**。
4. **视界外代数通量、超越数判据与预极限消奇点 (`Horizon/`)**：
   - **二维乘性戴德金完备化**：纯通过有理序比较枚举有限波前多胞体 $V_B^{\mathrm{fin}}$，构造单调嵌套的双曲扇形盒并证明极限锁定定理；
   - **预极限奇点消除与奇 Zeta 维数阶梯**：通过有理高斯-欧拉算子 $\Gamma_B(s)$ 在赋值前多项式约分消除 $0 \times \infty$ 反射奇点；通过中心阶乘裂项势 $T_r(n)$ 导出 $\zeta(3), \zeta(5)$ 的 $O(4^{-B})$ 严格嵌套有理上下界（内生涌现截断 $\zeta(2)$ 权重）；
   - **视界三分律与外代数通量 $\Omega_M$**：以跨视界高阶外代数楔积 $\Omega_M \in \bigwedge^{M+1}\mathbb{Z}^{M+1} \cong \mathbb{Z}$ 将数的代数复杂度几何化——机器验证有理数在 $M=1$ 坍缩、二次代数数（佩尔-凯莱波前 $\sqrt{m^2+1}$）在 $M=1$ 持续喷发通量而在 $M=2$ 精确秩坍缩，由整数离散间隙导出构造性超越数通用判据（引理 A），并构建 $\ln 2$ 的分母压缩波前（`Log2Wavefront`）。
5. **有理克利福德几何代数与精确幺正动力学 (`Clifford/`)**：
   - **射影圆周群律与离散三角学**：构建覆盖南极点的齐次射影旋子与预算复合有理三角函数 $(\cos_B, \sin_B)$，在任意有理参数下零漂移满足 $\cos_B^2 + \sin_B^2 \equiv 1$；
   - **克利福德几何积与无 $i$ 泡利旋量**：在纯 $\mathbb{Q}$ 上建立平面克利福德代数 $\mathrm{Cl}_{2,0}(\mathbb{Q})$（将内积收缩与鞋带楔积统一为 $uv = u\cdot v + u\wedge v$）与三维泡利代数 $\mathrm{Cl}_{3,0}(\mathbb{Q})$（由三维体积伪标量 $I_3 = \sigma_1\sigma_2\sigma_3$ 内生导出 $I_3^2 = -1$），实现完全无需平方根的 $\mathrm{Spin}(2)/\mathrm{Spin}(3)$ 双重覆盖三明治旋转；
   - **零主元 $O(n^3)$ 舒尔求逆与离散诺特定理**：利用严格增生不变量（Strict Accretivity）实现零行交换、零选择公理的 $O(n^3)$ 数组记忆化分块 LDU 矩阵求逆 `schurInv`，构造任意维无 $i$ 算子凯莱演化 $U(\tau) = (I - \tau J H)(I + \tau J H)^{-1}$，无条件证明任意步数演化下的**绝对概率守恒**与**精确离散诺特荷/能量守恒**（$[Q, H] = 0 \implies [Q, U(\tau)] \equiv 0$）。
6. **构造性量子物理重构与无重整化场论引擎 (`Physics/`)**：
   全程告别形式虚数 $i$、无理平方根与 $\infty - \infty$ 紫外抵消项，在纯 $\mathbb{Q}$ 上重构四大基础量子模型：
   - **有理玻恩定则与 Hopf–Bloch 同变性 (`BornBudget`)**：将双分支预算配分 $\sigma_x + \sigma_w = 1$ 对接量子测量概率 $P_\uparrow + P_\downarrow = 1$，证明纯态精确有理球面恒等式 $\|\mathbf{S}(\psi)\|^2 = \|\psi\|^4$（克利福德均分扇区 $\sigma=1/2$ 精确对应布洛赫赤道 $S_z = 0$），并确立 $\mathrm{SU}(2) \to \mathrm{SO}(3)$ 塞曼/拉比演化的精确凯莱-罗德里格斯同变性；
   - **有限预算克利福德谐振子 (`CliffordOscillator`)**：在奇数维空间 `CVec (2B + 1)` 上建立无 $\sqrt{n}$ 的 Bargmann–Fock 有理升降算符，证明边界态吸收 `-2B` 反常使 $\operatorname{Tr}[a_B, a_B^\dagger] \equiv 0$，内生导出内部态精确半整数能谱 $E_k = (k + 1/2)\omega$、严格零点能谱隙 $E_0 = \omega/2 > 0$ 与紫外有限的闭式真空总迹 $(2B^2 + B)\omega$；
   - **无 $i$ 相对论狄拉克旋量与 $4\pi$ 自旋干涉仪 (`DiracSpinor`)**：在 `CMat 4` 分块代数上机器证明无根号爱因斯坦质能色散恒等式 $H_{\mathrm{Dirac}}(\mathbf{p}, m)^2 = (|\mathbf{p}|^2 + m^2)I_4$、相对论螺旋度与无质量手征诺特守恒、闭式有理颤动（Zitterbewegung）正反粒子混杂率，以及基于无 $\sqrt{2}$ 分束器 `⟨1/2, ±1/2⟩` 的马赫-曾德尔干涉仪（连接 `MobiusSpin` 证明 $2\pi$ 旋转亮端口 100% 相消归零、$4\pi$ 旋转精确复原）；
   - **预极限圈图代数与无减除渐近自由 RG 流 (`FiniteLoopRG`)**：以双曲鞋带圈和 `loopBubble` 重构二维吸引 $\delta$-势量子散射，证明零截断漂移的精确离散重整化群半群律、纯有理渐近自由（$0 < g_B(M_2) < g_B(M_1)$）、维数嬗变束缚态极点下的紫外截断无关性以及无需重调抵消项的 $O(1/B^2)$ 预算细分收敛性。
7. **纯有理椭圆曲线算术几何与预极限 BSD 底座 (`Elliptic/`)**：
   在不引入实数 $\mathbb{R}$、复数 $i$、无理根号及 `noncomputable` 的前提下，重构 BSD 猜想代数与几何侧的全部超越不变量：
   - **广义整模型与精确群律 (`WeierstrassModel`)**：完备实现整系数广义 Weierstrass 方程、Tate 不变式合冲恒等式（$1728\Delta = c_4^3 - c_6^2$）、机器验证曲线闭合的精确有理弦切群律及 $(2,3,1)$-加权射影整三元组；内置 `11.a1` ($r=0$)、`571.a1` ($r=0, |\Sha|=4$)、`37.a1` ($r=1$) 与最小秩 2 曲线 `389.a1` ($r=2, P_1+P_2=P_3$) 标准靶场；
   - **双轨波前高度与外代数调节子 (`WavefrontHeight`)**：基于素数基底 `dLog_B` 与高阶拉普拉斯外积 `ringDet` 建立理论主轨（证明无穷远归零、偶对称、精确 $4^m$ 倍点缩放、超平面秩坍缩、`11.a1` 扭点周期衰减及 `37.a1` 闭式有理调节子），并配以免素因子分解的二进-凯莱高速轨（`fastLog`），机器证明秩 2 曲线 `389.a1` 二阶外积调节子严格正定（$R_{389.\text{a1}}(P_1, P_2) > 0$）；
   - **无根号有理区间 AGM 与实周期证书 (`RatInterval` / `RationalAGM` / `RealPeriod` / `PeriodCerts`)**：通过二进缩放海伦上下界与 $(3,4,5)$ 凯莱旋子恒等式 $R_1(1/2)\times R_1(1/3)=R_1(1)$ 构造双轨有理 $\pi$ 盒与无根号高斯 AGM；利用 $c_4 > 0$（当 $\Delta > 0$）的有理驻点屏障严格隔离单分支/双分支三次实根，输出完全基于 `norm_num`（零 `ofReduceBool`）的四类基准曲线实周期 $\Omega_E$ 有理区间证书。
8. **外部经典连续统贯通桥与原生精确量子实验室 (`Bridge/` & `QuantumDemos/`)**：
   - 在物理隔离的 `Bridge/` 模块中，无条件证明 $\operatorname{DLog}_B \to \operatorname{Real.log}$、$\tilde{e}_B \to e$、有理裂项上下界严格卡死经典实数级数 $\zeta(3), \zeta(5)$，并将持续外代数通量判据无缝对接至 `Mathlib` 官方的经典无理性 `Irrational` 与超越性 `Transcendental ℚ α`；
   - 在可执行实验室 `QuantumDemos/` 中，将无 $i$ 算子凯莱变换编译为原生 C + GMP 二进制程序，展示百万步零浮点幺正漂移的量子演化。

---

## ⚖️ 公理基石说明：计算纯净性现状与「纯 ZF（无 AC）」演进路线

本项目在逻辑基础与形式化工程上确立了明确的**近期铁律**与**远期公理重构目标**：

### 1. 我们的终极逻辑目标：`ZF`（经典排中律 `LEM`，但彻底剔除选择公理 `AC`）
在数学基础层面，本理论的目标公理系统是**不含选择公理的经典集合论/类型论（`ZF` / Classical Logic without Choice）**：
- **保留排中律（Law of Excluded Middle, $P \lor \neg P$）**：我们完全接受经典二值逻辑在命题真值判定上的清晰性；
- **拒绝选择公理（Axiom of Choice, AC）**：我们严格拒绝一切非构造性的无穷任意选择黑盒（如非构造性 Hamel 基、Zorn 引理黑盒、非构造性 Siegel 引理辅助函数）。本框架中的所有基底（素数集 $\mathbb{P}$）、测度（有理哈尔赋值 $\mu_B$）、高阶外积行列式（`ringDet`）、任意维矩阵求逆（`schurInv`）、椭圆曲线实周期（`realPeriodBox`）与连续统逼近（二维有理戴德金分割）均由显式确定性算法给出。

### 2. 当前 Lean 4 工程现状：100% 算法可计算，证明层物理隔离外部 `Real`
在当前的 Lean 4 实现中，我们严格区分**「可计算内核层」**、**「经典桥接层」**与**「底层证明传递」**：
- ✅ **可计算内核层（已 100% 达成零妥协纯净性，由 `Compute/AxiomAudit.lean` 守护）**：主入口 `ConstructiveContinuum.lean` 汇总的全部七大内生模块（`Core`、`Torus`、`Valuation`、`Horizon`、`Clifford`、`Physics`、`Elliptic`）**严禁使用 `noncomputable` 关键字，严禁导入 `Real` / `Complex` / `Float`**。所有算子均可直接通过 `#eval` 精确求值，或经由 Lean 编译器擦除证明项后编译为原生 C + GMP 任意精度二进制程序。
- 🔒 **外部对照隔离区（`Bridge/`）**：仅在独立隔离的 `ConstructiveContinuum/Bridge/` 目录（不被主入口导入）中允许引用 `Mathlib` 的 `Real` 与 `Polynomial ℚ`，用于向经典数学界出具极限收敛与经典超越数判据的对齐证书。
- ⚠️ **证明层隐式传递说明**：对当前库中调用了 `Mathlib4`（如切比雪夫定理 `Nat.exists_prime_lt_and_le_two_mul` 或 `Finset`）的定理运行 `#print axioms` 仍会看到 `Classical.choice`。这并非源于本框架的数学构造，而是由于 `Mathlib4` 在依赖类型论中直接以希尔伯特选择算子 `Classical.choice` 作为底层原语（经 Diaconescu 定理导出排中律 `Classical.em`）。

### 3. 社区共建倡议（Future Work：重造无 `AC` 的 `ZF` 基础轮子）
我们的长期开源愿景是与形式化数学社区携手，逐步推进底层去 `AC` 化重构：
1. 以规范有序无重复列表（如已在 `Dedekind2D`、`ExteriorFlux` 与 `SchurInverse` 中落地的 `primeList`、`BoxedVec` 与结构递归 `finSum`）逐步替换依赖经典商集的底层容器；
2. 将命题层的排中律（`LEM`）与类型层的选择算子（`Classical.choice`）在基础引理层面彻底解耦；
3. 最终将全库定理迁移至纯粹的 **`ZF`（`propext` + `Quot.sound` + `LEM`，零 `Classical.choice`）** 基础轮子之上。

---

## 🏗️ 仓库结构与完成状态 (Repository Layout & Status)

目前核心七层内生构造性数学/物理/算术几何库、经典实数贯通桥以及原生精确量子演化实验室均已实现 **`0 error, 0 warning` 全量编译通过**：

```text
wavefront-2d/
├── .github/workflows/                -- CI 自动构建、缓存管理与版本发布流水线
├── lakefile.toml                     -- Lake 工程配置（核心数学库 + qm-lab 原生二进制构建）
├── lean-toolchain                    -- Lean 4 版本锁定（启用最新 module 系统）
├── ConstructiveContinuum.lean        -- 核心库根入口（导出全部 7 大内生层，零 Real / 零 IO / 零 Float）
├── QuantumMain.lean                  -- 原生 CLI 可执行总入口（导出 public def main）
│
├── ConstructiveContinuum/            -- 【核心形式化数学与物理库（已验证模块 ✅）】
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
│   │   ├── HorizonTrichotomy.lean    -- 视界三分律构造验证：有理数 M=1 坍缩 vs 佩尔代数数 √(m²+1) M=2 坍缩
│   │   └── Log2Wavefront.lean        -- ln 2 跨壳层分母压缩波前与有理外代数通量构造
│   │
│   ├── Clifford/                     -- [第5层] 有理克利福德代数与精确幺正运动学 ✅
│   │   ├── CayleyRotor.lean          -- 射影/仿射凯莱旋子群律、离散三角函数 (cos_B, sin_B) 与零漂移恒等式
│   │   ├── GeometricProduct.lean     -- Cl_{2,0}(ℚ) 与三维无 i 泡利代数 Cl_{3,0}(ℚ)、无根号旋量三明治与布洛赫旋转
│   │   ├── SchurInverse.lean         -- 无选择公理、零主元 O(n³) 数组记忆化舒尔分块求逆 schurInv 与严格增生不变量
│   │   └── ExactUnitary.lean         -- 任意维无 i 算子凯莱演化 U(τ, H)、严格双边幺正性与精确离散诺特/能量守恒
│   │
│   ├── Physics/                      -- [第6层] 构造性量子物理重构与无重整化场论引擎 ✅
│   │   ├── BornBudget.lean           -- 预算配分玻恩定则、有理 Hopf–Bloch 球面纤维化与 SU(2)→SO(3) 拉比同变性
│   │   ├── CliffordOscillator.lean   -- (2B+1) 维无根号谐振子、无反常零迹对易子、精确半整数零点能与有限真空迹
│   │   ├── DiracSpinor.lean          -- 无 i 三维相对论狄拉克算子、螺旋度守恒、闭式有理颤动与 2π/4π 马赫-曾德尔干涉仪
│   │   └── FiniteLoopRG.lean         -- 二维吸引 δ-势圈和、精确离散 RG 半群律、纯有理渐近自由与无抵消项维数嬗变
│   │
│   ├── Elliptic/                     -- [第7层] 纯有理无 i 椭圆曲线算术几何与 BSD 代数底座 ✅
│   │   ├── WeierstrassModel.lean     -- 广义整模型、Tate 不变式合冲、精确弦切群律、加权射影三元组与基准曲线库
│   │   ├── WavefrontHeight.lean      -- 双轨预极限 Néron–Tate 高度配对、外积调节子 R_{E,B} 与 389.a1(r=2) 正定证书
│   │   ├── RatInterval.lean          -- 经验证纯有理区间算术 (RatInterval)、正定截断保护与燃料驱动二分隔离引擎
│   │   ├── RationalAGM.lean          -- 无根号海伦开方、有理区间高斯 AGM 与双轨 π 夹逼 ((3,4,5) 凯莱旋子恒等式)
│   │   ├── RealPeriod.lean           -- 二倍除多项式判别式分解 (Δ>0 → c₄>0)、驻点屏障实根隔离与无 i 实周期引擎
│   │   └── PeriodCerts.lean          -- 零 ofReduceBool 内核证书：11.a1 / 571.a1(|Ш|=4) / 37.a1 / 389.a1(r=2) 周期夹逼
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

## 📊 高阶应用层核心模块与定理速查 (Module & Theorem Reference)

### A. 构造性量子物理与无重整化引擎 (`Physics/`)

| 模块文件 | 核心构造 / 物理算子 | 代表性形式化定理与物理定律 |
| :--- | :--- | :--- |
| **`BornBudget.lean`** | `budgetShareX/W`, `bornUp/Down`, `hopfBloch`, `zeemanHam` | `normSq3_hopfBloch` ($\|\mathbf{S}\|^2=\|\psi\|^4$)、`clifford_equator_iff` ($\sigma=\frac{1}{2} \iff S_z=0$)、`hopfBloch_cayleyUnitary` ($\mathrm{SU}(2)\to\mathrm{SO}(3)$ 精确同变)、`rabi_precession_conservation` |
| **`CliffordOscillator.lean`** | `raiseOp`, `lowerOp`, `oscHam B ω` (`dim = 2B+1`) | `comm_lower_raise_eq` (边界吸收 `-2B` 且 $\operatorname{Tr}[a,a^\dagger]=0$)、`zero_point_spectral_gap` ($\langle H_B\rangle \ge \frac{\omega}{2}\|\psi\|^2$)、`matTrace_oscHam` (真空总迹 $=(2B^2+B)\omega$)、`oscHam_evolve_exact` |
| **`DiracSpinor.lean`** | `diracHam p m`, `diracSpin`, `mzSplitter`, `mzInterferometer` | `diracHam_sq` ($H_{\mathrm{Dirac}}^2=(|\mathbf{p}|^2+m^2)I_4$)、`dirac_helicity_and_norm_conserved`、`dirac_zitterbewegung_exact`、`fermionic_2pi_4pi_interferometry` + `mobius_spin_interferometer_bridge` |
| **`FiniteLoopRG.lean`** | `loopBubble`, `runningCoupling`, `renormTInv`, `boundStateTInv` | `invCoupling_semigroup` (精确离散 RG 群律)、`runningCoupling_strict_anti` (纯有理渐近自由)、`bareTInv_eq_renormTInv` (零 $\infty-\infty$ 消去紫外截断)、`boundStateTInv_refinement_bound` ($\le \frac{1}{8B^2}$) |

### B. 纯有理椭圆曲线算术几何与预极限 BSD 底座 (`Elliptic/`)

| 模块文件 | 核心构造 / 算子 | 代表性形式化定理与证书 |
| :--- | :--- | :--- |
| **`WeierstrassModel.lean`** | `WeierstrassModel`, `Point.add`, `zsmulPoint`, `WeightedTriple`, `xHeightBaseNat` | `c₄_cube_sub_c₆_sq` ($1728\Delta=c_4^3-c_6^2$)、`OnCurve.add`、`add_comm_of_onCurve`、`pt11a1_tors_order5`、`pt389a1_gen1_add_gen2` |
| **`WavefrontHeight.lean`** | 主轨 `hTate` / `heightPairing` / `regulator`；高速轨 `fastLog` / `regulatorFast` | `dbl_neg`、`hTate_iterDbl`、`regulator_eq_zero_of_ortho`、`hTate_pt11a1_tors_decay`、`regulator_curve37a1_one_one` (`= 1/8`)、`regulatorFast_curve389a1_pos` |
| **`RatInterval.lean`** | `RatInterval` (`Valid`, `PosValid`), `clampPos`, `bisectIncreasing` / `bisectDecreasing` | 四则运算与平方的单调包络保持定理 (`Contains.mulPos`, `Contains.divPos`, `Contains.sq`) 及二分法符号不变性 |
| **`RationalAGM.lean`** | `heronLower`/`heronUpper`, `sqrtBox`, `agmBox`, 主轨 `piBox B` 与高速轨 `piBoxFast m` | `sqrtBox_spec`、`piSummand_eq_rational_atan`、`piBox_width_le` ($\le 4/B^2$)、`cayleyRotor_half_mul_third` |
| **`RealPeriod.lean`** | `twoDivPoly`, `isolateUniqueRoot`, `isolateThreeRoots`, `realPeriodBox` / `realPeriodBoxFast` | `twoDivPoly_disc_eq` ($\operatorname{disc}=16\Delta$)、`c₄_pos_of_disc_pos`、单/双连通分支实周期 `PosValid` 定理 |
| **`PeriodCerts.lean`** | 剥离归约宏 `cert_period` 与四条基准曲线的根隔离及实周期上下界 | `period_curve11a1_certified`、`period_curve571a1_certified`、`period_curve37a1_certified`、`period_curve389a1_certified` |

---

## 🗺️ 下一阶段开发路线图 (Upcoming Roadmap)

在已完成七层内生核心底座（`Core`、`Torus`、`Valuation`、`Horizon`、`Clifford`、`Physics`、`Elliptic`）与经典贯通桥的基础上，后续研发重点聚焦于三大高阶方向：

- 🚧 **方向 A：多体格点规范场论与原生 CLI 实验室扩展 (`Physics/` & `QuantumDemos/`)**
  - 将 `Physics/` 已验证的 `DiracSpinor`（$2\pi/4\pi$ 马赫-曾德尔干涉与有理颤动）和 `FiniteLoopRG`（无减除渐近自由重整化流）接入原生 C + GMP 可执行套件 `QuantumDemos/`（`Demo2` & `Demo3`）；
  - 基于奇数阶环 $\mathbb{Z}_{2B+1}$（消除布里渊区二阶挠元简并点）与有理鞋带 Plaquette 作用量，探索无费米子倍增灾难（Fermion Doubling-Free）的 $1+1$ 维格点 Schwinger 规范场模型。
- 🚧 **方向 B：高阶分母压缩与未解常数外代数探针 (`Horizon/`)**
  - 在 `Log2Wavefront` 基础上推进高阶 Hermite–Padé 跨壳层波前叠加，完成 $\tilde{e}_\infty = e$ 及高阶多对数在 `RealTranscendenceBridge` 下的完整自产超越性闭环；
  - 搭建面向**欧拉-马歇罗尼常数 $\gamma$**（$\gamma_B = H_B^{(1)} - \widetilde{\operatorname{DLog}}_1(B)$）与高阶奇 Zeta 值 $\zeta(2k+1)$ 的交互式外代数通量探针，探索分母压缩极限与阻碍机制。
- 🚧 **方向 C：椭圆曲线预极限 $L$-函数与算术 BSD 比值匹配 (`Elliptic/`)**
  - 结合局部素数模点计数 $a_p(E)$ 与有限预算泛函反射算子，构造预极限有理 $L$-级数导数逼近子 $L_B^{(r)}(E, 1)$；
  - 将已获内核认证的实周期盒 $\Omega_E$（`PeriodCerts`）与波前高度调节子 $R_{E,B}$（`WavefrontHeight`）组合，在 `11.a1`、`571.a1` ($|\Sha|=4$)、`37.a1` 与 `389.a1` ($r=2$) 上精确验证预极限有理 BSD 主导项整数比值（提取 $|\Sha(E/\mathbb{Q})|$ 与 Tamagawa 乘积）。

---

## 🚀 快速开始 (Quick Start)

### 1. 编译与形式化验证 (Lean 4)
本项目基于最新 **Lean 4 模块系统** 构建：

```bash
# 拉取预编译的 Mathlib4 缓存（免去本地漫长编译）
lake exe cache get

# 全量编译七层构造性核心库、隔离桥接层与量子实验室
lake build

# 运行编译后的原生精确量子演化对比实验（零浮点幺正漂移演示）
lake exe qm-lab
```

### 2. 交互式精确有理计算抽检 (`#eval`)
你可以在 VS Code 中打开 `ConstructiveContinuum/Compute/EvalBench.lean` 查看实时 Infoview 输出，或直接在终端通过标准输入调用任意可计算算子：

```bash
lake env lean --stdin << 'EOF'
import ConstructiveContinuum

open ConstructiveContinuum

-- 1. [Horizon & Valuation] B = 10 时 ζ(5) 的精确有理上下界，以及孪生常数 (e_10, π_10)
#eval (Horizon.zetaApprox5 10 9, Horizon.zetaApprox5 10 10)
#eval (Valuation.dE 10, Valuation.dPi 10)

-- 2. [Clifford & Physics] 无根号三维泡利旋量旋转，以及马赫-曾德尔 2π 相消 / 4π 复原干涉仪
#eval Clifford.Cl3.rodriguesCayley (1/2, 1/3, 1/6) (1, 0, 0)
#eval (Physics.mzInterferometer 1 (Physics.spin2 1 0) 0,
       Physics.mzInterferometer 2 (Physics.spin2 1 0) 0)

-- 3. [Elliptic] 秩 2 基准椭圆曲线 389.a1 的无根号 AGM 实周期有理上下界盒
#eval Elliptic.realPeriodBoxFast Elliptic.curve389a1 6 20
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
