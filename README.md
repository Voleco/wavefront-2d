
# The Constructive Continuum (离散乘性连续统)

> **《离散乘性连续统与凯莱-克利福德环面构造纲领》**
>
> 本项目致力于通过纯离散、外代数与拓扑紧化的方式，在**数学本体论上不依赖选择公理（Axiom of Choice, AC）、不预设实数连续统与形式虚数单位 \(i\)** 的前提下，从素数生成网自底向上“生长”出连续统、复代数结构、构造性超越数判据、预极限表达式差分上同调引擎、椭圆曲线 BSD 超越不变量与无重整化精确量子力学。这既是对黎曼（1854）离散流形纲领的现代实现，也为渐近谱理论（如 Strassen 谱）与精确物理计算提供了一套 **100% 算法可计算（`#eval` 与原生二进制可执行）** 的底层算术引擎。

---

## 🌟 核心理论架构 (Core Architecture)

传统解析数论、算术几何与量子场论将平滑复平面 \(\mathbb{C}\) 视为先验背景舞台，这种“先取连续极限、再做代数运算”的自顶向下范式不可避免地陷入 \(0 \times \infty\) 奇点与紫外发散（平滑陷阱）。本项目反转运算次序，建立**“先保离散精确代数结构，最后取同步极限（Structure Before Limit）”**的九层全栈架构：

1. **共享算力预算与原生双曲性 (`Core/`)**：在全体素数 \(\mathbb{P}\) 生成的双分支自由阿贝尔群上施加共享凯莱字长预算 \(L(x) + L(w) \le B\)。无需预设非阿贝尔曲率，双曲坐标叶状结构（径向等积双曲线 \(xw\) 与角向等比射线 \(x/w\)）及图论干涉天花板 \(C(x,w) \le \min(L(x), L(w))\) 从资源竞争中自然涌现，严格锁定完美相消仅能发生于预算平分扇区 \(\sigma = 1/2\)。
2. **离散凯莱-克利福德环面与无 \(i\) 自旋 (`Torus/`)**：引入奇数阶模周期 \(\mathbb{Z}_{2B+1}\)（无二阶挠元，使开平方化为精确整数次幂 \(x^{B+1}\)，彻底消除无理数与黎曼叶歧义）与原生辛对合 \(J(x,w)=(w, x^{-1})\)（\(J^2 = \ominus \mathrm{Id}\)），消除捏缩奇点并内生导出费米子 \(4\pi\) 莫比乌斯自旋双重遍历同调。
3. **素数基底有理对数、常数三元组与预极限域闭合 (`Valuation/`)**：
   - 利用素数显式构造性 \(\mathbb{Z}\)-基底（无需 Hamel 基与选择公理）、有理凯莱旋子 \(R_1(\tau)\) 及双曲鞋带行列式面积，定义**构造性常数三元组 \((\tilde{e}_B, \tilde{\pi}_B, \tilde{\gamma}_B)\)** 与有理离散对数 \(\operatorname{DLog}_B : (\mathbb{Q}_{>0}, \times) \to (\mathbb{Q}, +)\)；
   - **2D 调和 2-上循环 (`HarmonicCocycle`)**：不依赖先验 \(\ln\)，直接以梯形调和势 \(\tilde{H}_n = H_n - \frac{1}{2n}\) 在乘性半群上的同态缺陷定义 \(\gamma(x, w) = \tilde{H}_x + \tilde{H}_w - \tilde{H}_{xw}\) 及对角线有理欧拉常数 \(\tilde{\gamma}_B = \gamma(B, B)\)；通过高斯首尾配对与离散阿基米德抛物线求和零微积分证出精确 `1/12` 伯努利加细界、严格单调性、全局纯有理准同态界 \(\frac{1}{2} \le \gamma(x,w) < \frac{37}{64} < \frac{7}{12}\) 及 \(\sigma = 1/2\) 二阶曲率唯一极小性；
   - 借助切比雪夫素数定理与孤立 \(q\)-进极点证明 \(\operatorname{DLog}_B\) 在任意有限预算 \(B \ge 1\) 下**严格满射到 \(\mathbb{Q}\)**，在取极限之前即获得精确商域同构 \(\mathcal{F}_B \cong \mathbb{Q}[X]/(X^2+1)\) 与**精确离散欧拉恒等式**。
4. **视界外代数通量、超越数判据与预极限消奇点 (`Horizon/`)**：
   - **二维乘性戴德金完备化**：纯通过有理序比较枚举有限波前多胞体 \(V_B^{\mathrm{fin}}\)，构造单调嵌套的双曲扇形盒并证明极限锁定定理；
   - **预极限奇点消除与奇 Zeta 维数阶梯**：通过有理高斯-欧拉算子 \(\Gamma_B(s)\) 在赋值前多项式约分消除 \(0 \times \infty\) 反射奇点；通过中心阶乘裂项势 \(T_r(n)\) 导出 \(\zeta(3), \zeta(5)\) 的 \(O(4^{-B})\) 严格嵌套有理上下界（内生涌现截断 \(\zeta(2)\) 权重）；
   - **视界三分律与外代数通量 \(\Omega_M\)**：以跨视界高阶外代数楔积 \(\Omega_M \in \bigwedge^{M+1}\mathbb{Z}^{M+1} \cong \mathbb{Z}\) 将数的代数复杂度几何化——机器验证有理数在 \(M=1\) 坍缩、二次代数数（佩尔-凯莱波前 \(\sqrt{m^2+1}\)）在 \(M=1\) 持续喷发通量而在 \(M=2\) 精确秩坍缩，由整数离散间隙导出构造性超越数通用判据（引理 A），并构建 \(\ln 2\) 的分母压缩波前；
   - **无除法 Hermite-Euler 波前 (`ExpWavefront`)**：基于纯整数多项式与无除法 Hasse 导数，构造精确 Hermite 矩阵，利用模对角线准则证明任意阶 \(M \ge 1\) 下外代数通量的持续喷发。
5. **有理克利福德几何代数与精确幺正动力学 (`Clifford/`)**：
   - **射影圆周群律与离散三角学**：构建覆盖南极点的齐次射影旋子与预算复合有理三角函数 \((\cos_B, \sin_B)\)，在任意有理参数下零漂移满足 \(\cos_B^2 + \sin_B^2 \equiv 1\)；
   - **克利福德几何积与无 \(i\) 泡利旋量**：在纯 \(\mathbb{Q}\) 上建立平面克利福德代数 \(\mathrm{Cl}_{2,0}(\mathbb{Q})\) 与三维泡利代数 \(\mathrm{Cl}_{3,0}(\mathbb{Q})\)（由三维体积伪标量 \(I_3 = \sigma_1\sigma_2\sigma_3\) 内生导出 \(I_3^2 = -1\)），实现完全无需平方根的 \(\mathrm{Spin}(2)/\mathrm{Spin}(3)\) 双重覆盖三明治旋转；
   - **零主元 \(O(n^3)\) 舒尔求逆与离散诺特定理**：利用严格增生不变量实现零行交换、零选择公理的 \(O(n^3)\) 分块 LDU 矩阵求逆 `schurInv`，构造任意维无 \(i\) 算子凯莱演化 \(U(\tau) = (I - \tau J H)(I + \tau J H)^{-1}\)，无条件证明任意步数下的**绝对概率守恒**与**精确离散诺特荷/能量守恒**。
6. **构造性量子物理重构与无重整化场论引擎 (`Physics/`)**：
   全程告别形式虚数 \(i\)、无理平方根与 \(\infty - \infty\) 紫外抵消项，在纯 \(\mathbb{Q}\) 上重构四大基础量子模型：
   - **有理玻恩定则与 Hopf–Bloch 同变性 (`BornBudget`)**：将双分支预算配分 \(\sigma_x + \sigma_w = 1\) 对接量子测量概率，证明 \(\|\mathbf{S}(\psi)\|^2 = \|\psi\|^4\) 与 \(\mathrm{SU}(2) \to \mathrm{SO}(3)\) 精确凯莱-罗德里格斯同变性；
   - **有限预算克利福德谐振子 (`CliffordOscillator`)**：在奇数维空间 `CVec (2B + 1)` 上建立无 \(\sqrt{n}\) 的 Bargmann–Fock 有理升降算符，证明 \(\operatorname{Tr}[a_B, a_B^\dagger] \equiv 0\)、精确半整数能谱与紫外有限真空总迹 \((2B^2 + B)\omega\)；
   - **无 \(i\) 相对论狄拉克旋量与 \(4\pi\) 自旋干涉仪 (`DiracSpinor`)**：机器证明无根号质能色散恒等式 \(H_{\mathrm{Dirac}}^2 = (|\mathbf{p}|^2 + m^2)I_4\)、螺旋度守恒、闭式有理颤动及 \(2\pi\) 相消 / \(4\pi\) 复原马赫-曾德尔干涉仪；
   - **预极限圈图代数与无减除渐近自由 RG 流 (`FiniteLoopRG`)**：以双曲鞋带圈和重构二维吸引 \(\delta\)-势量子散射，证明精确离散 RG 半群律、纯有理渐近自由与无抵消项 \(O(1/B^2)\) 收敛性。
7. **纯有理椭圆曲线算术几何、全链路 BSD 引擎与 `Sym²` 层析反演 (`Elliptic/`)**：
   在不引入实数 \(\mathbb{R}\)、复数 \(i\)、欧拉常数 \(\gamma\)、浮点及 `noncomputable` 的前提下，建成解析区间与离散同调**双轨并进**的完整 BSD 算术引擎：
   - **整模型、Silverman 认证区间调节子与无根号实周期 (`WeierstrassModel` / `WavefrontHeight` / `RatInterval` / `RationalAGM` / `RealPeriod` / `PeriodCerts`)**：完备实现整系数弦切群律、带二进向外粗化（`coarsen` / `coarsenPos`）的严格区间算术、Silverman (1990) 2 倍归一化误差包络区间调节子 `regulatorBox`，以及纯 `norm_num`（零 `ofReduceBool`）认证的四条基准曲线实周期 \(\Omega_E\) 区间；
   - **全链路有理区间 BSD 解析轨 (`LocalFrobenius` / `PreLimitLSeries` / `HigherWeightKernels` / `Probes/BSD_probe2.lean`)**：实现有限域点计数 \(a_p\)、Hecke 递推 \(a_n\)、Kodaira 玉河数 \(\prod c_p\)、无 \(\gamma\) 欧拉几何网格高阶权核（\(G_0=e^{-x}, G_1=E_1, G_2\)）与无条件 Hasse 尾项界；端到端实测将 `11.a1` (\(r=0, |\Sha|=1\))、`571.a1` (\(r=0, |\Sha|=4\))、`37.a1` (\(r=1, |\Sha|=1\)) 与 `389.a1` (\(r=2, |\Sha|=1\)) 的 \(|\Sha|_{\mathrm{an}}\) 严格锁死在**仅含唯一整数**的有理区间内，并验证 \(\lambda\)-不变性模性自检（`gap = 0`）；
   - **纯内核离散同调精确轨与 `Sym²` 盲层析反演 (`ModularSymbols` / `MazurTateMoments` / `Sym2Tomography` + 独立证书 `Cert571a1` / `Cert389a1` / `Cert389a1Sym2`)**：基于 `FastTree` \(O(\log N)\) 内核查询与 Merel–Heilbronn 算子，以零区间、零 `native_decide` 的纯内核归约精确证出 `|Ш(11.a1)| = 1`、`|Ш(571.a1)| = 4`、`L(389.a1, 1)/Ω = 0`（合围锁死解析秩 \(r_{\mathrm{an}}=2\)）及单位克利福德鞋带双向量 \(\psi^+\wedge\psi^- = 1\)；进一步证出普适 \(\operatorname{Sym}^2\) Veronese \(4\times 4\) 秩-3 坍缩定理与无根号四素数交比线性反演 \(X_k = (1 + A_k - B_k)/2\)，并在 `389.a1` 上纯内核认证 \(\mathbb{F}_3\) 共线检测与 \(\mathbb{F}_5\) 参考标架。
8. **可计算表达式代数、差分上同调与经验证符号裂项引擎 (`Expr/`)**：
   彻底绕开 Mathlib 基于 `Finsupp` 的不可计算 `Polynomial`/`RatFunc`，从零手搓六层 100% 可计算表达式代数引擎，在**不取 \(B \to \infty\) 极限**的预极限表达式层建立离散 Kolchin–Ostrowski 理论与 Hermite–Karr 符号裂项器：
   - **可计算多项式与有理函数域 (`QPoly` / `QRatFunc`)**：基于规范尾零裁剪列表、递归柯西根界与无燃料欧几里得除法构建 \(\mathbb{Q}[B]\)，再以 Bézout `xgcd`（零 UFD 依赖）构造规范约分域 \(\mathbb{Q}(B)\)、证明渐近序列恒等定理与差分核常数性（\(\Delta f = 0 \iff f = \text{const } c\)）；
   - **轨道洛朗主部、离散斯托克斯定理与 \(3\times 3\) 对角指纹 (`LaurentOrbit` / `WavefrontFingerprints`)**：建立可计算形式幂级数 \(\mathbb{Q}[[T]]\) 单位求逆 `invSeries`、任意有理点洛朗主部提取 `laurentCoeff` 与有限窗口轨道泛函 `orbitalResidue`，证毕**离散斯托克斯定理** \(\operatorname{Orb}_{c+\mathbb{Z}, k}(\Delta R) \equiv 0\)，并在 \(\{\Delta\tilde{H}_B, \Delta_B\gamma(B,p), \Delta\zeta_B(k)\}\) 上精确实现上三角对角化与模 \(\Delta\mathbb{Q}(B)\) 线性独立；
   - **双强归纳差分消元、联合代数独立主定理与自认证裂项器 (`DiffElimination` / `VerifiedTelescoper`)**：以 `(D, countNonzero)` 双强归纳证毕离散 Kolchin–Ostrowski 消元定理，导出**无穷波前表达式族 \(\{\tilde{H}_B\} \cup \{\gamma(B,p)\}_{p \in \mathbb{P}} \cup \{\zeta_B(k)\}_{k \ge 2}\) 在 \(\mathbb{Q}(B)\) 上的严格联合代数独立性**、素数上循环 \(\gamma(B,p)\) 的表达式超越性以及偶 Zeta 预极限非简并性（\(5\zeta_B(4) - 2\zeta_B(2)^2 \not\equiv 0\)）；并交付 `#eval` 可执行的自认证 Hermite–Karr 全息分解与有理原函数求解器 `solveHolographicDecomp`。
9. **外部经典连续统贯通桥与原生精确量子实验室 (`Bridge/` & `QuantumDemos/`)**：
   - 在物理隔离的 `Bridge/` 模块中，无条件证明 \(\operatorname{DLog}_B \to \operatorname{Real.log}\)、\(\tilde{e}_B \to e\)、**\(\tilde{\gamma}_B \to \gamma\)（欧拉常数）**；通过纯有理 2-上循环与 1/12、1/120 伯努利裂项，严格从上下两侧夹逼经典 \(\gamma\)（`RealEulerGammaBridge.lean`）；有理裂项上下界严格卡死经典 \(\zeta(3), \zeta(5)\)、持续外代数通量导出 `Irrational` 与 `Transcendental ℚ α`，并完成 \(\ln 2\) 无理性的全链条贯通证明（`Log2Irrational.lean`）；
   - **自然底数 \(e\) 的经典超越性贯通 (`ExpTranscendental`)**：结合持续通量与拉格朗日余项，无条件机器证明经典 `Real.exp 1` 的无理性与超越性（`Transcendental ℚ`），完成视界三分律的第三极；
   - 在可执行实验室 `QuantumDemos/` 中，将无 \(i\) 算子凯莱变换编译为原生 C + GMP 二进制程序，展示百万步零浮点幺正漂移的量子演化。

---

## ⚖️ 公理基石说明：计算纯净性现状与「纯 ZF（无 AC）」演进路线

本项目在逻辑基础与形式化工程上确立了明确的**近期铁律**与**远期公理重构目标**：

### 1. 我们的终极逻辑目标：`ZF`（经典排中律 `LEM`，但彻底剔除选择公理 `AC`）
- **保留排中律（\(P \lor \neg P\)）**：接受经典二值逻辑在命题真值判定上的清晰性；
- **拒绝选择公理（AC）**：严格拒绝非构造性 Hamel 基、Zorn 引理等无穷任意选择黑盒，所有基底、测度、行列式、矩阵求逆、多项式/有理函数代数、椭圆曲线实周期与模符号同调均由显式确定性算法给出。

### 2. 当前 Lean 4 工程现状：100% 算法可计算，证明层物理隔离外部 `Real`
- ✅ **可计算内核层（由 `Compute/AxiomAudit.lean` 守护）**：主入口 `ConstructiveContinuum.lean` 汇总的全部八大内生模块（`Core`、`Torus`、`Valuation`、`Horizon`、`Clifford`、`Physics`、`Elliptic`、`Expr`）**严禁使用 `noncomputable`、`Real`、`Complex`、`Float` 与 `native_decide`**。
- 🔒 **外部对照隔离区（`Bridge/`）**：仅在独立隔离的 `ConstructiveContinuum/Bridge/` 目录（不被主入口导入）中引用 `Mathlib` 的 `Real` 与 `Polynomial ℚ`，用于与经典数学定义对齐。
- ⚡ **重型纯内核证书隔离（`Cert571a1` / `Cert389a1` / `Cert389a1Sym2`）**：为了保证日常 `lake build` 秒级响应，三个大导子纯内核离散同调/层析证书文件**未导入根入口 `ConstructiveContinuum.lean`**，作为独立叶子目标按需编译验证（均零 `sorry`、零 `native_decide`，详见下方快速开始与硬件基准）。
- ⚠️ **证明层隐式传递说明**：部分定理调用了 `Mathlib4` 基础数论/有限集引理，因此 `#print axioms` 仍会看到 `Mathlib4` 底层传递的 `Classical.choice`（源于 `Mathlib4` 以 `choice` 经 Diaconescu 定理导出排中律）。长期愿景是逐步以规范有序列表与独立 `LEM` 原语完成底层去 `AC` 重构。

---

## 🏗️ 仓库结构与完成状态 (Repository Layout & Status)

目前核心八层内生构造性库、经典实数贯通桥、三大椭圆曲线独立重型纯内核证书以及原生精确量子演化实验室均已实现 **`0 error, 0 warning` 全量编译通过**：

```text
wavefront-2d/
├── .github/workflows/                -- CI 自动构建、缓存管理与版本发布流水线
├── lakefile.toml                     -- Lake 工程配置（核心数学库 + qm-lab 原生二进制构建）
├── lean-toolchain                    -- Lean 4 版本锁定（启用 module 系统）
├── ConstructiveContinuum.lean        -- 核心库根入口（导出 8 大内生层；不含重型独立 Cert* 模块）
├── QuantumMain.lean                  -- 原生 CLI 可执行总入口（导出 public def main）
│
├── ConstructiveContinuum/            -- 【核心形式化数学、物理、算术几何与表达式代数库 ✅】
│   ├── Core/                         -- [第1层] 离散算力底座与共享预算几何 ✅
│   │   ├── PrimeVec.lean             -- 素数生成自由阿贝尔群（显式可计算支撑集）与正有理数求值
│   │   ├── WordMetric.lean           -- 凯莱字长度量 L(x)、离散间隙刚性 (L < 1 ↔ x = 1) 与 Gromov 抵消
│   │   └── SharedBudget.lean         -- 共享预算滤过 V_B、配分扇区 Ω_B、残余下界与完美抵消定理
│   │
│   ├── Torus/                        -- [第2层] 离散克利福德环面与内生自旋 ✅
│   │   ├── OddModular.lean           -- Z_{2B+1} 奇数阶圆周、无 2-挠精确整数开方与 [q, u] 正交双射
│   │   ├── MobiusSpin.lean           -- 视界跨越 +B → -B 符号翻转与费米子 2π/4π 自旋同调
│   │   └── SymplecticJ.lean          -- 无 i 辛对合 J(x,w)=(w,x⁻¹)、J² = ⊖Id 及预算均分不变性
│   │
│   ├── Valuation/                    -- [第3层] 外代数测度、常数三元组与预极限域 ✅
│   │   ├── Shoelace.lean             -- ℚ² 二阶楔积行列式、鞋带面积算子与有理凯莱旋子 R₁(τ)
│   │   ├── TwinConstants.lean        -- 有理自然底数与圆周率 (e_B, π_B) 的几何/级数等价性与正定基准
│   │   ├── HarmonicLog.lean          -- 构造性整数素因子分解 (ofPosNat, dEVec) 与双曲鞋带对数 wtLog
│   │   ├── HarmonicCocycle.lean      -- 梯形调和势 H̃_n、2D 调和 2-上循环 γ(x,w)、有理欧拉常数 γ̃_B 与 1/12 精确界
│   │   ├── LogCalibration.lean       -- 对称配对 1/(8B²) 精化界、wtLog(e_B) > 0、归一化 dLog 与哈尔测度
│   │   ├── ChebyshevPole.lean        -- 基于切比雪夫定理的孤立 q^M 极点构造
│   │   ├── DiscreteLog.lean          -- 裴蜀子群满射判据与预极限严格满射主定理 (dLog_B(ℚ_{>0}) = ℚ)
│   │   └── PreLimitField.lean        -- 无 i 平面域 RatComplex、分辨率商域 F_B 与精确离散欧拉恒等式
│   │
│   ├── Horizon/                      -- [第4层] 视界外代数通量、超越数判据与预极限消奇点 ✅
│   │   ├── Dedekind2D.lean           -- 有限波前多胞体 V_B^{fin} 枚举、纯序比较 Oracle2D 与双曲扇形盒
│   │   ├── DiscreteGamma.lean        -- 有理高斯-欧拉算子 Γ_B(s) 与 0×∞ 反射奇点多项式消除
│   │   ├── TelescopingKernel.lean    -- 中心阶乘核 P_r(n)、有理裂项势 T_r(n) 与对角线二项式恒等式
│   │   ├── ZetaLadder.lean           -- ζ(3), ζ(5) 有理逼近子、O(4⁻ᴮ) 精确余项与严格戴德金间隙
│   │   ├── ExteriorFlux.lean         -- 自包含拉普拉斯外积 Ω_M、无 AC 超平面秩坍缩与离散间隙排斥
│   │   ├── HorizonTrichotomy.lean    -- 视界三分律构造验证：有理数 M=1 坍缩 vs 佩尔代数数 M=2 坍缩
│   │   ├── Log2Wavefront.lean        -- ln 2 跨壳层分母压缩波前与有理外代数通量构造
│   │   └── ExpWavefront.lean         -- 无除法 Hasse 导数、Hermite 整数波前与任意阶持续外代数通量证明
│   │
│   ├── Clifford/                     -- [第5层] 有理克利福德代数与精确幺正运动学 ✅
│   │   ├── CayleyRotor.lean          -- 射影/仿射凯莱旋子群律、离散三角函数 (cos_B, sin_B) 与零漂移恒等式
│   │   ├── GeometricProduct.lean     -- Cl_{2,0}(ℚ) 与三维无 i 泡利代数 Cl_{3,0}(ℚ)、无根号三明治旋转
│   │   ├── SchurInverse.lean         -- 无 AC、零主元 O(n³) 舒尔分块求逆 schurInv 与严格增生不变量
│   │   └── ExactUnitary.lean         -- 任意维无 i 算子凯莱演化 U(τ, H)、严格幺正性与精确离散诺特守恒
│   │
│   ├── Physics/                      -- [第6层] 构造性量子物理重构与无重整化场论引擎 ✅
│   │   ├── BornBudget.lean           -- 预算配分玻恩定则、有理 Hopf–Bloch 纤维化与 SU(2)→SO(3) 同变性
│   │   ├── CliffordOscillator.lean   -- (2B+1) 维无根号谐振子、零迹对易子、精确零点能与有限真空迹
│   │   ├── DiracSpinor.lean          -- 无 i 三维狄拉克算子、螺旋度守恒、闭式颤动与 2π/4π 马赫-曾德尔干涉
│   │   └── FiniteLoopRG.lean         -- 二维吸引 δ-势圈和、精确离散 RG 半群律、渐近自由与无抵消项收敛
│   │
│   ├── Elliptic/                     -- [第7层] 纯有理椭圆曲线算术几何、BSD 全链路与 Sym² 层析 ✅
│   │   ├── WeierstrassModel.lean     -- 广义整模型、Tate 合冲、精确弦切群律、加权射影三元组与基准曲线库
│   │   ├── WavefrontHeight.lean      -- 双轨高度配对、外积调节子与 Silverman 2× 认证误差区间 regulatorBox
│   │   ├── RatInterval.lean          -- 经验证有理区间算术、二进向外粗化 (coarsen/coarsenPos) 与二分隔离
│   │   ├── RationalAGM.lean          -- 无根号海伦开方、有理区间高斯 AGM 与双轨 π 夹逼 ((3,4,5) 凯莱旋子)
│   │   ├── RealPeriod.lean           -- 二倍除判别式分解 (Δ>0 → c₄>0)、驻点屏障实根隔离与无 i 实周期引擎
│   │   ├── PeriodCerts.lean          -- 零 ofReduceBool 纯 norm_num 四曲线实周期 Ω_E 区间证书
│   │   ├── LocalFrobenius.lean       -- 局部约化分类、O(p log p) 有限域数点 a_p、Hecke 递推 a_n 与玉河数 c_p
│   │   ├── PreLimitLSeries.lean      -- ModularCurveSpec、r=0 完整指数引擎与高秩 HigherWeightOracle 接口
│   │   ├── HigherWeightKernels.lean  -- 无 γ 欧拉几何网格核 (E₁, G₂)、无条件 Hasse 尾界与 λ-不变性自检
│   │   ├── ModularSymbols.lean       -- FastTree O(log N) 内核查询、Merel–Heilbronn 算子与 11.a1(|Ш|=1) 精确证毕
│   │   ├── MazurTateMoments.lean     -- 100% 结构化欧几里得连分数模符号求值器与 Mazur–Tate 规范矩 (M₀,M₁,M̃₂)
│   │   ├── Sym2Tomography.lean       -- 普适 Sym² Veronese 4×4 秩-3 坍缩定理、无根号交比反演与内核严格 CRT 算子
│   │   ├── BSDCerts.lean             -- [独立证书] 唯一整数/平方数区间锁死引理与 BSD 证书汇总
│   │   ├── Cert571a1.lean            -- [独立重型证书 🔒] 亏格 47 纯内核零区间精确证毕 |Ш(571.a1)| = 4
│   │   ├── Cert389a1.lean            -- [独立重型证书 🔒] 秩 2 曲线 389.a1 双闭链本征、L/Ω = 0 与 ψ⁺∧ψ⁻ = 1
│   │   └── Cert389a1Sym2.lean        -- [独立重型证书 🔒] 389.a1 纯内核 Sym² 共线检测 (𝔽₃) 与非退化标架 (𝔽₅)
│   │
│   ├── Expr/                         -- [第8层] 可计算表达式代数、差分上同调与经验证符号裂项引擎 ✅
│   │   ├── QPoly.lean                -- 规范尾零裁剪 ℚ[B]、递归柯西根界、求值外延性、泰勒移位与无燃料带余除法
│   │   ├── QRatFunc.lean             -- 基于 Bézout xgcd 的规范有理函数域 ℚ(B)、渐近恒等定理与差分核常数性
│   │   ├── LaurentOrbit.lean         -- 可计算形式幂级数 ℚ[[T]] 单位求逆、洛朗主部提取、轨道泛函 Orb 与离散斯托克斯定理
│   │   ├── WavefrontFingerprints.lean-- ΔH̃_B / Δγ(B,p) / Δζ_B(k) 步长对齐、3×3 对角轨道指纹矩阵与模 Δℚ(B) 线性独立
│   │   ├── DiffElimination.lean      -- 可计算多指标二项式展开、差分扭转算子 sigmaPoly 与双强归纳 Kolchin–Ostrowski 消元
│   │   └── VerifiedTelescoper.lean   -- 联合代数独立主定理、γ(B,p) 超越性、偶 Zeta 预极限非简并与 #eval自认证 Hermite–Karr 裂项器
│   │
│   ├── Bridge/                       -- [隔离边界层] 对接 Mathlib 经典 ℝ 与超越数定义 ✅
│   │   ├── RealLogBridge.lean        -- 证明 wtLog 实对数夹逼、e_B → exp(1) 及 dLog_B(x) → Real.log(x)
│   │   ├── RealEulerGammaBridge.lean -- 欧拉常数贯通定理：证明 γ̃_B 收敛并以 1/12 及 1/120 伯努利裂项严格夹逼经典 γ
│   │   ├── RealZetaBridge.lean       -- N → ∞ 贯通定理：证明 Z^(3), Z^(5) 严格卡死经典实数级数 ζ(3), ζ(5)
│   │   ├── RealTranscendenceBridge.lean -- 引理 A 贯通桥：持续外代数通量导出 Irrational 与 Transcendental ℚ α
│   │   ├── Log2Irrational.lean       -- 基于 Log2Wavefront 的经典无理性 Irrational (Real.log 2) 贯通证明
│   │   └── ExpTranscendental.lean    -- 经典自然底数 e 的超越性贯通证明 (Transcendental ℚ (Real.exp 1))
│   │
│   └── Compute/                      -- [库内验证与公理审计台] ✅
│       ├── AxiomAudit.lean           -- 核心计算层零 noncomputable / 零 Real 守护见证
│       └── EvalBench.lean            -- 编辑器内轻量级 #eval 精确大有理数基准抽检
│
├── Probes/                           -- 【独立轻量级实验与全链路数值探针（不纳入核心库）】
│   ├── BSD_probe.lean                -- 早期轻量实周期与 Rank-0 BSD 探针
│   ├── BSD_probe2.lean               -- 四曲线 (11.a1/571.a1/37.a1/389.a1) 端到端全区间 BSD 与模性自检探针 ✅
│   └── EulerGammaLab.lean            -- 欧拉-马歇罗尼常数 γ 的鞋带与外代数通量实验探针
│
├── QuantumDemos/                     -- 【原生可执行量子计算实验室（编译为 C + GMP 二进制程序）】
│   ├── Common/
│   │   ├── ExactMatrix.lean          -- 精确有理矩阵/向量算术与凯莱求逆引擎 ✅
│   │   └── FloatBaseline.lean        -- 传统 IEEE-754 浮点积分对照组（展示非幺正模长漂移） ✅
│   └── Demo1_ZeroDriftUnitary.lean   -- [运动学演示] 深层量子演化：1/1 绝对概率守恒 vs 浮点幺正崩溃 ✅
│
├── paper/                            -- [LaTeX] 学术论文源码、分节源码与编译成品
├── discussion/ & drafts/ & specs/    -- 研究笔记（含 1218Note_Rank2_Sym2_Tomography.md）与推导手稿
└── scripts/                          -- [Python + uv] 稀疏零空间离线探寻脚本 (solve_571.py, solve_389_pair.py) 与文献工具
```

---

## 📊 高阶应用层核心模块与定理速查 (Module & Theorem Reference)

### A. 构造性量子物理与无重整化引擎 (`Physics/`)

| 模块文件 | 核心构造 / 物理算子 | 代表性形式化定理与物理定律 |
| :--- | :--- | :--- |
| **`BornBudget.lean`** | `budgetShareX/W`, `bornUp/Down`, `hopfBloch`, `zeemanHam` | `normSq3_hopfBloch` (\(\|\mathbf{S}\|^2=\|\psi\|^4\))、`clifford_equator_iff` (\(\sigma=\frac{1}{2} \iff S_z=0\))、`hopfBloch_cayleyUnitary` (\(\mathrm{SU}(2)\to\mathrm{SO}(3)\) 精确同变)、`rabi_precession_conservation` |
| **`CliffordOscillator.lean`** | `raiseOp`, `lowerOp`, `oscHam B ω` (`dim = 2B+1`) | `comm_lower_raise_eq` (\(\operatorname{Tr}[a,a^\dagger]=0\))、`zero_point_spectral_gap` (\(\langle H_B\rangle \ge \frac{\omega}{2}\|\psi\|^2\))、`matTrace_oscHam` (真空总迹 \(=(2B^2+B)\omega\)) |
| **`DiracSpinor.lean`** | `diracHam p m`, `diracSpin`, `mzSplitter`, `mzInterferometer` | `diracHam_sq` (\(H_{\mathrm{Dirac}}^2=(|\mathbf{p}|^2+m^2)I_4\))、`dirac_helicity_and_norm_conserved`、`dirac_zitterbewegung_exact`、`fermionic_2pi_4pi_interferometry` |
| **`FiniteLoopRG.lean`** | `loopBubble`, `runningCoupling`, `renormTInv`, `boundStateTInv` | `invCoupling_semigroup` (精确离散 RG 群律)、`runningCoupling_strict_anti` (纯有理渐近自由)、`bareTInv_eq_renormTInv`、`boundStateTInv_refinement_bound` (\(\le \frac{1}{8B^2}\)) |

### B. 纯有理椭圆曲线算术几何、BSD 全链路与 `Sym²` 层析 (`Elliptic/`)

| 模块文件 | 核心构造 / 算子 | 代表性形式化定理与证书 |
| :--- | :--- | :--- |
| **`WeierstrassModel.lean`** | `WeierstrassModel`, `Point.add`, `zsmulPoint`, `WeightedTriple` | `c₄_cube_sub_c₆_sq` (\(1728\Delta=c_4^3-c_6^2\))、`OnCurve.add`、`pt11a1_tors_order5`、`pt389a1_gen1_add_gen2` |
| **`WavefrontHeight.lean`** | 主轨 `hTate`/`regulator`；高速轨 `fastLog`/`regulatorFast`；全区间 `silvermanBound`/`regulatorBox` | `hTate_iterDbl`、`regulator_eq_zero_of_ortho`、`regulator_curve37a1_one_one` (`= 1/8`)、`regulatorFast_curve389a1_pos`、`regulatorBox_valid` |
| **`RatInterval.lean` & `RationalAGM.lean`** | `RatInterval`, `coarsen`, `coarsenPos`, `bisect*`, `sqrtBox`, `agmBox`, `piBox`/`piBoxFast` | `subinterval_coarsen`、`PosValid.coarsenPos`、`sqrtBox_spec`、`piBox_width_le` (\(\le 4/B^2\))、`cayleyRotor_half_mul_third` |
| **`RealPeriod.lean` & `PeriodCerts.lean`** | `twoDivPoly`, `isolateUniqueRoot`/`isolateThreeRoots`, `realPeriodBoxFast`, 归约宏 `cert_period` | `twoDivPoly_disc_eq` (\(\operatorname{disc}=16\Delta\))、`c₄_pos_of_disc_pos`；四曲线零 `ofReduceBool` 实周期区间证书 |
| **`LocalFrobenius.lean`** | `reductionType`, `countPointsFp`, `ap`, `an`, `tamagawaProduct`, `hasseRotorBox` | `hasse_double_angle_unit_norm`、`curve11a1_tamagawa` (`= 5`)、`curve571a1/37a1/389a1_tamagawa` (`= 1`)、`curve389a1_an_prefix` |
| **`PreLimitLSeries.lean` & `HigherWeightKernels.lean`** | `expNegBox`, `lValueRank0Box`, `bsdShaQuotientRank0Box`, `HigherWeightOracle`, `expInt1GeomBox`, `mellinG2GeomBox`, `bsdShaQuotientBox`, `scaleResonanceGapRank2` | `benchmark_semistable_rootNumbers` (\(W_E=a_N\))、`spec389a1_first_deriv_zero`、`safeOneSubRatio_pos`、`bsdShaQuotientBox_posValid` |
| **`ModularSymbols.lean`** | `FastTree`, `heilbronnMerelNat`, `isManinPlusCocycleArr`, `isNonEisensteinHeckeEigenArr`, `ExactRank0Cert` | `period_ratio_scale_invariant`、`lOverOmega_11a1_exact` (`= 1/5`)、`exactSha_11a1_eq_one` (`= 1`) |
| **`MazurTateMoments.lean` & `Sym2Tomography.lean`** | `evalModSym`, `canonicalMoments`, `sym2DetSqEntry`, `twoPrimeSymEntry`, `blindProjectiveDir` | `veronese4x4_det_eq_zero` (普适 \(\operatorname{Sym}^2\) 秩-3 坍缩)、`anharmonic_slope_recovery` (\(X = \frac{1+A-B}{2}\))、`twoPrimeOuterRun_add`、`cert_11a1_mt_p5/p7` |
| **`Cert571a1.lean`** *(独立 🔒)* | `cocycle571a1Arr` (`572` 维), `cert571a1Modular` (\(\ell \in \{2,3,5,7\}\)) | `lOverOmega_571a1_exact` (`= 4`)、`exactSha_571a1_eq_four` (**纯内核精确证毕 `= 4`**) |
| **`Cert389a1.lean`** *(独立 🔒)* | `isManinMinusCocycleArr`, `cocycle389a1PlusArr`/`MinusArr`, `cocycleWedgeAt` | `lOverOmega_389a1_zero` (**精确零阶消没 `= 0`**)、`cliffordWedge_389a1_unit` (**\(\psi^+\wedge\psi^- = 1\)**) |
| **`Cert389a1Sym2.lean`** *(独立 🔒)* | 按素数对拆分的纯内核 CRT `Sym²` 证书 | `cert_389a1_sym2_mod3_collinearity` (\(\mathbb{F}_3\) 共线检测)、`cert_389a1_sym2_mod5_frame` (\(\mathbb{F}_5\) 非退化标架) |

### C. 2D 调和上循环与可计算表达式代数引擎 (`Valuation/HarmonicCocycle` & `Expr/`)

| 模块文件 | 核心构造 / 算子 | 代表性形式化定理 |
| :--- | :--- | :--- |
| **`HarmonicCocycle.lean`** | `trapH`, `shoelaceLog`, `harmonicCocycle`, `dEulerGamma` | `harmonicCocycle_assoc` (精确 2-上循环律)、`trapSum_scale_bounds_twelfth` (精确 `1/12` 界)、`dEulerGamma_lt_succ`、`harmonicCocycle_rational_bounds` (\(\frac{1}{2} \le \gamma < \frac{37}{64}\))、`equipartition_curv2_min` (\(\sigma=\frac{1}{2}\) 极小性)、`harmonicCocycle_succ_left_partialFrac` |
| **`QPoly.lean`** | `QPoly`, `eval`, `rootBound`, `taylorShift`, `divMod` | `eq_zero_of_eventually_eval_zero` (多项式恒等定理)、`eq_of_eval_eq`、`instCommRing`/`instIsDomain`、`divMod_eq`、`mod_spec` |
| **`QRatFunc.lean`** | `QPoly.xgcd`, `QRatFunc`, `mkRat`, `linPow`, `shiftBy`, `delta` | `eq_of_mul_eq` (零 UFD 交叉相乘外延性)、`mul_inv_cancel`、`eq_iff_eventually_eval_eq`、`delta_eq_zero_iff` (\(\Delta f = 0 \iff f = \text{const } c\)) |
| **`LaurentOrbit.lean`** | `QSeries`, `invSeries`, `laurentCoeff`, `orbitalResidue` | `invSeries_mul_cancel`、`laurentCoeff_shiftBy`、`laurentCoeff_linPow`、`orbitalResidue_delta_eq_zero` (**离散斯托克斯定理 \(\operatorname{Orb}(\Delta R)=0\)**) |
| **`WavefrontFingerprints.lean`** | `trapHStepRF`, `cocyclePrimeStepRF`, `zetaStepRF`, `wavefrontLinearComb` | `orbital_trapH_int_one` (`+1`)、`orbital_cocyclePrime_prime_one` (`-1/p` 孤立素数轨道荷)、`orbital_zeta_int_order` (`δ_{k,m}`)、`wavefrontBasis_cohom_indep` |
| **`DiffElimination.lean`** | `monomsEq`, `monomsLe`, `subMonoms`, `sigmaPoly`, `countNonzero` | `monomEval_add_eq_subMonoms` (多元二项式定理)、`evalMv_sigmaPoly`、`sigmaPoly_top`/`sigmaPoly_sub_top`、`alg_indep_of_cohom_indep_ratFunc` (**离散 Kolchin–Ostrowski 消元**) |
| **`VerifiedTelescoper.lean`** | `singularProjection`, `telescopingResidual`, `antidiffOnCosets`, `solveHolographicDecomp` | `wavefront_joint_alg_indep_ratFunc`/`_poly` (**联合代数独立主定理**)、`cocyclePrime_transcendental`、`even_zeta_prelimit_nondegenerate` (\(5\zeta_B(4) - 2\zeta_B(2)^2 \not\equiv 0\))、`holographic_decomp_unique`、`not_exact_delta_of_obstruction` |

### D. 视界外代数通量与经典超越数贯通 (`Horizon/` & `Bridge/`)

| 模块文件 | 核心构造 / 算子 | 代表性形式化定理 |
| :--- | :--- | :--- |
| **`ExpWavefront.lean`** | `hermitePoly`, `hermiteEntry`, `expWavefront` | `exteriorFlux_ne_zero_of_mod_diag` (模对角线准则)、`expWavefront_hasPersistentFlux` (任意阶通量持续喷发) |
| **`ExpTranscendental.lean`** | `hermiteRealG`, `tendsto_dE_transcendental_limit` | `hasDerivAt_hermiteRealG` (无积分裂项导数)、`irrational_exp_one` (无理性)、`transcendental_exp_one` (经典超越性证毕) |

---

## 🗺️ 下一阶段开发路线图 (Upcoming Roadmap)

在已完成八层内生核心底座（含 `Valuation/HarmonicCocycle` 常数三元组、`Expr/` 六层可计算表达式代数与经验证 Hermite–Karr 符号裂项引擎、`Elliptic/` 跨秩 \(0, 1, 2\) 解析区间闭环与纯内核证书）与经典贯通桥（含 `Log2Irrational` 及 `ExpTranscendental`）的基础上，后续研发聚焦于三大方向：

- 🚧 **方向 A：多体格点规范场论与原生 CLI 实验室扩展 (`Physics/` & `QuantumDemos/`)**
  - 将 `DiracSpinor`（\(2\pi/4\pi\) 马赫-曾德尔干涉与有理颤动）和 `FiniteLoopRG`（无减除渐近自由重整化流）接入原生 C + GMP 可执行套件 `QuantumDemos/`（`Demo2` & `Demo3`）；
  - 基于奇数阶环 \(\mathbb{Z}_{2B+1}\) 与有理鞋带 Plaquette 作用量，探索无费米子倍增灾难的 \(1+1\) 维格点 Schwinger 规范场模型。
- 🚧 **方向 B：欧拉常数上循环格、经典实数桥与标量极限分母压缩 (`Valuation/` & `Horizon/` & `Bridge/`)**
  - 补全 `Valuation/CocycleLattice.lean`（形式调和零核格的 \(N - \pi(N)\) 维普适生成元与素因子剥离消元算法）；
  - 在 `Log2Wavefront` + `Log2Irrational` 基础上推进高阶 Hermite–Padé 跨壳层波前叠加与分母 \(p\)-进压缩，探索欧拉常数 \(\gamma\) 与高阶奇 Zeta 值 \(\zeta(2k+1)\) 在 `RealTranscendenceBridge` 下的标量无理性/超越性闭环。
- 🚧 **方向 C：椭圆曲线经典实数桥接与高阶层析扩展 (`Bridge/` & `Elliptic/`)**
  - 在隔离边界 `Bridge/` 中补全 `RealPeriod` / `PreLimitLSeries` / `WavefrontHeight` 的区间包含性（Soundness）定理，将端到端有理区间与经典实数 \(L^{(r)}(E, 1), \Omega_E, R_E\) 严格对接；
  - 将 `Sym2Tomography` 推广至更高秩曲线（\(r \ge 3\)）及更多奇素数纤维 \(\ell\)，并利用 `twoPrimeOuterRun_add` 切片机制补充盲反演完整纯内核证书。

---

## 🚀 快速开始 (Quick Start)

### 1. 编译核心构造性库（快速模式）
本项目基于最新 **Lean 4 模块系统** 构建：

```bash
# 拉取预编译的 Mathlib4 缓存（免去本地漫长编译）
lake exe cache get

# 全量编译八层构造性核心库（不含独立重型 Cert* 证书，快速完成）
lake build

# 运行编译后的原生精确量子演化对比实验（零浮点幺正漂移演示）
lake exe qm-lab
```

### 2. 按需验证椭圆曲线重型纯内核证书（零 `native_decide` / 零 `sorry`）
`Cert571a1`、`Cert389a1` 与 `Cert389a1Sym2` 未包含在根入口 `ConstructiveContinuum.lean` 中，可按需独立触发纯内核 `decide` 编译验证（编译完成后 Lake 会自动缓存 `.olean`）：

```bash
# 1. 亏格 47 纯内核零区间精确证毕 |Ш(571.a1)| = 4
lake build ConstructiveContinuum.Elliptic.Cert571a1

# 2. 秩 2 曲线 389.a1 双闭链本征、精确零阶消没 L/Ω = 0 与单位楔积 ψ⁺∧ψ⁻ = 1
lake build ConstructiveContinuum.Elliptic.Cert389a1

# 3. 389.a1 纯内核 Sym² 共线检测 (𝔽₃) 与非退化参考标架 (𝔽₅)
lake build ConstructiveContinuum.Elliptic.Cert389a1Sym2
```

> **实测编译硬件基准**：在 **Intel(R) Core(TM) Ultra 5 125H (1.20 GHz) / 32.0 GB RAM / Intel(R) Arc(TM) Graphics / Windows 11 家庭中文版** 环境下，上述三个独立纯内核证书模块均**不会 OOM**，单模块首次全量编译耗时约 **10 分钟左右**即可 `0 error, 0 warning` 顺利通过。

### 3. 运行四曲线端到端有理 BSD 探针与交互式 `#eval`
运行跨秩 \(r = 0, 1, 2\) 四条经典 BSD 曲线（`11.a1`, `571.a1`, `37.a1`, `389.a1`）的全区间有理探针（全程零 `Float` / 零 `Real`）：

```bash
lake env lean --run Probes/BSD_probe2.lean
```

也可直接在终端通过标准输入抽检任意核心可计算算子：

```bash
lake env lean --stdin << 'EOF'
import ConstructiveContinuum

open ConstructiveContinuum

-- 1. [Horizon & Valuation] ζ(5) 的精确有理上下界，以及构造性常数三元组 (e_10, π_10, γ_3)
#eval (Horizon.zetaApprox5 10 9, Horizon.zetaApprox5 10 10)
#eval (Valuation.dE 10, Valuation.dPi 10, Valuation.dEulerGamma 3)

-- 2. [Expr] 轨道洛朗指纹读出：ΔH̃_B 的整数轨道荷 (+1) 与 Δγ(B, 3) 的孤立素数轨道荷 (-1/3)
#eval (Expr.orbitalResidue 0 1 Expr.trapHStepRF,
       Expr.orbitalResidue (-1 / 3) 1 (Expr.cocycleStepRF 3))

-- 3. [Clifford & Physics] 无根号三维泡利旋量旋转，以及马赫-曾德尔 2π 相消 / 4π 复原干涉仪
#eval Clifford.Cl3.rodriguesCayley (1/2, 1/3, 1/6) (1, 0, 0)
#eval (Physics.mzInterferometer 1 (Physics.spin2 1 0) 0,
       Physics.mzInterferometer 2 (Physics.spin2 1 0) 0)

-- 4. [Elliptic] 秩 2 基准椭圆曲线 389.a1 的无根号 AGM 实周期有理上下界盒
#eval Elliptic.realPeriodBoxFast Elliptic.curve389a1 6
EOF
```

### 4. 可视化与辅助脚本 (Python + uv)
本项目使用 [uv] 管理 Python 环境以运行 `scripts/` 下的辅助工具（注：Lean 形式化证明本身 100% 零 Python 依赖）。

---

## 📄 许可证 (License)

本项目采用**双重许可协议 (Dual Licensing)**：
- **软件代码** (所有 `.lean` 和 `.py` 文件) 采用 **[Apache License 2.0](LICENSE)** 协议。
- **学术文档与图表** (所有 `.tex`, `.pdf` 及图片文件) 采用 **[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)** (知识共享署名 4.0 国际) 协议。

## ✍️ 作者 (Authors)

- **Jingwei Chen** - *Initial work, Foundational Theory & Architecture*
- **AI Assistant (Gemini)** - *Code engineering & Lean 4 formalization support*