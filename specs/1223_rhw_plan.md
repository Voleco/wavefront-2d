
# 右手武器锻造施工蓝图（Stage 0–2 最终定稿）

## 一、 两条工程铁律（防重构、防循环依赖、防不可计算污染）

1. **依赖拓扑严格有向无环（DAG）**：
   现有层序为：`Core (L1)` $\to$ `Torus (L2)` $\to$ `Valuation (L3)` $\to$ `Horizon (L4)` & `Clifford (L5)`。
   - **Stage 0** 涉及离散全纯算子、鞋带面积及 `DLog_B` / `HarmonicCocycle` 曲率验算，统一落盘 **`Valuation/`（L3）**（严禁反向导入 L4/L5）；
   - **Stage 1** 全部为纯 $\mathbb{N}/\mathbb{Z}/\mathbb{Q}$ 双时钟算术与剪枝立方体复形拓扑，统一落盘 **`Core/`（L1）**（零上层依赖，供全库复用）；
   - **Stage 2** 同时调用 `Clifford/SchurInverse`（L5）与 `Horizon/HomomorphismBoundary`（L4），新建独立顶层目录 **`Holant/`（L6）**，彻底杜绝循环导入。

2. **100% 纯手搓可计算规范**：
   - 所有有限复形、二分图、矩阵与链算子一律基于规范 `List` / `Array` + `Nat` / `Int` / `Rat` 手写，严禁引入 `Real`、`Complex`、`Float`、`noncomputable`、`native_decide`（避开 Mathlib `Finsupp`/`Finset` 隐式不可计算陷阱）；
   - **先跑 `#eval` 冒烟止损，再写形式化证明**：每个子模块先落地数据结构并在小算例上通过 `#eval` 数值检验，确认符号与正定性无误后再证一般性定理。

---

## 二、 Stage 0–2 的 SRP 细粒度模块清单（共 10 个核心模块）

### 【Stage 0：局域面元与离散全纯层】（落盘 `ConstructiveContinuum/Valuation/`）✅ 已全量封口验收
*将“泛型面元算子”、“无极点凯莱全纯门”、“具体对数/上循环验算”拆为 3 个单一职责文件，均已通过 `lake build`（`0 error, 0 warning, 0 sorry`）与 `#eval` 冒烟验证：*

#### 0.1 `Valuation/DiscreteCR.lean` ✅（职责：泛型面元算子、无逆元对角拉普拉斯与 Green–鞋带 SOS）
* **已落地核心内容与超预期成果**：
  - 参数化定义域 `α` 与正向步进算子 `s : α → α`，对任意映射 $F : \alpha \times \alpha \to \mathbb{Q}^2$（令 $J_{\mathbb{Q}^2}(u,v) = (-v, u)$）定义面元 $\square_s(x, w)$ 上的局域算子 `radDiff`、`angDiff`、`dbar`（$\overline{\partial}_s$）与共轭算子 `dpar`（$\partial_s$）：
    $$\Delta_{\mathrm{rad}} F = F(sx, sw) - F(x, w), \qquad \Delta_{\mathrm{ang}} F = F(sx, w) - F(x, sw),$$
    $$\overline{\partial}_s F(x, w) \;\coloneqq\; \Delta_{\mathrm{ang}} F(x, w) - J_{\mathbb{Q}^2}\big(\Delta_{\mathrm{rad}} F(x, w)\big), \qquad \partial_s F(x, w) \;\coloneqq\; \Delta_{\mathrm{ang}} F(x, w) + J_{\mathbb{Q}^2}\big(\Delta_{\mathrm{rad}} F(x, w)\big).$$
  - **无逆元同奇偶对角四邻域拉普拉斯 & 精确算子分解发现**：将中心前移一步定在 `(sx, sw)`（零逆元、零整除前提，规避轴向棋盘反例）：
    $$\Delta_{\mathrm{diag}, s} F(x, w) \;\coloneqq\; \underbrace{F(s^2 x, s^2 w) + F(x, w)}_{\text{纯径向步 }(\Delta B = \pm 2)} \;+\; \underbrace{F(s^2 x, w) + F(x, s^2 w)}_{\text{纯视界赤道步 }(\Delta B = 0)} \;-\; 4F(sx, sw).$$
    证出了比单纯蕴含更强的**精确算子分解恒等式**（古典 $\Delta = 4\partial\overline{\partial}$ 的零误差离散对偶，`diagLaplacian_eq_dpar_dbar` / `diagLaplacian_eq_dbar_dpar`）：
    $$\Delta_{\mathrm{diag}, s} F(x, w) \;\equiv\; \partial_s\big(\overline{\partial}_s F\big)(x, w) \;\equiv\; \overline{\partial}_s\big(\partial_s F\big)(x, w),$$
    使四面元调和定理化为 3 行推论，同时为后续非全纯源（如 $\gamma$ 上循环）预留了精确的离散泊松方程。
  - **纯 $\mathbb{Q}$ Green–鞋带裂项 SOS 与穿孔柯西留数公式**：证毕单面元精确 SOS 恒等式
    $$\big\|\Delta_{\mathrm{ang}} F\big\|^2 + \big\|\Delta_{\mathrm{rad}} F\big\|^2 \;=\; \big\|\overline{\partial}_s F\big\|^2 + 4\,\mathcal{A}\big(F(\partial\square_s)\big),$$
    以及一般无重有限区域内部共享边对消定理（`exposedBoundaryEdges`）、零梯度 SOS 刚性定理、`m × n` 矩形网格及穿孔区域柯西留数 SOS 公式（`green_shoelace_punctured_rect`）。
  - **二次势零误差全纯判据**：证毕凡满足对称/反对称常步移位 $(\ell, \pm\ell)$ 的映射，其本身与平面平方 $F \star F$ 均满足零误差离散全纯（`dbar_eq_zero_of_step_shift`、`dbar_planarSq_eq_zero_of_step_shift`）。
* **依赖**：仅 `Core/PrimeVec`、`Valuation/Shoelace`。
* **验收**：✅ 零 `DLog` 耦合，全量 `0 sorry`、`0 warning` 通过。

#### 0.2 `Valuation/CayleyHolomorphicGate.lean` ✅（职责：局域凯莱全纯乘性门与正定偏离）
* **已落地核心内容与超预期成果**：
  - 在无 $i$ 平面有理代数 $\mathbb{Q}^2$ 上实现构造性平面求逆 `planarInv` / `planarDiv` 及无除法刻画，定义双分支凯莱乘性门分子分母多项式，证毕无极点限制的多项式离散全纯方程及有理分式方程 $A_p - B_p = J_{\mathbb{Q}^2}(A_p \star B_p - 1)$。
  - **无除法齐次多项式主恒等式与极点/零点精确隔离**：对全体 $z = (\delta, \tau) \in \mathbb{Q}^2$ 无条件证毕
    $$\big\|1 + z + \tfrac{1}{2}z^2\big\|^2 - \big\|1 - z + \tfrac{1}{2}z^2\big\|^2 \;=\; 4\,\delta\left(1 + \frac{\delta^2 + \tau^2}{2}\right),$$
    并精确隔离双极点 $z = (1, \pm 1)$ 与双零点 $z = (-1, \pm 1)$；在**整个闭临界带 $0 \le \sigma \le 1$** 上额外证出一致防坍缩下界 $\frac{1}{64} \le \|1 - z + \frac{1}{2}z^2\|^2$（`one_div_64_le_normSq_gateRadDen_strip`）。
  - 导出有理分式模方偏离公式 $|A_p B_p|^2 - 1$，锁死“$|A_p B_p|^2 = 1 \iff \delta = 0$（即 $\sigma = 1/2$）”及临界线两侧严格扩张/耗散三分律，并证毕网格波 `cayleyGridWave` 与全素数纤维双向波 `cayleyPrimeWave` 的全局离散全纯性（`dbar = 0`, `diagLaplacian = 0`）。
* **依赖**：仅 `Valuation/DiscreteCR`（不反向依赖 `Clifford/`）。
* **验收**：✅ `#eval` 实测 $\sigma = 1/2, 3/4, 1/4$ 精确给出模方 `1`, `150625/46657`, `46657/150625`，非对称参数网格波 `dbar` 与 `diagLaplacian` 恒为 `(0, 0)`。

#### 0.3 `Valuation/CocycleCurvature.lean` ✅（职责：接入 `bdLog` 真空与 `HarmonicCocycle` 曲率）
* **已落地核心内容与超预期成果**：
  - **乘性对数真空全纯性（`α = PrimeVec`）**：证毕单步对称/反对称移位引理 `bdLog2D_primeStep_left` / `bdLog2D_primeStep_right`（半步长 $\ell = \frac{1}{2}\operatorname{dLog}_B(p)$），直接调用 `0.1` 的移位判据 3 行证毕 $\overline{\partial}_p \mathbf{DLog}_B \equiv (0,0)$、**二次势 $(\mathbf{DLog}_B)^2$ 零误差全纯**（`dbar_bdLog2D_planarSq`）、四邻域对角拉普拉斯恒为零，以及单面元双曲鞋带面积恒等于 $\frac{1}{2}(\operatorname{dLog}_B(p))^2 > 0$。
  - **加性调和势的 $\overline{\partial}_m$ 非全纯曲率恒等式（`α = ℕ`）**：在任意正整数缩放因子 $m \ge 1$（及任意素数 `p : Primes`）下，无任何整除前提，证毕主项 $\tilde{H}_m$ 精确对消，剩余纯 2-上循环曲率恒等式 `dbar_trapHPotential`：
    $$\overline{\partial}_m \Phi_{\tilde{H}}(x, w) \;=\; \frac{1}{2}\Big(\gamma(m, w) - \gamma(m, x), \;\; \gamma(m, xw) + \gamma(m, mxw) - \gamma(m, x) - \gamma(m, w)\Big).$$
  - **额外惊喜推论（严格非零 $\overline{\partial}$-反常定理）**：不仅证出预算平分对角线 $x = w$ 处实部残差恒等归零（`dbar_trapHPotential_diag_fst`），而且结合 `HarmonicCocycle` 的严格单调性 `harmonicCocycle_strictMono_right`，**纯有理无条件证出虚部残差在一切 $m \ge 2, x \ge 1, w \ge 1$ 上严格为正（$> 0$，`cocycleCurvature_snd_pos`）**——直接给出“加性调和势在乘性立方格上绝不可能全纯（`normSq_dbar_trapHPotential_prime_pos` / `not_holomorphicAt_trapHPotential_prime`）”的一剑封喉反常定理！
* **依赖**：`Valuation/DiscreteCR`、`Valuation/HarmonicCocycle`、`Valuation/PreLimitField`。
* **验收**：✅ `#eval` 验证 $B = 2, 3$ 上 `bdLog` 与 `(bdLog)²` 缺陷恒为 `(0, 0)`，`trapHPotential` 在 $(p=2, x=3, w=5)$ 上与 `cocycleCurvature` 逐位精确吻合，对角线 $x = w = 4$ 实部为 `0` 且虚部严格 $> 0$。

---

### 【Stage 1：双时钟与剪枝立方体拓扑层】（落盘 `ConstructiveContinuum/Core/`）✅ 已全量封口验收
*将“Stern–Brocot 双时钟”、“齐次基尔霍夫守恒”、“剪枝立方复形同调”、“Bochner 曲率 SOS”拆为 4 个单一职责文件，全部落盘 Layer 1（零上层依赖），已通过 `lake build`（`0 error, 0 warning, 0 sorry`）与 `#eval` 冒烟验证：*

#### 1.1 `Core/SternBrocot.lean` ✅（职责：加法树编码、全空间极分解与双时钟阿基米德间隙）
* **已落地核心内容与超预期成果**：
  - **底层算术下沉统一**：将 `PrimeVec.toRat` 同态/单射、无选择构造性分解 `ofPosNat` / `toNat` 与分量极小 `infVec`（`gcd`）下沉至 Layer 1（`Valuation/HarmonicLog.lean` 透明复用，零重复代码），证毕与 `WordMetric` 的精确桥梁 `cancelFactor_neg_eq_wordLen_infVec`（$C(x, w^{-1}) = L(\inf(x, w))$）与本原互素等价 `coprime_iff_cancelFactor_neg_eq_zero`。
  - **Stern–Brocot 编码与 $\mathrm{SL}_2(\mathbb{N})$ 幺模矩阵**：手搓 `SBStep` / `SBWord` / `SBMat`（无减法幺模谓词 `IsUnimodular` 与 `det_wordMat_eq_one`）、自顶向下路径 `sbPath`，证毕 `evalPair` / `pairToWord` 互素双射与**单步素数正交熄灭定理 `orthog_infVec_mediant`**（$a + b$ 与 $a, b$ 素数支撑严格不交）。
  - **全空间无损极分解与精确对称性对齐**：建立往返双射 `statePolarEquiv : PrimeVec.State ≃ PrimeVec × SBWord` 与 `primeVecWordEquiv : PrimeVec ≃ SBWord`；证毕 `L ↔ R` 逐位翻转精确对应分支交换 `swapBranches`（`u ↦ u⁻¹`），并修正强化了对称性几何关系——`swapBranches` 与辛对合满足**复共轭反交换律 `swapBranches_symp_anticomm`**，并在赤道 $xw = 1$ 上精确等于 $J^2 = \ominus\mathrm{Id}$ 的逐分量反演（`swapBranches_eq_neg_on_equator`）。
  - **双时钟阿基米德间隙刚性与严格紧致性（超预期）**：证毕对一切 $u \neq 0$ 若 $d_{\mathrm{SB}}(u) \le B$ 则 $|u - 1| \ge \frac{1}{B+1}$（`archimedean_gap_of_sbClock_le`），导出联合双时钟恒等隔离定理 `eq_zero_of_jointClock_le_of_archimedean_lt`（彻底排除大素数与丢番图伪核）；并额外证出**严格紧致性定理 `archimedean_gap_tight`**（极值词 `L R^(B-1)` 对应 $B/(B+1)$ 精确达到 $1/(B+1)$ 下界）。
* **依赖**：仅 `Core/PrimeVec`、`Core/WordMetric`。
* **验收**：✅ 全库回归 `lake build`（7225 jobs）零错零警通过；`#eval` 实测 $(6/5, 3/2)$ 极分解往返、大素数伪核 `103/101`（$L_\times = 2, d_{\mathrm{SB}} = 52$）、丢番图伪核 `243/256`（$L_\times = 13, d_{\mathrm{SB}} = 25$）及 `(17, 7)` 路径共享预算 `[0, 1, 1, 2, 2, 4, 2]`。

#### 1.2 `Core/HomogeneousKirchhoff.lean` ✅（职责：无截断齐次三项基尔霍夫局域守恒门与离散高斯散度律）
* **已落地核心内容与超预期成果**：
  - **齐次剪切与自适应剪枝树 `CutTree`**：定义 `shearR` / `shearL` 并与 `SternBrocot.evalPair` 对齐；建立有限二元剪枝停机计划 `CutTree`（涵盖一致壳层 `uniform` 与共享预算自适应前沿 `bySharedBudget`），证毕欧拉叶枝计数 `|frontier| = |internal| + 1` 与本原前沿无重性 `nodup_frontierNodes_of_primitive`。
  - **一般交换幺半群守恒 & 离散高斯–散度恒等式（超预期）**：在任意 `AddCommMonoid` 上证毕零尾项误差的有限前沿精确总荷守恒（`frontier_sum_eq_root_on` / `frontier_sum_eq_root` / `frontier_sum_eq_root_prim` / `frontierWords_sum_eq_root`）；进一步在任意 `AddCommGroup` 上证毕**离散高斯–散度律 `kirchhoff_gauss_law`**（对任意带破缺源的非守恒流 $\Psi$，恒有 $\Psi(p) = \sum_{\mathrm{frontier}} \Psi + \sum_{\mathrm{internal}} \mathrm{kirchhoffDefect}\,\Psi$）。
  - **偶/奇通道解耦与闭式有理见证**：证毕 `isKirchhoff_iff_even_and_odd` 精确解耦定理与**对称切口奇通道无条件湮灭定理 `frontier_sum_eq_zero_of_odd_of_mirror`**（无需守恒假设），并构造出偶通道见证 `hypDensity`（$1/(xw)$，任意有限前沿精确和为 `1`）与手性奇通道见证 `chiralKirchhoff`（右/左子树前沿总荷恒为 $\pm 1$）。
* **依赖**：`Core/SternBrocot`。
* **验收**：✅ 全量 `0 sorry`、`0 warning` 通过；`#eval` 实测 $B=2, \text{fuel}=6$ 生成 22 叶镜像对称前沿（精准截停 `(12, 5)` 等合数势垒）、混合流在对称切口/右子树给出精确值 `3` 与 `13/2`，破缺流 $1/(x+w)$ 高斯散度两端精确咬合 `-33964285 / 23279256`。

#### 1.3 `Core/CubicalComplex.lean` ✅（职责：有限二维剪枝立方复形、精确整数/有理秩同调与双结构自动构图）
* **已落地核心内容与超预期成果**：
  - **无符号地狱的同向双路径正方形与 `IsValid` 桥接**：以同起点同终点双路径 `SquareCell (bot, right, left, top)` 表示 2-胞腔；采用**干净命题结构 `IsValid`（内置角点唯一性公理 `corner_unique`）+ 纯结构布尔检查器 `checkValid` + 一键桥接 `isValid_of_checkValid`**，自动导出四角点互异 `square_corners_distinct` 与四边互异 `square_edges_distinct`。
  - **链/上链算子与精确 $\ell_2$ 伴随性**：基于零 `Quotient` 结构的 `CubicalPrim.sumRange` 构造 `d0, d1, d0Adj, boundary2` 与 $\ell_2$ 内积，证毕 $d_1 \circ d_0 = 0$（`d1_d0_eq_zero`）、$\partial_1 \circ \partial_2 = 0$（`boundary1_boundary2_eq_zero`）及精确伴随恒等式 `inner_d0_eq_inner_d0Adj` / `inner_d1_eq_inner_boundary2`。
  - **双轨纯结构高斯消元与全维 $(\beta_0, \beta_1, \beta_2)$（超预期）**：同时实现通用 `ℚ` 消元 `ratMatrixRank`（证毕 `ratMatrixRank_le_length`）与**无除法纯整数行阶梯消元 `intMatrixRank`**（纯结构递归、零 `Nat.gcd`、100% 内核 `rfl` 可归约），精确计算 $\beta_0, \beta_1$ 并额外计算 **$\beta_2$**（在空心三维立方体 $\partial[0,1]^3 \cong S^2$ 上精确算出 `(1, 0, 1)`，彻底封堵欧拉公式偷懒漏洞）。
  - **共享预算双结构自动构图器（超预期）**：实现通用构造器 `dualGraphComplex`（及内核友好版 `dualGraphComplexOfVerts`），自动过滤预算 $\le B$ 顶点、去重合并加性剪切边与素数乘边、并自动填充存活对易正方形。
* **依赖**：`Core/HomogeneousKirchhoff`（同在 `Core/` 层）。
* **验收**：✅ 5 组基准（实心正方形 `(1,0,0)`、穿孔正方形 `(1,1)`、空心三维立方体 `(1,0,1)`、`(8,3)` 势垒 5-环 `(1,1)`、`(12,5)` 势垒 2-方 1-桥复形 `(1,1,0)`）全部通过编译期 `decide` / `rfl` 核验；`#eval` 确认 `barrier12_5ComplexB2` 的 `edgeSquareCount = [1, 2, 1, 1, 1, 1, 0, 1]`（精准定位唯一未屏蔽加性剪切桥 `e₆`）。

#### 1.4 `Core/CubicalBochner.lean` ✅（职责：二维立方整数曲率、完整纯 $\mathbb{Q}$ Bochner SOS 与刺穿瓶颈钉死定理）
* **已落地核心内容与超预期成果**：
  - **纯整数 Forman–Ricci 曲率与两项式非负 Bochner 二次型**：定义 $\kappa_F^{(2)}(e) = 4 - k_{\mathrm{src}} - k_{\mathrm{dst}} + 2s(e) \in \mathbb{Z}$；基于结构化 `anyUpTo` 定义无 $1/2$ 分母的纯平方和二次型 `bochnerForm = parallelSquareEnergy + unshieldedCornerEnergy` 并证毕 `bochnerForm_nonneg`。
  - **纯 $\mathbb{Q}$ 离散 Hodge–Bochner 精确 SOS 恒等式 `cubical_bochner_sos`**：通过四元指示器 Fubini 交换、正方形边界顶点-边分类 `square_vertex_edge_classify` 与端点未屏蔽邻边计数引理 `sum_unshielded_neighbors_eq`，零实数证毕：
    $$\|d_0^\top \omega\|_0^2 + \|d_1 \omega\|_2^2 \;=\; \langle B_1 \omega, \omega \rangle + \sum_{e < |E|} \kappa_F^{(2)}(e)\,\omega_e^2.$$
  - **双重曲率–上同调刚性定理（超预期）**：
    1. **正曲率同调消失定理 `harmonic1_eq_zero_of_forman_pos`**：若处处 $\kappa_F^{(2)}(e) > 0$，则一切调和 1-上链 $\omega \equiv 0$（$H^1 = 0$，零实特征值）；
    2. **无条件算术刺穿瓶颈钉死定理 `exists_nonpos_curv_of_harmonic1_ne_zero`**（超预期）：无需任何全局曲率假设，任何非零调和 1-上链的支撑集内必存在至少一条边满足 $\kappa_F^{(2)}(e) \le 0$！
* **依赖**：`Core/CubicalComplex`。
* **验收**：✅ 5 组编译期曲率校准全部通过（实心正方形与空心三维立方体处处 `+2`、$3\times 3$ 平坦格严格内边 `0`、穿孔正方形处处 `0`、`barrier12_5ComplexB2` 曲率谱 `[1, 2, 1, 1, 0, 0, -2, 1]`——唯一未屏蔽的加性剪切桥 `(2,5)→(7,5)` 精确呈现严格负曲率 **`-2`**）；`#eval` 在非平凡有理上链 $\omega(e)=(e+1)/3$ 上核验 SOS 左右两端精确咬合 **`(203 / 3, 203 / 3)`**。

---

### 【Stage 2：非线性耦合引擎与首战破壁层】（新建顶层目录 `ConstructiveContinuum/Holant/`）
*将“二分图双代数引擎”、“开放端口舒尔消元”、“第四道屏障破壁证书”拆为 3 个文件：*

#### 2.1 `Holant/BipartiteNet.lean`（职责：纯 $\mathbb{Z}/\mathbb{Q}$ 二分图收缩与 $K_{2,2}$ 环分配律）
* **核心内容**：
  - 手搓严格二分网络 `BipartiteNet`（左侧 $\mathbb{G}_m$ 同步复制乘门 `COPY` $\times$ 右侧 $\mathbb{G}_a$ 线性求和加门 `ADD`）与精确 $\sum\prod$ 收缩求值器 `holantEval`；
  - 证毕 **Levi 关联星图等价定理**（吸收高阶张量秩为二分键维）与 **$K_{2,2}$ 双代数交叉重连恒等式** `K22_bialgebra_rewiring`（环分配律的图论化身）。
* **依赖**：仅 `Core/`。
* **验收**：`K22_bialgebra_rewiring` 机检通过，`#eval` 小图验证分配律交叉项。

#### 2.2 `Holant/OpenSchurHolant.lean`（职责：开放端口反馈网络与 `SchurInverse` 全息消元）
* **核心内容**：
  - 定义带开放边界端口 $\partial$ 与内部闭环节点 $I$（允许 $\beta_1 \ge 1$）的开放端口线性/基尔霍夫预解式网络 `OpenPortNet`；
  - 对接 `Clifford/SchurInverse.lean` 的零主元 $O(n^3)$ 分块求逆 `schurInv`（在严格增生条件下），将内部闭环精确压缩为边界有效算子 $H_{\mathrm{eff}}(\partial) = K_{\partial\partial} + K_{\partial I}(I - K_{II})^{-1}K_{I\partial}$；
  - 证毕**边界全息等价定理**：全局分块系统 $(I - K_{\mathrm{full}})$ 在开放端口 $\partial$ 上的精确解，与作用舒尔消元算子 $H_{\mathrm{eff}}(\partial)$ 的结果恒等一致（零信息损失）。
* **依赖**：`Holant/BipartiteNet`、`Clifford/SchurInverse`。
* **验收**：边界全息消元等价定理机检通过，`#eval` 对照全局求逆与边界有效算子输出完全一致。

#### 2.3 `Holant/BarrierBreakCert.lean`（职责：⚡ 首战止损闸——正面拔掉第 4 道 No-Go 屏障）
* **核心内容**：
  - 导入 `Horizon/GaugeRankBarrier.lean` 与 `Horizon/HomomorphismBoundary.lean`，在 $\beta_1 \ge 1$ 的 $K_{2,2}$ 加乘耦合二分闭环上构造显式纯 $\mathbb{Q}$ 非线性泛函 $\mathcal{N} : \mathrm{DualRegisterGroup} \to \mathbb{Q}$；
  - **⚡ 四重严格验收定理（四条全部机检证毕，彻底封死线性作弊漏洞）**：
    1. **免疫规范零核**：在一切二维差商规范垃圾态上 $\mathcal{N}(\mathrm{lift}(W_{\mathrm{gauge}})) = 0$；
    2. **尊重交叉真态抵消**：通过 $K_{2,2}$ 环分配律耦合加乘双槽，使乘法槽 $\Upsilon_{\mathrm{cross}}$ 精确抵消加性正荷 $p_{\mathrm{cross}} > 0$，满足 $\mathcal{N}(g_{\mathrm{cross}}) = 0$；
    3. **严格分离有理候选值**：对任意不同候选参数 $u_1 \neq u_2$，证毕 $\mathcal{N}(g_{\mathrm{cand}}(u_1, v)) \neq \mathcal{N}(g_{\mathrm{cand}}(u_2, v))$；
    4. **非零二阶混合差分（不可分裂铁证）**：证毕
       $$\mathcal{N}(x_{\mathrm{cross}}, \Upsilon_{\mathrm{cross}}) - \mathcal{N}(x_{\mathrm{cross}}, 0) - \mathcal{N}(0, \Upsilon_{\mathrm{cross}}) + \mathcal{N}(0, 0) \;\neq\; 0,$$
       并由此 3 行直接推出终极破壁推论：`¬ ∃ (Φ_add : AddSlot → ℚ) (Φ_mult : PrimeVec → ℚ), ∀ g, N g = Φ_add g.1 + Φ_mult g.2`（连非同态的任意加乘分离映射都一并否决！）。
* **依赖**：`Holant/OpenSchurHolant`、`Horizon/GaugeRankBarrier`、`Horizon/HomomorphismBoundary`。
* **验收**：四条核心定理与不可分裂推论 `0 sorry` 全量通过。

---

## 三、 收尾集成与纯净性审计（Final Integration）

- [x] Stage 0（`DiscreteCR`、`CayleyHolomorphicGate`、`CocycleCurvature`）全量编译通过并通过 `#eval` 冒烟验证；
- [x] Stage 1（`SternBrocot`、`HomogeneousKirchhoff`、`CubicalComplex`、`CubicalBochner`）全量编译通过并通过 `#eval` 冒烟验证；
- [ ] Stage 2（`BipartiteNet`、`OpenSchurHolant`、`BarrierBreakCert`）全量编译通过并正面击穿第 4 道 No-Go 屏障；
- [ ] 在根入口 `ConstructiveContinuum.lean` 中新增导出上述 10 个核心模块（含新顶层层 `Holant`）；
- [ ] 在 `ConstructiveContinuum/Compute/AxiomAudit.lean` 与 `EvalBench.lean` 中补充 Stage 0–2 关键可计算算子的零 `noncomputable` / 零 `Real` 守护见证与 `#eval` 基准抽检；
- [ ] 执行全库 `lake build` 确保 `0 error, 0 warning`。

---

## 四、 依赖拓扑与推进路线图

```text
Stage 0 [Valuation/ — L3] ✅
  0.1 DiscreteCR.lean ✅ ────┬──▶ 0.2 CayleyHolomorphicGate.lean ✅  [#eval 验正定偏离 & σ=1/2 锁]
                             └──▶ 0.3 CocycleCurvature.lean ✅       [#eval 验 bdLog=0 & γ 严格正反常]

Stage 1 [Core/ — L1] ✅
  1.1 SternBrocot.lean ✅ ──────▶ 1.2 HomogeneousKirchhoff.lean ✅   [证极分解、紧致界 & 离散高斯律]
        │
        ▼
  1.3 CubicalComplex.lean ✅ ───▶ 1.4 CubicalBochner.lean ✅         [证 κ>0⇒H¹=0、瓶颈钉死 & (12,5) κ=-2]

Stage 2 [Holant/ — L6] (下一步)
  2.1 BipartiteNet.lean ────────▶ 2.2 OpenSchurHolant.lean ─────▶ 2.3 BarrierBreakCert.lean [⚡ 破第4道屏障]
```