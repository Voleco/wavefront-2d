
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
  - 参数化定义域 `α` 与正向步进算子 `s : α → α`，对任意映射 $F : \alpha \times \alpha \to \mathbb{Q}^2$（令 $J_{\mathbb{Q}^2}(u,v) = (-v, u)$）定义面元 $\square_s(x, w)$ 上的局域算子 `radDiff`、 `angDiff`、`dbar`（$\overline{\partial}_s$）与共轭算子 `dpar`（$\partial_s$）：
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

### 【Stage 1：双时钟与剪枝立方体拓扑层】（落盘 `ConstructiveContinuum/Core/`）
*将“Stern–Brocot 双时钟”、“齐次基尔霍夫守恒”、“剪枝立方复形同调”、“Bochner 曲率 SOS”拆为 4 个独立文件：*

#### 1.1 `Core/SternBrocot.lean`（职责：加法树编码、全空间极分解与双时钟阿基米德间隙）
* **核心内容**：
  - 手搓 `SBStep`（`L | R`）、二进制路径词 `SBWord = List SBStep`、幺模矩阵求值 ($\det = 1$) 与正有理数互转；定义加法树深时钟 $d_{\mathrm{SB}}$；
  - **全空间无损极分解**：利用逐素数极小指数 $d_p = \min(\alpha_p, \beta_p) \in \mathbb{Z}$，建立全体 `PrimeVec × PrimeVec`（$\mathbb{Q}_{>0}^2$）与 `PrimeVec × SBWord` 的精确往返双射 $(x, w) \leftrightarrow (d, w_{\mathrm{SB}})$；连接本原互素条件与 `WordMetric` 零抵消 $C(x, w^{-1}) = 0$；
  - **对称性对齐**（不跨层导入 L2 `SymplecticJ`）：证毕词逐位翻转 `L ↔ R` 精确对应双分支交换 $(x, w) \mapsto (w, x)$（比值取倒数 $u \mapsto u^{-1}$，在赤道 $xw = 1$ 上与辛对合一致）；
  - **双时钟阿基米德间隙刚性定理**：纯初等代数证毕对一切 $u \in \mathbb{Q}_{>0} \setminus \{1\}$，若 $d_{\mathrm{SB}}(u) \le B$，则恒有紧致下界 $|u - 1| \ge \frac{1}{B + 1}$。
* **依赖**：仅 `Core/PrimeVec`、`Core/WordMetric`。
* **验收**：极分解 `round-trip` 双射与间隙下界定理机检通过；`#eval` 实测丢番图伪核的 $(L_\times, d_{\mathrm{SB}})$ 分离。

#### 1.2 `Core/HomogeneousKirchhoff.lean`（职责：无截断齐次三项基尔霍夫局域守恒门）
* **核心内容**：
  - 在二维本原锥与 `SternBrocot` 子树上定义无复指数、无无穷和的齐次三项分流律 $\Psi(x, w) = \Psi(x + w, w) + \Psi(x, x + w)$；
  - 证毕任意有限剪枝前沿（Frontier Cut）上的精确总荷守恒定理（根节点值恒等于前沿叶子节点的精确有限和，零截断尾项误差），并给出偶对称 / 奇反对称通道分解。
* **依赖**：`Core/SternBrocot`。
* **验收**：有限前沿精确通量守恒定理 `0 sorry` 通过。

#### 1.3 `Core/CubicalComplex.lean`（职责：有限二维剪枝立方复形数据结构与精确矩阵秩同调）
* **核心内容**：
  - 手搓纯可计算的有限二维立方子复形 `CubicalComplex2D`（规范顶点表 $V$、定向边表 $E$、存活二维正方形面表 $\square$）；
  - **几何合法性谓词 `CubicalComplex2D.IsValid`**：除标准边界闭合与无重边/重面外，显式内置立方复形角点唯一性公理——**任意两条共顶点的边至多同属于 1 个存活正方形**（对 $\mathbb{Z}^{2d}$ 的任意子复形天然恒成立，为 `1.4` 端点计数铺平道路）；
  - 构造纯 $\mathbb{Q}$ 链/上链算子 $\partial_1, \partial_2, d_0, d_1$，证毕拓扑基本恒等式 $\partial_1 \circ \partial_2 = 0$ 与 $d_1 \circ d_0 = 0$；
  - **精确有理高斯消元求秩 `ratMatrixRank`**（严禁使用平面欧拉示性数偷懒，防止高维空心立方体算出负 $\beta_1$）：严格按定义可计算给出 $\beta_0 = |V| - \operatorname{rank}_{\mathbb{Q}}(\partial_1)$ 与 $\beta_1 = \big(|E| - \operatorname{rank}_{\mathbb{Q}}(\partial_1)\big) - \operatorname{rank}_{\mathbb{Q}}(\partial_2)$。
* **依赖**：`Core/PrimeVec`、`Core/SternBrocot`（同在 `Core/` 层，用于构造加乘双结构剪枝图）。
* **验收**：在共享预算 $B=2$ 的 $(17, 7)$ 绕过 $(12, 5)$ 合数势垒算例及空心立方体测试集上，`#eval` 精确跑出正确的 $(\beta_0, \beta_1)$。

#### 1.4 `Core/CubicalBochner.lean`（职责：二维立方整数曲率与完整纯 $\mathbb{Q}$ Bochner SOS）
* **核心内容**：
  - 定义每条边的纯整数二维立方 Forman–Ricci 曲率 $\kappa_F^{(2)}(e) = 4 - k_a - k_b + 2s(e) \in \mathbb{Z}$（其中 $k_a, k_b$ 为端点度数，$s(e)$ 为包含 $e$ 的存活正方形个数）；
  - **完整两项式非负 Bochner 二次型**（含未屏蔽共顶点邻边对；依托 `IsValid` 的“共顶点边对至多共 1 个正方形”条件，确保端点 $a$ 处未屏蔽邻边数严格为 $k_a - 1 - s(e)$，配方法无死角）：
    $$\langle B_1 \omega, \omega \rangle \;\coloneqq\; \sum_{Q \in \square} \Big((\omega_{e_1} - \omega_{e_3})^2 + (\omega_{e_2} - \omega_{e_4})^2\Big) \;+\; \sum_{\{e, e'\} \in \mathrm{Unshielded}} \big(\omega_e + \sigma(v,e)\sigma(v,e')\,\omega_{e'}\big)^2 \;\ge\; 0;$$
  - 证毕离散 Hodge–Bochner 精确平方和恒等式：
    $$\|d_0^\top \omega\|^2 + \|d_1 \omega\|^2 \;=\; \langle B_1 \omega, \omega \rangle + \sum_{e \in E} \kappa_F^{(2)}(e)\,\omega_e^2;$$
  - 一剑封喉导出同调消失刚性定理 `harmonic1_eq_zero_of_forman_pos`（若处处 $\kappa_F^{(2)}(e) > 0$，则一切调和 1-上链 $\omega \equiv 0$，即 $H^1 = 0$）。
* **依赖**：`Core/CubicalComplex`。
* **验收**：零 `Real` 证毕正曲率同调消失定理；`#eval` 验证无限平坦格内点 $\kappa_F^{(2)} = 0$、实心超方体 $\kappa_F^{(2)} = +2$、刺穿环瓶颈 $\kappa_F^{(2)} \le 0$。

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
- [ ] 在根入口 `ConstructiveContinuum.lean` 中新增导出上述 10 个核心模块（含新顶层层 `Holant`）；
- [ ] 在 `ConstructiveContinuum/Compute/AxiomAudit.lean` 与 `EvalBench.lean` 中补充 Stage 0–2 关键可计算算子的零 `noncomputable` / 零 `Real` 守护见证与 `#eval` 基准抽检；
- [ ] 执行全库 `lake build` 确保 `0 error, 0 warning`。

---

## 四、 依赖拓扑与推进路线图

```text
Stage 0 [Valuation/ — L3] ✅
  0.1 DiscreteCR.lean ✅ ────┬──▶ 0.2 CayleyHolomorphicGate.lean ✅  [#eval 验正定偏离 & σ=1/2 锁]
                             └──▶ 0.3 CocycleCurvature.lean ✅       [#eval 验 bdLog=0 & γ 严格正反常]

Stage 1 [Core/ — L1] (下一步)
  1.1 SternBrocot.lean ─────────▶ 1.2 HomogeneousKirchhoff.lean   [证极分解双射 & |u-1|≥1/(B+1)]
        │
        ▼
  1.3 CubicalComplex.lean ──────▶ 1.4 CubicalBochner.lean         [证 κ>0⇒H¹=0 & #eval (17,7) β₁=1]

Stage 2 [Holant/ — L6]
  2.1 BipartiteNet.lean ────────▶ 2.2 OpenSchurHolant.lean ─────▶ 2.3 BarrierBreakCert.lean [⚡ 破第4道屏障]
```