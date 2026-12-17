# 研究笔记：秩 2 椭圆曲线的二阶模符号对称张量、Veronese 秩坍缩与四素数交比无根号层析反演

**日期**：2026年12月  
**关联模块**：`ModularSymbols.lean`, `Cert389a1.lean`, `MazurTateMoments.lean`, `Sym2Tomography.lean`

---

## 1. 背景与核心问题：打破 $r \ge 2$ 的「一维坍缩陷阱」

对于导子为 $N$、解析秩 $r \ge 2$ 的椭圆曲线 $E/\mathbb{Q}$（基准靶标：`389.a1`, $y^2 + y = x^3 + x^2 - 2x$, $N=389, r=2$）：
- 经典一维 Heegner 点因 $L(E,1) = L'(E,1) = 0$ 自动坍缩为扭点；
- 在纯整数 Manin 模符号同调 $H^1(X_0(N), \mathbb{Z})^\pm$ 中，零阶缠绕数 $\psi_E^+(\{0, i\infty\}) = 0$，且对任意好素数 $p \nmid N$，单素数分圆群环 $\mathbb{Z}[(\mathbb{Z}/p\mathbb{Z})^\times]$ 上的零阶矩 $M_0(p) = 0$ 与一阶对数矩 $M_1(p) \equiv 0 \pmod{p-1}$ 同时精确消没。

**核心问题**：在完全不引入实数 $\mathbb{R}$、复数 $i$、实周期 $\Omega_E$，且**完全未知曲线上有理点生成元 $P_1, P_2 \in E(\mathbb{Q})$** 的前提下，能否仅从 $N+1$ 维整数偶闭链向量 $\psi_E^+$ 中，确定性地重构出未知二维 Mordell–Weil 空间 $V_\ell = E(\mathbb{Q}) \otimes \mathbb{F}_\ell$ 在各局部素数纤维上的射影几何结构？

---

## 2. 数学构造与三大核心定理

固定奇素数 $\ell \nmid 2N$。选取满足 $\ell \mid \gcd(\#E(\mathbb{F}_p), p-1)$ 且 $\dim_{\mathbb{F}_\ell} E(\mathbb{F}_p)[\ell] = 1$ 的 Kolyvagin 素数族 $\mathcal{P}_\ell = \{p_1, p_2, \dots, p_K\}$。在每个 $p_i$ 处取最小原根 $g_i$ 定义离散对数 $\log_{g_i} : (\mathbb{Z}/p_i\mathbb{Z})^\times \to \mathbb{Z}/\ell\mathbb{Z}$。

### 2.1 双素数精确 CRT 对称模符号矩阵 $S$
对任意互异素数对 $(p_i, p_j)$，利用精确中国剩余定理同构 $c \leftrightarrow (a \bmod p_i, b \bmod p_j) \in (\mathbb{Z}/p_i\mathbb{Z})^\times \times (\mathbb{Z}/p_j\mathbb{Z})^\times$（其中 $c \equiv a p_j (p_j^{-1} \bmod p_i) + b p_i (p_i^{-1} \bmod p_j) \pmod{p_i p_j}$），定义交叉二阶矩：
$$S(p_i, p_j) \coloneqq \sum_{a=1}^{p_i - 1} \sum_{b=1}^{p_j - 1} \log_{g_i}(a) \log_{g_j}(b) \, \psi_E^+\!\left(\left\{i\infty, \, \frac{c(a,b)}{p_i p_j}\right\}\right) \in \mathbb{F}_\ell \quad (i \neq j), \qquad S(p_i, p_i) \coloneqq 0.$$
由 CRT 的对称性，$S \in \mathbb{F}_\ell^{K \times K}$ 天然是一个**对称矩阵**（$S_{ij} = S_{ji}$）。

### 2.2 Veronese 二次外积律与秩-3 坍缩
设未知生成元基底 $(P_1, P_2)$ 在局部素数 $p_i$ 处的典范 Tate 配对坐标为 $w_i = (u_i, v_i) \in \mathbb{F}_\ell^2$，二阶鞋带外积为 $D_{ij} = \det(w_i, w_j) = u_i v_j - v_i u_j$。实验与 Fitting 理想理论揭示精确二次耦合律：
$$S_{ij} = C_\ell \, \alpha_i \alpha_j \, (u_i v_j - v_i u_j)^2 \in \mathbb{F}_\ell$$
其中 $C_\ell \in \mathbb{F}_\ell$ 为全局常数（正比于 $|\Sha(E/\mathbb{Q})|$），$\alpha_i \in \mathbb{F}_\ell^\times$ 为未知的局部比例因子。

**定理 1（$\operatorname{Sym}^2$ 秩-3 坍缩定理）**：  
展开 $(u_i v_j - v_i u_j)^2 = u_i^2 v_j^2 - 2(u_i v_i)(u_j v_j) + v_i^2 u_j^2$，矩阵 $S$ 是二维向量族 $\{\sqrt{\alpha_i} w_i\}$ 经 Veronese 映射 $w \mapsto (u^2, uv, v^2) \in \operatorname{Sym}^2(\mathbb{F}_\ell^2)$ 嵌入三维空间后的二次型 Gram 矩阵。因此，对任意 $K \ge 3$（只要存在三素数两两不共线且 $C_\ell \neq 0$），**无论 $K$ 多大，$\operatorname{rank}_{\mathbb{F}_\ell}(S) \equiv 3 = \dim \operatorname{Sym}^2(\mathbb{F}_\ell^2)$**（所有 $4 \times 4$ 子式恒等于 $0$！）。

### 2.3 四素数交比无根号线性反演（Anharmonic Linearization）
任选满足 $S_{ab}, S_{ac}, S_{bc} \neq 0$ 的三素数 $(p_a, p_b, p_c)$ 作为未知 Mordell–Weil 对偶空间的典范射影标架：令 $w_a \sim [1 : 0]$, $w_b \sim [0 : 1]$, $w_c \sim [1 : 1]$。对任意第 4 个素数 $p_k$（当 $S_{bk} = 0$ 时直接有 $w_k \sim [1 : 0]$；当 $S_{bk} \neq 0$ 时设其未知射影斜率为 $w_k \sim [1 : X_k]$），构造两个**四素数模符号交比**：
$$A_k \coloneqq \frac{S_{ak} S_{bc}}{S_{bk} S_{ac}}, \qquad B_k \coloneqq \frac{S_{ck} S_{ab}}{S_{bk} S_{ac}} \in \mathbb{F}_\ell.$$

**定理 2（无根号交比层析反演恒等式）**：  
在任意特征 $\neq 2$ 的域 $\mathbb{F}$ 上，若 $S_{ij} = C \alpha_i \alpha_j \det(w_i, w_j)^2$，则所有未知常数 $C, \alpha_a, \alpha_b, \alpha_c, \alpha_k$ 在 $A_k, B_k$ 中**精确全消**，给出 $A_k = X_k^2$ 与 $B_k = (X_k - 1)^2$；进而无需任何开平方运算，唯一斜率 $X_k$ 由纯有理线性公式给出：
$$X_k = \frac{1 + A_k - B_k}{2} \in \mathbb{F}_\ell.$$

---

## 3. 学术文献边界切分（Literature vs. Novelty）

| 研究维度 | 现代数论已知结果（Literature） | 本项目的新发现与原创贡献（Novelty） |
| :--- | :--- | :--- |
| **高阶模元素与消没阶** | Mazur–Tate (1987) 提出无平方因子层模元素猜想；Ota (2020)、Burns–Kurihara–Sano (2020–2021) 基于加藤欧拉系统证明弱消没与单素数首项对 $\Sha[\ell]$ 的控制。 | **纯整数 `ZF` 构造性实现**：剥离全部 $p$-进霍奇/实复分析黑盒，用 `FastTree` + 连分数在 Lean 4 内核实现零区间、零 `Real` 的秩视界三分律判定器。 |
| **双素数二次耦合律** | Kurihara (2002–2014) 利用对偶 Selmer 群的二阶 Fitting 理想与 Cassels–Tate 配对，解释了双素数 Mazur–Tate 系数为何正比于局部行列式的平方 $(\det)^2$（带未知局部单位与正负号歧义）。 | **全局对称张量与 Veronese 秩-3 不变量**：将双素数系数拼成全局真对称矩阵 $S \in \mathbb{F}_\ell^{K \times K}$，发现其普适秩坍缩特征 $\operatorname{rank}(S) = \binom{2+1}{2} = 3$（即全部 $4 \times 4$ 外积子式恒灭）。 |
| **局部生成元重构** | 传统 Fitting 理想方法受困于未知局部比例因子 $\alpha(p_i)$ 与二次剩余开方多值分支，仅用于检验整除性上界。 | **四素数交比无根号线性反演（Anharmonic Tomography）**：提出显式交比消去公式 $X_k = \frac{1 + A_k - B_k}{2}$，零自由参数、免开平方地从一维闭链 $\psi^+$ 直接盲重构出二维局部 Selmer/Tate 射影坐标（在 `389.a1`, $\ell=5$ 的 7 个素数上 `7/7` 零误差验证）。 |

---

## 4. `389.a1` 实测基准数据存档（$\ell = 5$）

- **7 个 Kolyvagin 素数**：`[41, 61, 131, 211, 251, 271, 571]`（全部满足 $\operatorname{rank}_{\mathbb{F}_5}(S) = 3$）。
- **标架素数**：$(p_a, p_b, p_c) = (41, 61, 131)$。
- **纯模符号盲反演斜率 vs. 真实点 $P_1=(0,0), P_2=(-1,1)$ 规范局部 Tate 斜率**：
  - $p = 41$: `[1 : 0]` == `[1 : 0]` ✅
  - $p = 61$: `[0 : 1]` == `[0 : 1]` ✅
  - $p = 131$: `[1 : 1]` == `[1 : 1]` ✅
  - $p = 211$: `[1 : 1]` == `[1 : 1]` ✅
  - $p = 251$: `[1 : 4]` == `[1 : 4]` ✅
  - $p = 271$: `[1 : 3]` == `[1 : 3]` ✅
  - $p = 571$: `[1 : 2]` == `[1 : 2]` ✅