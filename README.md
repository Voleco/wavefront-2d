
# The Constructive Continuum (离散乘性连续统)

> **《离散乘性连续统与凯莱-克利福德环面构造纲领》**
> 
> 本项目致力于通过纯离散、代数与拓扑紧化的方式，在**不依赖选择公理（Axiom of Choice）**的前提下，从底层“生长”出连续统和复结构。这是一种完全构造性的数学实践，旨在为现代渐近谱理论（如 Strassen 谱）提供一个坚实的、算法可计算的底层替代方案。

## 🌟 核心理论：五大公理纲领

本项目的数学形式化基于以下五个核心公理推进：

1. **底层状态空间与纯乘法演化网络**
   系统剥离一切加法，建立在由全体素数集 \(\mathbb{P}\) 生成的无限维自由阿贝尔群上。引入基于素指数绝对值之和的**字长度量（Word Metric）**，确立底层演化的奇偶性守恒律（Gromov 乘积）。
2. **正交对称分解与 \([q, u]\) 坐标系**
   拒绝不对称拆解，将任意状态唯一分解为对称投影 \(q\)（规模/模长）与反对称投影 \(u\)（偏度/相位）。
3. **拓扑紧化与克利福德-莫比乌斯环面**
   引入有限预算 \(B\) 下的反周期边界条件，使底层的素数指数生活在奇数阶模环 \(\mathbb{Z}_{2B+1}\) 中。通过 \(B+1\) 次整数幂**完美替代分数次幂（开平方）**，在拓扑上引入莫比乌斯扭结，免疫多值函数歧义。
4. **构造性 `dlog` 与原生代数乘法**
   定义离散双曲面积算子 \(S_p(t)\)（Strassen 谱投影）。通过**交叉整数次幂碰撞**，在纯有理数域内原生激发出负号，实现复数乘法（\(i^2 = -1\)）的离散涌现。
5. **连续统的极限投影**
   当 \(B \to \infty\) 时，通过二维乘性戴德金分割与对数映射的重整化收敛，将底层的纯乘法克利福德环面完美投影为宏观的连续复平面 \(\mathbb{C}\)。

## 🏗️ 仓库结构

本项目采用了代码、可视化与学术论文相分离的现代化科研架构：

```text
wavefront-2d/
├── ConstructiveContinuum/  # [Lean 4] 核心构造性数学机器证明代码
│   ├── Basic.lean          
│   ├── Axiom1_State.lean   # 第一公理：状态空间与字长度量
│   ├── Axiom2_Decomp.lean  # 第二公理：[q, u] 正交分解
│   ├── Axiom3_Compact.lean # 第三公理：Z_{2B+1} 拓扑紧化
│   └── Axiom4_Cross.lean   # 第四公理：交叉幂次碰撞
├── paper/                  # [LaTeX] 学术论文草稿与排版源码
│   ├── main.tex            
│   └── figures/            # 自动生成的图表输出目录
└── scripts/                # [Python] 几何可视化与辅助计算脚本
    ├── plot_dedekind.py    
    └── remove_dup.py       # BibTeX 去重工具
```

## 🚀 快速开始

### 1. 形式化证明 (Lean 4)
本项目使用 **Lean 4** 进行严格的机器证明。
- 确保已安装 Lean 4 (推荐通过 VS Code 插件自动安装工具链)。
- 在根目录获取 Mathlib 缓存并编译：
  ```bash
  lake exe cache get
  lake build
  ```

### 2. 可视化脚本 (Python + uv)
本项目使用 [uv](https://github.com/astral-sh/uv) 作为极速 Python 包管理器。

## 📄 许可证 (License)

本项目采用**双重许可协议 (Dual Licensing)**：
- **软件代码** (所有 `.lean` 和 `.py` 文件) 采用 **[Apache License 2.0](LICENSE)** 协议。
- **学术文档与图表** (所有 `.tex`, `.pdf` 及图片文件) 采用 **[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)** (知识共享署名 4.0 国际) 协议。

## ✍️ 作者

- **[Jingwei Chen]** - *Initial work & Core Theory*
- **AI Assistant (Gemini)** - *Code engineering & Lean 4 formalization support*
