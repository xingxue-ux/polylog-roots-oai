# polylog-roots-oai

**单位根处的多对数与 Dirichlet L-值独立性 —— 一般阶 \(\mathrm{Li}_n\) 的秩公式（三次对数 \(n=3\) 为特例）**

本仓库给出一份论文级推演：以 OpenAI 的 Lean 4 库 OAI 中**已机器核验**的定理 `DirichletOverOne.assembled`（即 `DirichletOver F1`）为外部输入，推出所有阶 \(n\ge2\) 的多对数在单位根处的相对超越次数公式；\(n=3\) 即三次对数情形。

- 论文：[`paper/roots-of-unity-polylogs.md`](paper/roots-of-unity-polylogs.md)
- 状态报告：[`docs/STATUS.md`](docs/STATUS.md)
- 计数脚本：[`scripts/root_rank_table.py`](scripts/root_rank_table.py)
- 结果：[`results/root_rank_table.md`](results/root_rank_table.md)、[`results/root_rank_table.json`](results/root_rank_table.json)

## 主要结果

设 \(\mathbb F_1\subset\mathbb C\) 为 OAI 的 1-动机周期域（含 \(\overline{\mathbb Q}\) 与 \(\pi\)），\(\zeta_N=e^{2\pi i/N}\)。对 \(n\ge2,N\ge1\)：

\[
\operatorname{trdeg}_{\mathbb F_1}
\mathbb F_1\bigl(\mathrm{Li}_n(\zeta_N^a):0\le a<N\bigr)
=\#\{\chi\ \text{原始}:\operatorname{cond}(\chi)\mid N,\ \chi(-1)=(-1)^{n-1}\}
=\begin{cases}
\varphi(N)/2, & N\ge3,\\
1, & N\in\{1,2\},\ n\ \text{奇},\\
0, & N\in\{1,2\},\ n\ \text{偶}.
\end{cases}
\]

更精细地（矩阵形式）：对任意有限族 \((n_i,N_i,a_i)\)，其生成的域在 \(\mathbb F_1\) 上的超越次数等于把每个 \(\mathrm{Li}_{n_i}(\zeta_{N_i}^{a_i})\) 展开成匹配奇偶性的原始 Dirichlet L-值 \(\overline{\mathbb Q}\)-线性组合后的系数矩阵秩。

三次对数（\(n=3\)）的具体值：\(N=1,2,3,4,5,6,7,8,9,10\) 时超越次数依次为 \(1,1,1,1,2,1,3,2,3,2\)（\(N\ge3\) 时即 \(\varphi(N)/2\)）。

## 依赖与诚实状态

- **唯一的外部超越性输入**：OAI 的 `DirichletOverOne.assembled`（见 `openai/math` commit `0a7d702ba75db81ba09de7600adeefcd637588c1`，`lean/OAI/NumberTheory/Transcendence/Proofs/CommonPeriodFields.lean` 第 413–416 行；定义见 `MixedTate/Dirichlet/Over.lean`、`MixedTate/OverOne.lean`，索引见 `MixedTate/Dirichlet/Index.lean`）。该定理在上游 OAI 仓库由 Lean 4.34.1 内核核验；`FourRows-Lean`（commit `1ceb706016af0a764a3441417a2f0d84ed5b5110`）提供 OAI 源码审计与低内存编译补丁。
- **本机尚未重新编译 OAI 全库**（4,054 个模块、约 37 MB 源码、上游说明称完整构建需数小时与大量内存）。因此本文是论文级推演；完全机器核验合成版本（在 Lean 中 `import OAI` 并接上 `DirichletOverOne.assembled`）仍是下一步。

### Lean 形式化（已编译的部分）

[`lean/PolylogRank/LinearForms.lean`](lean/PolylogRank/LinearForms.lean)、[`lean/PolylogRank/Trdeg.lean`](lean/PolylogRank/Trdeg.lean) 与 [`lean/PolylogRank/FieldAdjoin.lean`](lean/PolylogRank/FieldAdjoin.lean) 已在本机 Mathlib v4.34.1 工作区中由 Lean 4.34.1 内核编译通过：

- `exists_right_inv_of_linearIndependent_rows`：行满秩矩阵有右逆；
- `algebraicIndependent_linearForms`：代数独立族上的线性无关线性形式仍代数独立；
- `trdeg_algebraAdjoin_of_algebraicIndependent`：代数独立有限族生成代数的超越次数等于族的基数；
- `trdeg_linearForms_of_independent_rows`：线性无关行对应的线性形式生成代数的超越次数等于行数；
- `trdeg_algebraAdjoin_linearForms_eq_finrank`：**抽象秩定理（子代数版）**——由系数矩阵 `C` 的线性形式生成的代数的超越次数 = `C` 的行空间维数（`finrank`）；
- `trdeg_intermediateField_adjoin_eq_algebra_adjoin`：对任意 `S`，`IntermediateField.adjoin K S` 与 `Algebra.adjoin K S` 的超越次数相同（代数扩张不改变超越次数）；
- `trdeg_intermediateFieldAdjoin_linearForms_eq_finrank`：**论文中的生成域版抽象秩定理**——由线性形式生成的域 `IntermediateField.adjoin` 的超越次数 = `C` 的行空间维数。

`lean/verify_lean.ps1` 给出本机完整重编译命令；`lean/PolylogRank/Main.lean` 的公理审计输出为

```text
'PolylogRank.exists_right_inv_of_linearIndependent_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
'PolylogRank.algebraicIndependent_linearForms' depends on axioms: [propext, Classical.choice, Quot.sound]
'PolylogRank.trdeg_algebraAdjoin_of_algebraicIndependent' depends on axioms: [propext, Classical.choice, Quot.sound]
'PolylogRank.trdeg_linearForms_of_independent_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
'PolylogRank.trdeg_algebraAdjoin_linearForms_eq_finrank' depends on axioms: [propext, Classical.choice, Quot.sound]
'PolylogRank.trdeg_intermediateField_adjoin_eq_algebra_adjoin' depends on axioms: [propext, Classical.choice, Quot.sound]
'PolylogRank.trdeg_intermediateFieldAdjoin_linearForms_eq_finrank' depends on axioms: [propext, Classical.choice, Quot.sound]
```

无 `sorry`，无额外公理。生成域版的秩定理现已与论文定理 A 的抽象形式一致；Dirichlet L-值实例化、OAI 的 `DirichletOverOne.assembled` 接入仍待下一步。
- **只处理单位根处**的 \(\mathrm{Li}_n\)，不是任意有理点 \(q\) 的秩公式。任意有理点情形参见我们之前的条件性笔记 [`trilog-rank-degree-five`](https://github.com/xingxue-ux/trilog-rank-degree-five)（依赖 Derrab 论文的 (O),(R)）。
- **不是五度 Ramakrishnan，也不依赖 Goel 预印本**。这里没有定义 \(K_5\) 或 Beilinson 调节子。
- 定理证明中的 π^n 事实（奇偶性不匹配的原始 L-值属于 \(\overline{\mathbb Q}\pi^n\subset\mathbb F_1\)）是经典 Dirichlet L-值显式公式，本仓库未在 Lean 中形式化。

## 复现

```sh
python scripts/root_rank_table.py
```

脚本只用 Python 标准库，枚举 \((\mathbb Z/d\mathbb Z)^\times\) 的所有乘法特征、计算导子与奇偶性，输出并断言闭式公式。

## 引用外部资源

- OpenAI Math Lean 库：<https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1>
- `FourRows-Lean`：<https://github.com/lixiang90/FourRows-Lean>
- `Li2Transcendental`：<https://github.com/siqiliu-tsinghua/Li2Transcendental>
