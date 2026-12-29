# 状态报告（2026-12-29）

## 已完成

### 论文（以 OAI 机器核验定理为外部输入）

论文 [paper/roots-of-unity-polylogs.md](../paper/roots-of-unity-polylogs.md) 给出：

- **定理 A（一般阶、矩阵形式）**：对任意有限族 \((n_i,N_i,a_i)\)（\(n_i\ge2\)），单位根处多对数值 \(\mathrm{Li}_{n_i}(\zeta_{N_i}^{a_i})\) 在 \(\mathbb F_1\) 上的相对超越次数等于其原始 Dirichlet L-值线性展开的系数矩阵秩。
- **定理 B（固定阶与层的完整单位根族）**：
  \[
  \operatorname{trdeg}_{\mathbb F_1}\mathbb F_1(\mathrm{Li}_n(\zeta_N^a):0\le a<N)
  =\#\{\chi\ \text{原始}:\operatorname{cond}(\chi)\mid N,\ \chi(-1)=(-1)^{n-1}\}
  =
  \begin{cases}
  \varphi(N)/2, & N\ge3,\\
  1, & N\le2,\ n\ \text{奇},\\
  0, & N\le2,\ n\ \text{偶}.
  \end{cases}
  \]
- **三次对数（\(n=3\)）**：例如 \(N=1,\dots,10\) 时依次为 \(1,1,1,1,2,1,3,2,3,2\)。
- 唯一的外部超越性输入是 OAI 的机器核验定理 `DirichletOverOne.assembled`（`DirichletOver F1`；见 `openai/math` commit `0a7d702ba75db81ba09de7600adeefcd637588c1`，`lean/OAI/NumberTheory/Transcendence/Proofs/CommonPeriodFields.lean` 第 413–416 行）。其余步骤（有限傅里叶展开、线性代数引理、特征矩阵秩的计算）是本文给出的论文级证明。
- 论文不依赖 Goel 的预印本、不依赖 Derrab 的 (O),(R) 条件性论文；也**不是**五度 Ramakrishnan，也不处理单位根以外的有理点。

### 已由 Lean 4.34.1 + Mathlib v4.34.1 内核编译通过的部分

见 [lean/PolylogRank/](../lean/PolylogRank/)：

| 定理 | 文件 | 内容 |
|---|---|---|
| `exists_right_inv_of_linearIndependent_rows` | `LinearForms.lean` | 行满秩矩阵有右逆 |
| `algebraicIndependent_linearForms` | `LinearForms.lean` | 代数独立族上的线性无关线性形式仍代数独立 |
| `trdeg_algebraAdjoin_of_algebraicIndependent` | `Trdeg.lean` | 代数独立有限族生成的代数之超越次数 = 基数 |
| `trdeg_linearForms_of_independent_rows` | `Trdeg.lean` | 线性无关行对应的线性形式生成代数之超越次数 = 行数 |
| `trdeg_algebraAdjoin_linearForms_eq_finrank` | `Trdeg.lean` | 系数矩阵行空间维数 = 线性形式生成代数之超越次数 |
| `trdeg_intermediateField_adjoin_eq_algebra_adjoin` | `FieldAdjoin.lean` | 对任意 `S`，`IntermediateField.adjoin K S` 与 `Algebra.adjoin K S` 的超越次数相同 |
| `trdeg_intermediateFieldAdjoin_linearForms_eq_finrank` | `FieldAdjoin.lean` | **生成域版抽象秩定理**：线性形式生成域的超越次数 = 系数矩阵行空间维数 |

审计：`Main.lean` 中七条定理的公理依赖均为 `[propext, Classical.choice, Quot.sound]`，无 `sorry`、无额外公理。本机完整重编译命令为 `powershell -ExecutionPolicy Bypass -File lean/verify_lean.ps1`。

### 计算核对

`scripts/root_rank_table.py` 枚举模 \(d\) 的乘法特征、导子、奇偶性，断言
\[
\#\{\chi\ \text{原始}:\operatorname{cond}\chi\mid N,\ \chi(-1)=(-1)^{n-1}\}
=\varphi(N)/2\quad(N\ge3)
\]
以及 \(N=1,2\) 的奇偶情形；对 \(1\le N\le20\)、\(n=2,\dots,6\) 通过。结果在 `results/root_rank_table.{json,md}`。

## 未完成 / 边界

1. **Lean 中尚未 `import OAI`**：本机已解压 OAI 源码（4,054 个 `.lean` 模块，来自 FourRows-Lean 的 `vendor/openai-lean.zip`，commit `0a7d702...`）到 `Li2Transcendental-解读/oai_base/`，但尚未编译。本机 15 GB RAM / 8 核，OAI 完整构建按上游说明需数小时和大量内存。因此 Lean 文件中目前没有直接引用 `DirichletOverOne.assembled`；论文以该上游机器核验定理为黑箱输入。
2. **π^n 事实未形式化**：不匹配奇偶性的原始 L-值属于 \(\overline{\mathbb Q}\pi^n\subset\mathbb F_1\) 是经典 Dirichlet L-值显式公式；论文未证明，Lean 未形式化。
3. **Dirichlet 特征计数的 Lean 形式化**：目前只有 Python 精确枚举与断言，尚未在 Lean 中证明。
4. **一般有理点的秩公式**：仍停留在 `trilog-rank-degree-five` 中依赖 Derrab (O),(R) 的条件性形式；本文只处理单位根处。
5. **不是五度 Ramakrishnan**：没有定义 \(K_5\)、Beilinson 调节子或 Bloch 群，也不声称调节子单射性。

## 后续可行步骤

1. 若资源允许，编译 OAI 的相关子集（至少覆盖 `DirichletOverOne.assembled` 的依赖闭包）并形式化 Dirichlet L-值到单位根多对数的傅里叶恒等式。
2. 将特征计数 `φ(N)/2` 在 Lean 中证明。
3. 若要攻一般有理点或五度 Ramakrishnan，需要新的算术输入（见此前仓库 `degree-five-ramakrishnan-proof` 的 §7.2 依赖状态）。
