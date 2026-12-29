# 单位根处的多对数与 Dirichlet L-值独立性

**一般阶 \(\mathrm{Li}_n\) 的一个秩公式，及三次对数情形**

日期：2026-12-29。作者：xingxue-ux（AI 辅助整理）。

---

## 摘要

设 \(\mathbb F_1\subset\mathbb C\) 为 1-动机周期域（OpenAI OAI Lean 库中的 `F1`，包含 \(\overline{\mathbb Q}\) 与 \(\pi\)）。OpenAI Lean 库中的机器核验定理

\[
\texttt{DirichletOverOne.assembled}:\quad \texttt{DirichletOver}\ \mathbb F_1
\]

断言：所有 \(n\ge2\)、所有原始 Dirichlet 特征 \(\chi\)（满足 \(\chi(-1)=(-1)^{n-1}\)）的 L-值 \(L(n,\chi)\) 在 \(\mathbb F_1\) 上代数独立（见 §1、§5）。

对 \(N\ge1\) 记 \(\zeta_N=e^{2\pi i/N}\)。本文用有限傅里叶（特征）展开证明：

**定理 A（一般阶，矩阵形式）.** 对任意有限指标集 \(S\) 中的三元组 \((n,N,a)\)（\(n\ge2\)，\(N\ge1\)，\(0\le a<N\)），设 \(c_{(n,N,a),\chi}\) 是唯一表达式

\[
\mathrm{Li}_n(\zeta_N^a)=e_{n,N,a}+\sum_{\chi\in\mathcal D_n(N)}c_{(n,N,a),\chi}\,L(n,\chi),
\qquad e_{n,N,a}\in\mathbb F_1,\quad c_{(n,N,a),\chi}\in\overline{\mathbb Q},
\]

其中 \(\mathcal D_n(N)\) 是导子（conductor）整除 \(N\)、且 \(\chi(-1)=(-1)^{n-1}\) 的原始 Dirichlet 特征。则

\[
\operatorname{trdeg}_{\mathbb F_1}
\mathbb F_1\bigl(\mathrm{Li}_n(\zeta_N^a):(n,N,a)\in S\bigr)
=\operatorname{rank}_{\mathbb F_1}\bigl(c_{(n,N,a),\chi}\bigr).
\]

由于系数在 \(\overline{\mathbb Q}\subset\mathbb F_1\) 中，右端的秩也可在 \(\overline{\mathbb Q}\) 上计算。

**定理 B（固定阶与层的完整单位根族）.** 对 \(n\ge2\)、\(N\ge1\)，

\[
\operatorname{trdeg}_{\mathbb F_1}
\mathbb F_1\bigl(\mathrm{Li}_n(\zeta_N^a):0\le a<N\bigr)
=\#\bigl\{\chi\ \text{原始}:\operatorname{cond}(\chi)\mid N,\
\chi(-1)=(-1)^{n-1}\bigr\}.
\]

该计数对 \(N\ge3\) 与 \(n\) 的奇偶性无关，因而有闭式：

\[
\operatorname{trdeg}_{\mathbb F_1}
\mathbb F_1\bigl(\mathrm{Li}_n(\zeta_N^a):0\le a<N\bigr)
=
\begin{cases}
\varphi(N)/2, & N\ge3,\\[2mm]
1, & N\in\{1,2\}\ \text{且 } n\ \text{为奇数},\\[2mm]
0, & N\in\{1,2\}\ \text{且 } n\ \text{为偶数}.
\end{cases}
\tag{1bis}
\]

（模 \(N\) 的全部 Dirichlet 特征构成群 \(\widehat{(\mathbb Z/N\mathbb Z)^\times}\)，与导子整除 \(N\) 的原始特征一一对应；对 \(N\ge3\)，求值映射 \(\chi\mapsto\chi(-1)\in\{\pm1\}\) 是满同态，故两种奇偶性的特征各占一半：各有 \(\varphi(N)/2\) 个。）取 \(n=3\)（三次对数，\(K_5\)-权重）即有：

\[
\operatorname{trdeg}_{\mathbb F_1}
\mathbb F_1\bigl(\mathrm{Li}_3(\zeta_N^a):0\le a<N\bigr)
=\#\bigl\{\chi\ \text{原始偶特征}:\operatorname{cond}(\chi)\mid N\bigr\}
=\varphi(N)/2\quad(N\ge3),
\]

而 \(N=1,2\) 时二者都等于 \(1\)。例如 \(N=1,2,3,4,5,6,7,8,9,10\) 时该值依次为 \(1,1,1,1,2,1,3,2,3,2\)。

本文的证明以 OAI 机器核验的 `DirichletOverOne.assembled`（openai/math commit `0a7d702ba75db81ba09de7600adeefcd637588c1`）为外部输入；本仓库的 Lean 形式化状态见 §5 与 README。

---

## 1. 外部输入：OAI 的机器核验定理

以下定义与定理均来自 OpenAI 公开的 Lean 4 库 OAI（`openai/math`，commit `0a7d702ba75db81ba09de7600adeefcd637588c1`，Lean 4.34.1 + Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`）。

- `OAI.NumberTheory.Transcendence.MixedTate.F1` 是 1-动机周期域（`IsOneMotivic.periodField`），是 \(\overline{\mathbb Q}\) 的中间域，包含 \(\pi\)（亦见 `F1` 含 Tate 周期 \(2\pi i\)）。`mzvField` 是 \(\overline{\mathbb Q}\) 由所有 MZV 生成的中间域。
- `OAI.NumberTheory.Transcendence.MixedTate.DLIndex` 是以下数据的结构：正整数 \(n\ge2\)、模 \(N\ge1\) 的一个原始 Dirichlet 特征 \(\chi\)，并且给出字段 `parity : χ (-1) = (-1) ^ (n - 1)`；其值 `DLIndex.val` 定义为 \(L(\chi,n)=L(n,\chi)\)（`LSeries` 在 \(n\) 处的值）。
- `OAI.NumberTheory.Transcendence.MixedTate.DirichletOver F`（文件 `MixedTate/Dirichlet/Over.lean`）是两个陈述的合取：
  \[
  \texttt{all}:\quad \mathrm{AlgebraicIndependent}\ F\ \texttt{DLIndex.val},
  \]
  \[
  \texttt{nontriv}:\quad \mathrm{AlgebraicIndependent}\ (F\sqcup\mathrm{mzvField})\
  \text{(非平凡 }\chi\text{ 的 }DLIndex.val\text{)}.
  \]
- 定理 `DirichletOverOne.assembled : DirichletOverOne`（文件 `Proofs/CommonPeriodFields.lean` 第 413–416 行），其中 `DirichletOverOne := DirichletOver F1`（`MixedTate/OverOne.lean`）。它由 `PolylogVelocityTheorem.assembled` 经 `DirichletOverOne.assemblyStep` 组装（`MixedTate/Dirichlet/Proof.lean`）。

因此，把 `DirichletOverOne.assembled` 作为已证定理，可得：

> **(D)** 族 \(\bigl(L(n,\chi)\bigr)_{(n,\chi)}\) 在 \(\mathbb F_1\) 上代数独立，其中 \((n,\chi)\) 遍历所有 \(n\ge2\) 与原始 \(\chi\) 满足 \(\chi(-1)=(-1)^{n-1}\) 的 `DLIndex`；同样地，非平凡 \(\chi\) 的 L-值在 \(\mathbb F_1\operatorname{mzvField}\) 上代数独立。

在本文中只用到 (D) 的第一部分（`all`）。

我们还需一条标准事实（Dirichlet 特征的功能方程；下称“π^n 事实”）：

> **(P)** 若 \(\chi\) 是导子 \(d\) 的原始特征，且 \(\chi(-1)\neq(-1)^{n-1}\)，则
> \[
> L(n,\chi)\in \overline{\mathbb Q}\,\pi^n\ \subset\ \mathbb F_1.
> \]
> 这是原始 Dirichlet L-值在正整数的经典显式公式（用广义 Bernoulli 数/功能方程；偶特征与奇特征分别对应 \(\zeta(2k)\) 型与 \(\beta(2k+1)\) 型，例如 \(\zeta(2)=\pi^2/6\)、\(\beta(3)=\pi^3/32\)）。注意这与 `DLIndex.parity` 互为补集：该条件恰好是使 \(L(n,\chi)\) 成为超越周期的那一半。

---

## 2. 有限傅里叶展开

固定 \(n\ge2\)、\(N\ge1\)。对 \(d\mid N\) 及单位 \(u\in(\mathbb Z/d\mathbb Z)^\times\)，定义

\[
g_d(u)=d^{-n}\zeta\!\left(n,\frac{u}{d}\right),
\]

其中 \(\zeta(n,x)=\sum_{k\ge0}(x+k)^{-n}\) 为 Hurwitz zeta。对任意 \(a\in\{1,\dots,N\}\)，令 \(g=\gcd(a,N)\)，\(d=N/g\)，\(u=a/g\)（于是 \(u\) 模 \(d\) 为单位），则

\[
\sum_{\substack{m\ge1\\m\equiv a\pmod N}}\frac{1}{m^n}
=N^{-n}\zeta\!\left(n,\frac{a}{N}\right)
=\left(\frac dN\right)^n g_d(u).
\tag{1}
\]

（把 \(m=a+kN=g(u+kd)\) 代入即可。）因此，对 \(b\in\mathbb Z/N\mathbb Z\)，

\[
\mathrm{Li}_n(\zeta_N^b)=\sum_{a=1}^{N}\zeta_N^{ba}\,
N^{-n}\zeta\!\left(n,\frac{a}{N}\right).
\tag{2}
\]

另一方面，对任意模 \(d\) 的 Dirichlet 特征 \(\chi\)（即在单位群上取非零值、在非单位上取 0 的乘法特征），由特征正交性：

\[
g_d(u)=\frac{1}{\varphi(d)}\sum_{\chi\bmod d}\overline{\chi(u)}\,L(n,\chi),
\tag{3}
\]

因为

\[
\sum_{v\in(\mathbb Z/d)^\times}\chi(v)\,g_d(v)
=d^{-n}\sum_{v=1}^{d}\chi(v)\zeta\!\left(n,\frac vd\right)=L(n,\chi).
\]

每个模 \(d\) 的特征 \(\chi\) 是唯一原始特征 \(\chi^*\)（导子 \(m\mid d\)）的诱导，且

\[
L(n,\chi)=\Bigl(\prod_{\substack{p\mid d\\p\nmid m}}
\bigl(1-\chi^*(p)p^{-n}\bigr)\Bigr)\,L(n,\chi^*).
\tag{4}
\]

（Euler 因子非零，且属于 \(\overline{\mathbb Q}\)。）

把 (4) 代入 (3)，再把 (1) 代入 (2)，并按原始特征的奇偶性分类：匹配奇偶性 \(\chi(-1)=(-1)^{n-1}\) 者给出 \(L(n,\chi^*)\) 项；不匹配者由 (P) 属于 \(\mathbb F_1\)（准确地说是 \(\overline{\mathbb Q}\pi^n\subset\mathbb F_1\)）。于是得到存在性与唯一性的表达式

\[
\mathrm{Li}_n(\zeta_N^a)
=e_{n,N,a}+\sum_{\chi\in\mathcal D_n(N)}c_{(n,N,a),\chi}\,L(n,\chi),
\qquad e_{n,N,a}\in\mathbb F_1,\quad c_{(n,N,a),\chi}\in\overline{\mathbb Q}.
\tag{5}
\]

唯一性来自 (D)：不同的匹配原始特征对应的 \(L(n,\chi)\) 在 \(\mathbb F_1\) 上代数独立（特别地线性独立），而 (P) 项已在基域 \(\mathbb F_1\) 中。系数具体为有理数、\(\varphi(d)^{-1}\) 与特征值、Euler 因子的乘积，故确在 \(\overline{\mathbb Q}\) 中。

---

## 3. 线性代数引理

**引理 1.** 设 \(K\) 为域，\(L/K\) 为域扩张，\(\{x_j\}_{j\in J}\) 是 \(L\) 中在 \(K\) 上代数独立的一族（\(J\) 有限）。若 \(y_i=\sum_j c_{ij}x_j\)（\(c_{ij}\in K\)，\(i\in I\) 有限），则

\[
\operatorname{trdeg}_K K(y_i:i\in I)
=\operatorname{rank}_K(c_{ij})_{i,j}.
\tag{6}
\]

**证明.** 设系数向量的行空间维数为 \(r\)。取行空间中一组基 \(b_1,\dots,b_r\)（每个 \(b_k\) 是系数行的 \(K\)-线性组合），并令 \(z_k=\sum_j b_{k,j}x_j\)。于是每个 \(y_i\in K(z_1,\dots,z_r)\)，反过来每个 \(b_k\) 是行的组合，故每个 \(z_k\in K(y_i)\)；因此
\[
K(y_i:i\in I)=K(z_1,\dots,z_r).
\]
（这里的“域”均指 \(K\) 与这些线性形式生成的子域。）向量 \(b_1,\dots,b_r\in K^J\) 线性无关，可延拓为 \(K^J\) 的一组基 \(b_1,\dots,b_r,\dots\)。把坐标从原始基 \(\{e_j\}\) 变为这组基，是 \(K\)-线性可逆变换，诱导多项式代数 \(K[X_j]\) 的一个 \(K\)-代数自同构。由于 \(x_j\) 代数独立，映射 \(K[X_j]\to L\)，\(X_j\mapsto x_j\) 是单射；复合该自同构后，所有 \(w_k=\sum_j b_{k,j}x_j\)（含 \(z_k\)）仍代数独立。特别地子族 \(z_1,\dots,z_r\) 代数独立。于是
\[
\operatorname{trdeg}_K K(y_i:i\in I)=\operatorname{trdeg}_K K(z_1,\dots,z_r)=r.
\]
\(\square\)

把这个引理与 (5) 及 (D) 结合起来：取 \(K=\mathbb F_1\)、\(L=\mathbb C\)（或包含所有值的域），不可数多个 \(L(n,\chi)\) 中只需考虑出现在有限族 \(S\) 中的有限多个（它们代数独立），基域项 \(e_{n,N,a}\in\mathbb F_1\) 不影响超越次数；于是立即得定理 A。

---

## 4. 定理 B 的证明：特征矩阵的秩

固定 \(n,N\)。由定理 A，只需证明当 \(S=\{(n,N,a):0\le a<N\}\) 时系数矩阵在列 \(\mathcal D_n(N)\) 上的秩（行指标 \(a=0,\dots,N-1\)）等于 \(\#\mathcal D_n(N)\)。

利用 (1) 与 \(a\mapsto(d,u)\) 的对应（\(d=N/\gcd(a,N)\)，\(u=a/\gcd(a,N)\)），把 \(a\in\{1,\dots,N\}\) 与所有对 \((d,u)\) 对应起来，其中 \(d\mid N\) 且 \(u\in(\mathbb Z/d\mathbb Z)^\times\)；这是一个双射（两边大小均为 \(\sum_{d\mid N}\varphi(d)=N\)）。在这一对应下，\(\mathrm{Li}_n\) 的值（作为 \((d,u)\)-行的函数）由 \(g_d(u)\) 的带非零有理系数的线性组合给出（见 (2) 的傅里叶系数排列；这里 \(a=N\) 对应 \(d=1\)，\(u=1\) 类，正确处理了 \(\zeta(n)\) 项）。

对每个 \(d\mid N\)，把 \(g_d(u)\)（\(u\in U_d\)）按 (3) 用模 \(d\) 的所有特征展开。把特征按其唯一原始导子 \(m\mid d\) 分组；由 (4)，\(L(n,\chi)\) 是原始 \(L(n,\chi^*)\) 的代数倍数。忽略那些导子不整除 \(N\) 的（不会出现）。因此，全部行的空间是 \(\bigoplus_{d\mid N}\mathrm{Func}(U_d)\) 的坐标函数，而列向量（按原始特征 \(\chi^*\) 导子 \(m\) 排列）在所有行 \((d,u)\) 上的值为：当 \(m\nmid d\) 时为 0；当 \(m\mid d\) 时正比于 \(\overline{\chi^*(u)}\)（加上来自模 \(d\) 中同导子特征的组合，但三角结构关键是对 \(d<m\) 为 0）。

于是系数矩阵（行按 \(d\) 的整除关系递增排列，列按原始导子 \(m\) 排列）是块下三角的：对角块（行 \(d=m\) 的 \(U_m\)，列导子恰为 \(m\) 的原始特征）由不同乘法特征 \(\chi^*\) 在 \(U_m\) 上的取值组成。不同的乘法特征是 \(U_m\) 上函数空间中的线性无关向量（特征的正交性/标准事实），所以对角块列满秩。因此整个系数矩阵列满秩，秩等于列数 \(\#\mathcal D_n(N)\)。这就证明了定理 B。

**注 4.1.** 若只想得到单个 \(\mathrm{Li}_n(\zeta_N^a)\) 超越于 \(\mathbb F_1\)，定理 B 给出当 \(\#\mathcal D_n(N)>0\) 时整个族有正超越次数；但矩阵形式（定理 A）还可判定子族的精确相对超越次数及线性组合的独立性。

**注 4.2（三次对数）.** \(n=3\) 时 \(\mathcal D_3(N)\) 为导子整除 \(N\) 的原始**偶**特征（\(\chi(-1)=+1\)）。典型例子：
- \(N=1,2\)：\(\mathcal D_3=\{ \mathbf 1\}\)，故 \(\operatorname{trdeg}=1\)：\(\mathrm{Li}_3(1)=\zeta(3)\)，\(\mathrm{Li}_3(-1)=-\frac34\zeta(3)\) 在 \(\mathbb F_1\) 上生成同一个一次超越扩张；
- \(N=3\)：只有主特征（偶），\(\operatorname{trdeg}=1\)；\(\mathrm{Li}_3(\omega)\)、\(\mathrm{Li}_3(\omega^2)\) 均为 \(\overline{\mathbb Q}\pi^3\) 与 \(\overline{\mathbb Q}\zeta(3)\) 的线性组合；
- \(N=4\)：\(\operatorname{trdeg}=1\)：\(\mathrm{Li}_3(i)\)、\(\mathrm{Li}_3(-i)\) 与 \(\zeta(3),\pi^3\) 线性相关；
- \(N=5\)：\(\mathcal D_3(5)\) 包含主特征与模 \(5\) 的二次偶特征，故 \(\operatorname{trdeg}=2\)：四次单位根值（\(\zeta_5^a\)，\(a=0,\dots,4\)）在 \(\mathbb F_1\) 上生成超越次数 \(2\) 的域，对应 \(L(3,\chi_5)\) 与 \(\zeta(3)\)；
- \(N=7\)：3 个偶原始特征（主特征 + 两个阶 3 的偶特征），\(\operatorname{trdeg}=3\)。

一般 \(N\) 的数值由脚本 `scripts/root_rank_table.py` 计算（见 §6）。

---

## 5. 依赖与诚实边界

1. **外部输入**：本文唯一的外部超越性输入是 OAI 的机器核验定理 `DirichletOverOne.assembled`（`DirichletOver F1`）。它在 `openai/math` commit `0a7d702ba75db81ba09de7600adeefcd637588c1` 的 Lean 源码中，由 `Proofs/CommonPeriodFields.lean` 的 `assembled` 定理给出；上游仓库已由 Lean 4.34.1 内核检查，并有 `FourRows-Lean`（commit `1ceb706016af0a764a3441417a2f0d84ed5b5110`）的源代码审计。本仓库 **没有** 在本机重新编译全部 OAI 库（约 4,054 个模块，内存/时间代价大），也没有独立重写其几何/速度理论证明。因此本文是“以上游机器核验定理为黑箱的论文级推演”；严格的机器核验合成版本（把本文的代数步骤形式化并 import OAI）留作下一步（见 README 的 Lean 状态）。另一方面，本文的线性代数核心已经形式化并通过 Lean 4.34.1 核验：`lean/PolylogRank/LinearForms.lean`（线性无关线性形式的代数独立性）、`lean/PolylogRank/Trdeg.lean`（`Algebra.adjoin` 版抽象秩定理，超越次数 = 系数行空间维数）与 `lean/PolylogRank/FieldAdjoin.lean`（桥梁：`IntermediateField.adjoin` 与 `Algebra.adjoin` 的超越次数相同，从而得到论文使用的生成域版抽象秩定理；`Main.lean` 公理审计只含三条标准公理）。
2. **不是一般有理点的秩公式。** 本文只处理**单位根**处的 \(\mathrm{Li}_n\)。任意有理数 \(q\)（如 \(1/3,1/2,2\)）处的秩公式是我们此前工作 `trilog-rank-degree-five` 中在 Derrab 论文的 (O),(R) 下得到的条件性定理，现未由 OAI 的 Dirichlet 定理推出；那需要额外的轨道/速度论证（OAI 库中 `PolylogVelocityTheorem` 只处理单位根值，见 `Dirichlet/Velocity.lean` 的 `IsOfFinOrder` 假设）。把一般有理点情形的 (O),(R) 形式化仍是未完成的更大目标。
3. **不是五度 Ramakrishnan。** 本文的结果是单位根处具体多对数值在 \(\mathbb F_1\) 上的相对超越次数；它不定义 \(K_5\)，不证明 Beilinson 调节子在 \(K_5\) 上的单射性，也不依赖于五度 Ramakrishnan 的证明。
4. **定理 B 的计数假设**：在固定 \((n,N)\) 时使用的是所有导子整除 \(N\) 的原始特征（含主特征 \(\mathbf 1\)，当 \(n\) 奇数时它的 L-值 \(\zeta(n)\) 匹配；当 \(n\) 偶数时主特征不匹配且 \(\zeta(n)\in\overline{\mathbb Q}\pi^n\subset\mathbb F_1\)）。奇偶性约定严格按 OAI 的 `DLIndex.parity : χ (-1) = (-1) ^ (n - 1)`。
5. **π^n 事实 (P)** 是经典 Dirichlet L-值显式公式（标准教材事实），本文未在 Lean 中形式化它。

---

## 6. 复现

```sh
python scripts/root_rank_table.py        # 打印 N ≤ 20、n = 2,3,4,5,6 的计数表
```

脚本独立枚举 \((\mathbb Z/d\mathbb Z)^\times\) 的乘法特征、检验原始性（导子）与奇偶性，输出 `results/root_rank_table.json` 与 Markdown 摘要。它验证的是定理 B 右端的组合计数，不是超越性本身。

---

## 7. 参考文献与链接

- OpenAI，*Monodromy and algebraic relations among periods*，2026-12-11，openai/math `preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026`。
- OpenAI，*Algebraic independence of odd zeta values*，2026-12-11，同上仓库。
- OpenAI Lean 库：<https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean>
  - `lean/OAI/NumberTheory/Transcendence/MixedTate/Dirichlet/Index.lean`（`DLIndex`）
  - `lean/OAI/NumberTheory/Transcendence/MixedTate/Dirichlet/Over.lean`（`DirichletOver`）
  - `lean/OAI/NumberTheory/Transcendence/MixedTate/Dirichlet/Proof.lean`（`DirichletOverOne.assemblyStep`）
  - `lean/OAI/NumberTheory/Transcendence/MixedTate/Dirichlet/Velocity.lean`（`PolylogVelocity`，一般 \(k\ge2\)，单位根处）
  - `lean/OAI/NumberTheory/Transcendence/Proofs/CommonPeriodFields.lean`（`DirichletOverOne.assembled`，第 413–416 行）
  - `lean/OAI/NumberTheory/Transcendence/MixedTate/OverOne.lean`、`OneField.lean`、`MZVField.lean`
- `FourRows-Lean`：<https://github.com/lixiang90/FourRows-Lean>（commit `1ceb706016af0a764a3441417a2f0d84ed5b5110`；OAI 源代码审计与低内存编译补丁）。
- `Li2Transcendental`：<https://github.com/siqiliu-tsinghua/Li2Transcendental>（commit `9b1b8681fc28c2817712f312f75ec0d5346491e8`；重量 2 的 Lean 先例）。
- 我们的三次对数笔记：`trilog-rank-degree-five`（<https://github.com/xingxue-ux/trilog-rank-degree-five>）与仓库内 [note.md](../../trilog-rank-degree-five/paper/note.md)。
- A. Derrab，*On the algebraic independence of polylogarithms at algebraic points*，`abderr03/polylogarithms-at-algebraic-points`，2026-12-13（条件性 (O),(R) 秩定理；本文不使用其结论）。
