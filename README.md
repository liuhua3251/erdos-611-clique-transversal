# Erdős Problem 611 in Lean 4 — the Bollobás–Erdős clique‑transversal threshold

[![CI](https://github.com/liuhua3251/erdos-611-clique-transversal/actions/workflows/ci.yml/badge.svg)](https://github.com/liuhua3251/erdos-611-clique-transversal/actions/workflows/ci.yml)
[![Lean](https://img.shields.io/badge/Lean-v4.36.0-0052cc)](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
[![Mathlib](https://img.shields.io/badge/Mathlib-v4.36.0-7e57c2)](https://github.com/leanprover-community/mathlib4/releases/tag/v4.36.0)
[![sorry](https://img.shields.io/badge/sorry-0-brightgreen)](#formal-statement-and-axiom-audit)
[![axioms](https://img.shields.io/badge/axioms-propext%20%C2%B7%20Classical.choice%20%C2%B7%20Quot.sound-brightgreen)](#formal-statement-and-axiom-audit)
[![License](https://img.shields.io/badge/license-Apache--2.0-blue)](LICENSE)

> **If every maximal clique of an $n$-vertex graph has at least $n + 3 - 2\sqrt n$ vertices, then a
> single vertex lies in all of them — and $n + 3 - 2\sqrt n$ cannot be lowered.**
> A complete, machine-checked proof of both solved variants of
> [Erdős Problem 611](https://www.erdosproblems.com/611), stated exactly as in
> [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/611.lean).

## The theorem

For a finite simple graph $G$, a **clique** in the sense of Erdős is an *inclusion‑maximal*
complete subgraph, and the **clique transversal number** $\tau(G)$ is the least number of vertices
meeting every clique with at least two vertices.

Erdős, Gallai and Tuza asked how large the cliques of an $n$-vertex graph must be to make
$\tau(G)$ small. For the extreme case $\tau(G) = 1$ there is an exact answer:

| | Statement | Lean |
|---|---|---|
| **Theorem** (Bollobás–Erdős) | If every maximal clique of $G$ has $\ge n + 3 - 2\sqrt n$ vertices, then $\tau(G) = 1$. | `Erdos611.erdos_611.variants.bollobas_erdos` |
| **Sharpness** | For every $m \ge 2$ there is a graph on $n = m^2$ vertices whose maximal cliques all have $\ge n + 2 - 2\sqrt n$ vertices, yet $\tau(G) \ge 2$. | `Erdos611.erdos_611.variants.bollobas_erdos_sharp` |

Both are recorded in formal-conjectures as `@[category research solved]` with `sorry`; this
repository proves them **verbatim** (same names, same types, same definitions).

## Mathematical proof sketch

A vertex lies in every maximal clique iff it is **universal** (adjacent to all others), so the
theorem amounts to the following key lemma, which in the complement graph $H = \overline G$ is the
Bollobás–Cockayne bound $i(H) \le n + 2 - 2\sqrt n$ on the independent domination number.

> **Key lemma.** If $G$ has no universal vertex, some maximal clique $C$ has $4n \le (n-|C|+2)^2$,
> i.e. $|C| \le n + 2 - 2\sqrt n$.

1. **Minimum clique.** Let $C$ be a maximal clique of minimum size $k$, $T = V \setminus C$, $t = n-k$.
   For $y \in T$ let $A_y \subseteq C$ be the non‑neighbours of $y$ in $C$ (non‑empty, as $C$ is maximal).
2. **Exchange.** $(C \setminus A_y) \cup \{y\}$ is a clique; extend it to a maximal clique $J$. Every
   added vertex lies in $B_y = \{z \in T\setminus\{y\} : z \sim y,\ A_z \subseteq A_y\}$, and $|J| \ge k$,
   so $|A_y| \le 1 + |B_y|$.
3. **Minimum cover.** No vertex is universal, so the sets $A_y$ cover $C$. Take a cover
   $T_0 \subseteq T$ of minimum size $r$. If $z \in B_y \cap T_0$ then $A_z \subseteq A_y$ and $z$ could be
   dropped, so $B_y \subseteq T \setminus T_0$ for $y \in T_0$.
4. **Double counting.** With $d(x) = \#\{y \in T_0 : x \in A_y\}$ and $D = \max d$:
   $$ (k-1) + D \;\le\; \sum_{x\in C} d(x) \;=\; \sum_{y\in T_0}|A_y| \;\le\; r + \sum_{y \in T_0}|B_y| \;\le\; r + (t-r)\,D,$$
   since each $z \in T \setminus T_0$ lies in at most $d(x_z) \le D$ sets $B_y$ (pick $x_z \in A_z$).
5. **Arithmetic.** Here $1 \le D \le r \le t$. If $t > r$, step 4 gives
   $k \le r + 1 + (t-r-1)D \le r + 1 + (t-r-1)r = r(t-r) + 1 \le t^2/4 + 1$. If $t = r$, it gives
   $k \le r + 1 - D \le t \le t^2/4 + 1$. In both cases $4n = 4k + 4t \le (t+2)^2$.

Then the hypothesis $|C| \ge n + 3 - 2\sqrt n$ is impossible, so a universal vertex $u$ exists and
$\{u\}$ is a clique transversal; it is minimum because every maximal clique has
$\ge n + 3 - 2\sqrt n = (\sqrt n - 1)^2 + 2 \ge 2$ vertices.

**Sharpness.** Let $H$ be the corona of $K_m$ ($m$ centres forming a clique, each with $m-1$ pendant
leaves) and $G = \overline H$. A maximal clique of $G$ contains at most one centre and all leaves of
every omitted centre, so it has $\ge (m-1)^2 + 1 = m^2 + 2 - 2m$ vertices. $H$ has no isolated
vertex, so every vertex of $G$ is avoided by some maximal clique: $\tau(G) \ge 2$.

| Mathematics | Lean declaration | File |
|---|---|---|
| maximal cliques exist; a minimum one exists | `exists_isMaxClique_superset`, `exists_isMaxClique_min_card` | [`Erdos611/Exchange.lean`](Erdos611/Exchange.lean) |
| exchange inequality $\lvert A_y\rvert \le 1 + \lvert B_y\rvert$ (step 2) | `card_nonNbrs_le` | [`Erdos611/Exchange.lean`](Erdos611/Exchange.lean) |
| final arithmetic (step 5) | `arith_key` | [`Erdos611/Exchange.lean`](Erdos611/Exchange.lean) |
| key lemma (steps 1–5) | `exists_isMaxClique_four_mul_card_le` | [`Erdos611/Exchange.lean`](Erdos611/Exchange.lean) |
| universal vertex, $\tau(G) = 1$ | `exists_universal`, `cliqueTransversalNumber_eq_one` | [`Erdos611/Threshold.lean`](Erdos611/Threshold.lean) |
| Bollobás–Erdős theorem | `CliqueTransversal.bollobas_erdos` | [`Erdos611/Threshold.lean`](Erdos611/Threshold.lean) |
| corona complement, clique sizes, $\tau \ge 2$ | `coronaCompl`, `card_ge_of_isMaxClique`, `two_le_cliqueTransversalNumber` | [`Erdos611/Sharp.lean`](Erdos611/Sharp.lean) |
| sharpness | `CliqueTransversal.bollobas_erdos_sharp` | [`Erdos611/Sharp.lean`](Erdos611/Sharp.lean) |

## Formal statement and axiom audit

The audited surface is [`Challenge.lean`](Challenge.lean) (imports only Mathlib); its definitions
are those of formal-conjectures, copied verbatim:

```lean
def SimpleGraph.cliqueSizes {V : Type} (G : SimpleGraph V) : Set ℕ :=
  { k | ∃ S : Finset V, Maximal (fun T : Finset V => G.IsClique (T : Set V)) S ∧ S.card = k }

def SimpleGraph.IsBigMaximalClique (G : SimpleGraph V) (s : Finset V) : Prop :=
  Maximal (fun t : Finset V ↦ G.IsClique (t : Set V)) s ∧ 2 ≤ s.card

def SimpleGraph.IsCliqueTransversal (G : SimpleGraph V) (T : Finset V) : Prop :=
  ∀ s, G.IsBigMaximalClique s → ∃ v ∈ s, v ∈ T

noncomputable def SimpleGraph.cliqueTransversalNumber (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ T : Finset V, G.IsCliqueTransversal T ∧ T.card = k}

def Erdos611.AllMaximalCliquesAtLeast {V : Type} (G : SimpleGraph V) (k : ℝ) : Prop :=
  ∀ s ∈ G.cliqueSizes, k ≤ (s : ℝ)

theorem Erdos611.erdos_611.variants.bollobas_erdos :
    ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
      AllMaximalCliquesAtLeast G ((n : ℝ) + 3 - 2 * Real.sqrt (n : ℝ)) →
        G.cliqueTransversalNumber = 1

theorem Erdos611.erdos_611.variants.bollobas_erdos_sharp :
    ∀ m : ℕ, 2 ≤ m → ∃ G : SimpleGraph (Fin (m ^ 2)),
      AllMaximalCliquesAtLeast G ((m : ℝ) ^ 2 + 2 - 2 * (m : ℝ)) ∧
        2 ≤ G.cliqueTransversalNumber
```

```text
'Erdos611.erdos_611.variants.bollobas_erdos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos611.erdos_611.variants.bollobas_erdos_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No `sorry`, no `native_decide`, no custom axioms. Reproduce:

```bash
lake exe cache get
lake --wfail build
./scripts/verify-comparator.sh   # Linux + bubblewrap: Lean, NanoDa and con-ron kernels
```

### What has been checked

- `lake --wfail build`: zero errors, zero warnings (the two deliberate holes of `Challenge.lean`
  are exempted from the `sorry` warning in `lakefile.toml`).
- `lake comparator` from the Lean v4.36.0 toolchain, with the **Lean, NanoDa and con-ron**
  kernels as Palomar runs it: *"Your solution is okay!"*
- The fully elaborated (`pp.all`) definitions and theorem types of `Challenge.lean` and
  `Solution.lean` are identical.
- **Transfer to formal-conjectures:** recompiled against formal-conjectures (Lean and Mathlib
  v4.33.1), the library proves `type_of% @Erdos611.erdos_611.variants.bollobas_erdos` and
  `type_of% @Erdos611.erdos_611.variants.bollobas_erdos_sharp`, with the same three axioms.

## Repository layout

```text
Challenge.lean            the statement of record (Mathlib only, verbatim from formal-conjectures)
Solution.lean             same declarations, proved from the library
Erdos611/Defs.lean        cliques, clique sizes, clique transversals, τ(G)
Erdos611/Exchange.lean    key lemma: small maximal clique without a universal vertex
Erdos611/Threshold.lean   the Bollobás–Erdős theorem
Erdos611/Sharp.lean       the corona-complement construction
comparator.json           what Comparator checks
formalization.yaml        Palomar metadata (sources, scope, automation, review)
```

## Palomar and formal-conjectures

This repository follows the [Palomar Registry](https://palomar-registry.org/) template and policy
(Challenge/Solution pair, `comparator.json`, `formalization.yaml`, `module` headers). Submissions
go through the form at <https://submit.palomar-registry.org/>. Once registered, the Palomar entry
is the link expected by formal-conjectures for a `@[formal_proof]` annotation on a
`research solved` statement.

**Status:** not yet registered.

## Related work

- The statements come from [formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/611.lean)
  (Apache-2.0).
- The aggregator [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents)
  contains separate machine-generated proofs of the same two statements. They were not used here.
- Bollobás, B. and Cockayne, E. J., *Graph-theoretic parameters concerning domination,
  independence, and irredundance*, J. Graph Theory 3 (1979), 241–249.
- Erdős, P., Gallai, T. and Tuza, Zs., *Covering the cliques of a graph with vertices*,
  Discrete Math. 108 (1992), 279–289.

The proof was written with the help of an AI coding agent (Claude Code) under the maintainer's
direction; see `automation` in [`formalization.yaml`](formalization.yaml).

## License

Apache License 2.0. See [LICENSE](LICENSE).

---

## 中文导读

**一句话：** 一个 $n$ 点图里，如果每个极大团都至少有 $n+3-2\sqrt n$ 个点，那么一定有一个点同时落在所有极大团里；而且这个阈值不能再降低。本仓库在 Lean 4 中完整证明了这两件事，没有 `sorry`，只用三条标准公理。

- **题目来源：** [Erdős 问题 611](https://www.erdosproblems.com/611)，研究“团横截数” $\tau(G)$：最少用几个点能碰到所有（至少两个点的）极大团。Google DeepMind 的 formal-conjectures 把 Bollobás–Erdős 定理及其锐利性记为两个 `research solved` 变体，但一直是 `sorry`。本仓库逐字沿用其定义和命题。
- **证明思路：** “有一个点在所有极大团里”等价于“有一个点和其余所有点相邻”。所以只需证明：没有这种点时，一定存在一个不超过 $n+2-2\sqrt n$ 的极大团（换到补图上就是 Bollobás–Cockayne 的独立控制数界）。取最小的极大团 $C$，做两步：
  1. **交换论证**：把 $C$ 里与外点 $y$ 不相邻的部分换成 $y$，再扩成极大团；它不能比 $C$ 小，由此得到 $|A_y|\le 1+|B_y|$；
  2. **最小覆盖加双重计数**：$t>r$ 时得到 $k\le r(t-r)+1\le t^2/4+1$；$t=r$ 时得到 $k\le r+1-D\le t\le t^2/4+1$。两种情形都有 $4n\le(t+2)^2$。
- **锐利性构造：** 取 $K_m$ 的“冠图”（每个顶点挂 $m-1$ 个叶子）的补图。它的每个极大团至少有 $(m-1)^2+1$ 个点，但任何单个点都能被某个极大团避开。
- **校验：** `lake --wfail build` 零错误零警告；工具链自带的 `lake comparator` 用 Lean、NanoDa、con-ron 三个内核检查通过；在 formal-conjectures（v4.33.1）里用 `type_of%` 验证能推出上游的原始命题。
