/-
Copyright 2025 The Formal Conjectures Authors.
Modifications Copyright 2026 liuhua.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Lattice.Nat

@[expose] public section

/-!
# Erdős Problem 611: the Bollobás–Erdős threshold (statement)

For a finite graph `G`, a *clique* in the sense of Erdős is an inclusion-maximal complete
subgraph, and the *clique transversal number* `τ(G)` is the least number of vertices meeting every
maximal clique with at least two vertices.

[Erdős Problem 611](https://www.erdosproblems.com/611) asks how large the maximal cliques of an
`n`-vertex graph must be to force `τ(G)` to be small. Bollobás and Erdős proved the following
sharp threshold for `τ(G) = 1`, recorded on erdosproblems.com and in
`google-deepmind/formal-conjectures` as two `research solved` variants of Problem 611:

* `Erdos611.erdos_611.variants.bollobas_erdos`: if every maximal clique of `G` has at least
  `n + 3 - 2 √n` vertices, then `τ(G) = 1`;
* `Erdos611.erdos_611.variants.bollobas_erdos_sharp`: for every `m ≥ 2` there is a graph on
  `m²` vertices whose maximal cliques all have at least `m² + 2 - 2m` vertices, but `τ(G) ≥ 2`.

The definitions and the two statements below are copied verbatim, in name and in type, from
`FormalConjectures/ErdosProblems/611.lean` and
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Clique.lean` of
`google-deepmind/formal-conjectures` at commit `77fb06af`.

*References:*
- [erdosproblems.com/611](https://www.erdosproblems.com/611)
- [EGT92] Erdős, P., Gallai, T. and Tuza, Zs., *Covering the cliques of a graph with vertices*.
  Discrete Math. 108 (1992), 279–289.
- [BC79] Bollobás, B. and Cockayne, E. J., *Graph-theoretic parameters concerning domination,
  independence, and irredundance*. J. Graph Theory 3 (1979), 241–249.
-/

namespace SimpleGraph

variable {V : Type*}

/-- The set of sizes of the cliques (maximal complete subgraphs) of `G`. -/
def cliqueSizes {V : Type} (G : SimpleGraph V) : Set ℕ :=
  { k | ∃ S : Finset V, Maximal (fun T : Finset V => G.IsClique (T : Set V)) S ∧ S.card = k }

/-- `s` is a maximal clique of `G` with at least two vertices. -/
def IsBigMaximalClique (G : SimpleGraph V) (s : Finset V) : Prop :=
  Maximal (fun t : Finset V ↦ G.IsClique (t : Set V)) s ∧ 2 ≤ s.card

/-- `T` meets every maximal clique of `G` with at least two vertices. -/
def IsCliqueTransversal (G : SimpleGraph V) (T : Finset V) : Prop :=
  ∀ s, G.IsBigMaximalClique s → ∃ v ∈ s, v ∈ T

/-- The clique transversal number $\tau(G)$: the minimal number of vertices that meet every
maximal clique of `G` with at least two vertices, so isolated vertices are not counted. -/
noncomputable def cliqueTransversalNumber (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ T : Finset V, G.IsCliqueTransversal T ∧ T.card = k}

end SimpleGraph

namespace Erdos611

/-- `AllMaximalCliquesAtLeast G k` means that every maximal clique of `G` has at least `k`
vertices. -/
def AllMaximalCliquesAtLeast {V : Type} (G : SimpleGraph V) (k : ℝ) : Prop :=
  ∀ s ∈ G.cliqueSizes, k ≤ (s : ℝ)

/--
Bollobás and Erdős proved that if every maximal clique of a graph $G$ on $n$ vertices has at
least $n + 3 - 2\sqrt{n}$ vertices then $\tau(G) = 1$ (as reported on erdosproblems.com).
-/
theorem erdos_611.variants.bollobas_erdos :
    ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
      AllMaximalCliquesAtLeast G ((n : ℝ) + 3 - 2 * Real.sqrt (n : ℝ)) →
        G.cliqueTransversalNumber = 1 := by
  sorry

/--
The threshold $n + 3 - 2\sqrt{n}$ of Bollobás and Erdős is best possible. We formalise this as:
for every $n = m^2$ with $m \geq 2$ there is a graph on $n$ vertices whose maximal cliques all
have at least $n + 2 - 2\sqrt{n} = m^2 + 2 - 2m$ vertices and with $\tau(G) \geq 2$.
-/
theorem erdos_611.variants.bollobas_erdos_sharp :
    ∀ m : ℕ, 2 ≤ m → ∃ G : SimpleGraph (Fin (m ^ 2)),
      AllMaximalCliquesAtLeast G ((m : ℝ) ^ 2 + 2 - 2 * (m : ℝ)) ∧
        2 ≤ G.cliqueTransversalNumber := by
  sorry

end Erdos611
