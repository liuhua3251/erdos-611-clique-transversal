/-
Copyright 2026 liuhua.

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

@[expose] public section

/-!
# Maximal cliques and clique transversals

These are the notions used in [Erdős Problem 611](https://www.erdosproblems.com/611). They have
the same bodies as the corresponding declarations of `google-deepmind/formal-conjectures`
(`SimpleGraph.cliqueSizes`, `SimpleGraph.IsBigMaximalClique`, `SimpleGraph.IsCliqueTransversal`,
`SimpleGraph.cliqueTransversalNumber` and `Erdos611.AllMaximalCliquesAtLeast`), so that the
theorems of this library transfer to that repository by unfolding definitions.

As in formal-conjectures, a *clique* in the sense of Erdős is an inclusion-maximal complete
subgraph, and the clique transversal number `τ(G)` ignores maximal cliques with fewer than two
vertices (that is, isolated vertices).
-/

namespace CliqueTransversal

/-- The set of sizes of the maximal cliques of `G`. -/
def cliqueSizes {V : Type} (G : SimpleGraph V) : Set ℕ :=
  { k | ∃ S : Finset V, Maximal (fun T : Finset V => G.IsClique (T : Set V)) S ∧ S.card = k }

/-- Every maximal clique of `G` has at least `k` vertices. -/
def AllMaximalCliquesAtLeast {V : Type} (G : SimpleGraph V) (k : ℝ) : Prop :=
  ∀ s ∈ cliqueSizes G, k ≤ (s : ℝ)

/-- `s` is a maximal clique of `G` with at least two vertices. -/
def IsBigMaximalClique {V : Type*} (G : SimpleGraph V) (s : Finset V) : Prop :=
  Maximal (fun t : Finset V ↦ G.IsClique (t : Set V)) s ∧ 2 ≤ s.card

/-- `T` meets every maximal clique of `G` with at least two vertices. -/
def IsCliqueTransversal {V : Type*} (G : SimpleGraph V) (T : Finset V) : Prop :=
  ∀ s, IsBigMaximalClique G s → ∃ v ∈ s, v ∈ T

/-- The clique transversal number `τ(G)`: the minimum number of vertices meeting every maximal
clique of `G` with at least two vertices. -/
noncomputable def cliqueTransversalNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ T : Finset V, IsCliqueTransversal G T ∧ T.card = k}

end CliqueTransversal
