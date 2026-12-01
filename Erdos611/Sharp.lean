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

public import Erdos611.Threshold
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# Sharpness of the Bollobás–Erdős threshold

For `m ≥ 2` let `H` be the *corona* of `K_m`: the vertex set is `Fin m × Fin m`, the vertices
`(i, z)` (with `z` a fixed column) form a clique of *centres*, and each centre `(i, z)` carries the
`m - 1` pendant *leaves* `(i, j)`, `j ≠ z`. Let `G` be the complement of `H`.

* A maximal clique of `G` (an inclusion-maximal independent set of `H`) contains at most one
  centre, and contains all leaves of every centre it omits. Hence it has at least
  `(m - 1)² + 1 = m² + 2 - 2m` vertices.
* `H` has no isolated vertices, so for every vertex `v` of `G` some maximal clique of `G` avoids
  `v`. Hence `τ(G) ≥ 2`.

So the bound `n + 3 - 2 √n` of the Bollobás–Erdős theorem cannot be lowered to `n + 2 - 2 √n`
when `n = m²` is a perfect square.
-/

namespace CliqueTransversal

open Finset

variable {m : ℕ}

/-- The complement of the corona of `K_m`, on `Fin m × Fin m`, with centres in column `z`.
Two distinct vertices are adjacent unless both are centres, or one is a centre and the other lies
in the same row. -/
def coronaCompl (m : ℕ) (z : Fin m) : SimpleGraph (Fin m × Fin m) where
  Adj a b := a ≠ b ∧ ¬ ((a.2 = z ∧ b.2 = z) ∨ (a.1 = b.1 ∧ (a.2 = z ∨ b.2 = z)))
  symm := ⟨fun a b h => by
    refine ⟨h.1.symm, fun h' => h.2 ?_⟩
    rcases h' with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr ⟨h1.symm, Or.inr h2⟩
    · exact Or.inr ⟨h1.symm, Or.inl h2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {z : Fin m}

/-- A leaf is adjacent to every vertex other than itself and its centre. -/
theorem coronaCompl_adj_leaf {a b : Fin m × Fin m} (ha : a.2 ≠ z) (hab : b ≠ a)
    (hb : b ≠ (a.1, z)) : (coronaCompl m z).Adj a b := by
  refine ⟨hab.symm, ?_⟩
  rintro (⟨h1, -⟩ | ⟨h1, h2 | h2⟩)
  · exact ha h1
  · exact ha h2
  · exact hb (Prod.ext h1.symm h2)

/-- Two centres are never adjacent. -/
theorem not_coronaCompl_adj_center {i i' : Fin m} : ¬ (coronaCompl m z).Adj (i, z) (i', z) :=
  fun h => h.2 (Or.inl ⟨rfl, rfl⟩)

/-- Every vertex has a non-neighbour: the corona has no isolated vertex. -/
theorem exists_not_coronaCompl_adj {o : Fin m} (hoz : o ≠ z) (a : Fin m × Fin m) :
    ∃ b, b ≠ a ∧ ¬ (coronaCompl m z).Adj a b := by
  by_cases ha : a.2 = z
  · exact ⟨(a.1, o), fun h => hoz ((congrArg Prod.snd h).trans ha),
      fun h => h.2 (Or.inr ⟨rfl, Or.inl ha⟩)⟩
  · exact ⟨(a.1, z), fun h => ha (congrArg Prod.snd h).symm,
      fun h => h.2 (Or.inr ⟨rfl, Or.inr rfl⟩)⟩

variable {W : Type*} [Fintype W] [DecidableEq W]

omit [Fintype W] in
/-- Every maximal clique of the pulled-back graph has at least `(m - 1)² + 1` vertices. -/
theorem card_ge_of_isMaxClique (e : W ≃ Fin m × Fin m) (hm : 2 ≤ m) {S : Finset W}
    (hS : IsMaxClique ((coronaCompl m z).comap e) S) : (m - 1) ^ 2 + 1 ≤ S.card := by
  classical
  set T := S.map e.toEmbedding with hT
  have hTcard : T.card = S.card := card_map _
  have hmemT : ∀ b, b ∈ T ↔ e.symm b ∈ S := fun b => mem_map_equiv
  -- `T` is a clique of the corona complement.
  have hTclique : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (coronaCompl m z).Adj a b := by
    intro a ha b hb hab
    have h := hS.isClique ((hmemT a).1 ha) ((hmemT b).1 hb)
      (fun h => hab (by simpa using congrArg e h))
    simpa using h
  -- It contains at most one centre.
  have hcent : ∀ i i', (i, z) ∈ T → (i', z) ∈ T → i = i' := by
    intro i i' hi hi'
    by_contra hne
    exact not_coronaCompl_adj_center (hTclique _ hi _ hi' fun h => hne (congrArg Prod.fst h))
  -- It contains every leaf of every centre it omits.
  have hleaf : ∀ i j, (i, z) ∉ T → j ≠ z → (i, j) ∈ T := by
    intro i j hiz hj
    rw [hmemT]
    refine hS.mem_of_forall_adj fun y hy hyne => ?_
    show (coronaCompl m z).Adj (e (e.symm (i, j))) (e y)
    rw [Equiv.apply_symm_apply]
    refine coronaCompl_adj_leaf hj (fun h => hyne ?_) (fun h => hiz ?_)
    · rw [← h, Equiv.symm_apply_apply]
    · rw [hmemT, ← h, Equiv.symm_apply_apply]
      exact hy
  -- Counting.
  set I₀ := univ.filter fun i : Fin m => (i, z) ∉ T with hI₀
  set I₁ := univ.filter fun i : Fin m => (i, z) ∈ T with hI₁
  have hI : I₁.card + I₀.card = m := by
    rw [hI₀, hI₁, card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
  have hI₁le : I₁.card ≤ 1 := by
    rw [card_le_one]
    intro i hi i' hi'
    exact hcent i i' (mem_filter.1 hi).2 (mem_filter.1 hi').2
  have hsub : I₁ ×ˢ {z} ∪ I₀ ×ˢ (univ.erase z) ⊆ T := by
    intro p hp
    rcases mem_union.1 hp with hp | hp
    · obtain ⟨hp1, hp2⟩ := mem_product.1 hp
      rw [mem_singleton] at hp2
      have hpz := (mem_filter.1 hp1).2
      rwa [← hp2] at hpz
    · obtain ⟨hp1, hp2⟩ := mem_product.1 hp
      exact hleaf p.1 p.2 (mem_filter.1 hp1).2 (ne_of_mem_erase hp2)
  have hdisj : Disjoint (I₁ ×ˢ {z}) (I₀ ×ˢ (univ.erase z)) := by
    rw [disjoint_left]
    intro p hp hp'
    exact ne_of_mem_erase (mem_product.1 hp').2 (mem_singleton.1 (mem_product.1 hp).2)
  have hcount := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_product, card_product, card_singleton,
    card_erase_of_mem (mem_univ z), card_univ, Fintype.card_fin] at hcount
  rw [← hTcard]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have e1 : k + 2 - 1 = k + 1 := by omega
  rw [e1] at hcount ⊢
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hI₁le with hc | hc
  · have h0 : I₀.card = k + 2 := by omega
    rw [hc, h0] at hcount
    nlinarith
  · have h0 : I₀.card = k + 1 := by omega
    rw [hc, h0] at hcount
    nlinarith

/-- No set of at most one vertex meets every maximal clique of the pulled-back graph, so its
clique transversal number is at least `2`. -/
theorem two_le_cliqueTransversalNumber (e : W ≃ Fin m × Fin m) (hm : 2 ≤ m) {o : Fin m}
    (hoz : o ≠ z) : 2 ≤ cliqueTransversalNumber ((coronaCompl m z).comap e) := by
  classical
  set G := (coronaCompl m z).comap e with hG
  have hbig : ∀ S, IsMaxClique G S → IsBigMaximalClique G S := by
    intro S hS
    refine ⟨hS, le_trans ?_ (card_ge_of_isMaxClique e hm hS)⟩
    have h1 : 1 ≤ m - 1 := by omega
    nlinarith
  have hW : Nonempty W := ⟨e.symm (z, z)⟩
  obtain ⟨S₀, -, hS₀⟩ := exists_isMaxClique_superset G (s := ∅) (by simp)
  have hne : (univ : Finset W).card ∈
      {k | ∃ T : Finset W, IsCliqueTransversal G T ∧ T.card = k} := by
    refine ⟨univ, fun s hs => ?_, rfl⟩
    obtain ⟨v, hv⟩ := card_pos.1 (lt_of_lt_of_le (by norm_num) hs.2)
    exact ⟨v, hv, mem_univ v⟩
  refine le_csInf ⟨_, hne⟩ ?_
  rintro k ⟨T, hT, rfl⟩
  by_contra hlt
  have hT1 : T.card ≤ 1 := by omega
  obtain ⟨v, hv⟩ := card_le_one_iff_subset_singleton.1 hT1
  obtain ⟨b, hbne, hnadj⟩ := exists_not_coronaCompl_adj hoz (e v)
  have hw : G.IsClique ((({e.symm b} : Finset W)) : Set W) := by simp
  obtain ⟨S, hwS, hS⟩ := exists_isMaxClique_superset G hw
  obtain ⟨x, hxS, hxT⟩ := hT S (hbig S hS)
  have hxv : x = v := mem_singleton.1 (hv hxT)
  rw [hxv] at hxS
  have hwS' : e.symm b ∈ S := hwS (mem_singleton_self _)
  have hvw : v ≠ e.symm b := fun h => hbne (by rw [h, Equiv.apply_symm_apply])
  have hadj : G.Adj v (e.symm b) := hS.isClique hxS hwS' hvw
  apply hnadj
  simpa [hG] using hadj

/-- **Sharpness** (Erdős Problem 611). For every `m ≥ 2` there is a graph on `m²` vertices all of
whose maximal cliques have at least `m² + 2 - 2m` vertices, but with `τ(G) ≥ 2`. -/
theorem bollobas_erdos_sharp : ∀ m : ℕ, 2 ≤ m → ∃ G : SimpleGraph (Fin (m ^ 2)),
    AllMaximalCliquesAtLeast G ((m : ℝ) ^ 2 + 2 - 2 * (m : ℝ)) ∧
      2 ≤ cliqueTransversalNumber G := by
  intro m hm
  let z : Fin m := ⟨0, by omega⟩
  let o : Fin m := ⟨1, by omega⟩
  have hoz : o ≠ z := fun h => by simp [o, z, Fin.ext_iff] at h
  let e : Fin (m ^ 2) ≃ Fin m × Fin m := (finCongr (sq m)).trans finProdFinEquiv.symm
  refine ⟨(coronaCompl m z).comap e, ?_, two_le_cliqueTransversalNumber e hm hoz⟩
  rintro s ⟨S, hS, rfl⟩
  have h := card_ge_of_isMaxClique e hm hS
  have h1 : 1 ≤ m := by omega
  have hr : (((m - 1) ^ 2 + 1 : ℕ) : ℝ) ≤ S.card := by exact_mod_cast h
  push_cast [Nat.cast_sub h1] at hr
  nlinarith

end CliqueTransversal
