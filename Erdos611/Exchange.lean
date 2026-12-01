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
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A small maximal clique in every graph without a universal vertex

Let `G` be a finite simple graph on `n` vertices in which every vertex has a non-neighbour.
We show that some maximal clique `C` of `G` satisfies `4 n ≤ (n - |C| + 2)²`, that is,
`|C| ≤ n + 2 - 2 √n`. In the complement graph this is the Bollobás–Cockayne bound
`i(H) ≤ n + 2 - 2 √n` on the independent domination number of a graph `H` without isolated
vertices.

## Proof

Let `C` be a maximal clique of minimum size `k`, and put `T = V \ C`, `t = |T| = n - k`.
For `y ∈ T` let `A y ⊆ C` be the set of non-neighbours of `y` in `C`.

* **Exchange.** Removing `A y` from `C` and adding `y` gives a clique, which extends to a
  maximal clique `J`. Every vertex `w` added in the extension lies in
  `B y = {z ∈ T \ {y} | z ~ y, A z ⊆ A y}`. Since `|J| ≥ k` we get `|A y| ≤ 1 + |B y|`
  (`card_nonNbrs_le`).
* **Cover.** Every `x ∈ C` has a non-neighbour, necessarily in `T`. Fix a cover `T₀ ⊆ T`
  of `C` by the sets `A y` of minimum size `r`. Minimality forces `B y ∩ T₀ = ∅` for
  `y ∈ T₀`.
* **Double counting.** Let `d x = #{y ∈ T₀ | x ∈ A y}` and `D = max d`. Counting the pairs
  `x ∈ A y` in two ways and using `|A y| ≤ 1 + |B y|` gives
  `(k - 1) + D ≤ ∑ d = ∑ |A y| ≤ r + (t - r) D`, whence `4 k ≤ t² + 4` (`arith_key`).

Then `4 n = 4 k + 4 t ≤ (t + 2)²`.
-/

namespace CliqueTransversal

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `IsMaxClique G s` says that the finite set `s` is an inclusion-maximal clique of `G`. This is
the notion of "clique" used in [Erdős Problem 611](https://www.erdosproblems.com/611). -/
abbrev IsMaxClique (G : SimpleGraph V) (s : Finset V) : Prop :=
  Maximal (fun t : Finset V => G.IsClique (t : Set V)) s

variable {G : SimpleGraph V}

omit [Fintype V] [DecidableEq V] in
theorem IsMaxClique.isClique {s : Finset V} (h : IsMaxClique G s) : G.IsClique (s : Set V) :=
  h.1

omit [Fintype V] in
/-- A vertex adjacent to every other vertex of a maximal clique belongs to it. -/
theorem IsMaxClique.mem_of_forall_adj {s : Finset V} {x : V} (h : IsMaxClique G s)
    (hx : ∀ y ∈ s, y ≠ x → G.Adj x y) : x ∈ s := by
  have hins : G.IsClique ((insert x s : Finset V) : Set V) := by
    rw [coe_insert, SimpleGraph.isClique_insert]
    exact ⟨h.isClique, fun b hb hxb => hx b hb (Ne.symm hxb)⟩
  exact h.2 hins (subset_insert x s) (mem_insert_self x s)

/-- Every clique extends to a maximal clique. -/
theorem exists_isMaxClique_superset (G : SimpleGraph V) {s : Finset V}
    (hs : G.IsClique (s : Set V)) : ∃ t, s ⊆ t ∧ IsMaxClique G t := by
  classical
  obtain ⟨t, ht, hmax⟩ :=
    (univ.filter fun t : Finset V => G.IsClique (t : Set V) ∧ s ⊆ t).exists_max_image card
      ⟨s, by simp [hs]⟩
  simp only [mem_filter, mem_univ, true_and] at ht
  refine ⟨t, ht.2, ht.1, fun u hu htu => ?_⟩
  have hcard := hmax u (by simp only [mem_filter, mem_univ, true_and]; exact ⟨hu, ht.2.trans htu⟩)
  exact (eq_of_subset_of_card_le htu hcard).ge

/-- There is a maximal clique of minimum size among all maximal cliques. -/
theorem exists_isMaxClique_min_card (G : SimpleGraph V) :
    ∃ C, IsMaxClique G C ∧ ∀ D, IsMaxClique G D → C.card ≤ D.card := by
  classical
  obtain ⟨C₀, -, hC₀⟩ := exists_isMaxClique_superset G (s := ∅) (by simp)
  obtain ⟨C, hC, hmin⟩ :=
    (univ.filter fun t : Finset V => IsMaxClique G t).exists_min_image card
      ⟨C₀, by simpa using hC₀⟩
  simp only [mem_filter, mem_univ, true_and] at hC
  exact ⟨C, hC, fun D hD => hmin D (by simpa using hD)⟩

variable [DecidableRel G.Adj]

/-- `nonNbrs G C y` is the set `A y` of vertices of `C` that are not adjacent to `y`. -/
def nonNbrs (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (y : V) : Finset V :=
  C.filter fun x => ¬ G.Adj x y

omit [Fintype V] [DecidableEq V] in
theorem nonNbrs_subset (C : Finset V) (y : V) : nonNbrs G C y ⊆ C := filter_subset _ _

/-- `exch G C y` is the set `B y` of vertices `z ∉ C`, `z ≠ y`, adjacent to `y`, whose
non-neighbours in `C` are among those of `y`. These are the only vertices that can be added
when the clique `(C \ A y) ∪ {y}` is extended to a maximal clique. -/
def exch (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (y : V) : Finset V :=
  (univ \ C).filter fun z => z ≠ y ∧ G.Adj z y ∧ nonNbrs G C z ⊆ nonNbrs G C y

/-- **The exchange inequality.** If `C` is a maximal clique of minimum size and `y ∉ C`, then
`|A y| ≤ 1 + |B y|`. -/
theorem card_nonNbrs_le {C : Finset V}
    (hmin : ∀ D, IsMaxClique G D → C.card ≤ D.card) (hC : IsMaxClique G C) {y : V}
    (hy : y ∉ C) : (nonNbrs G C y).card ≤ 1 + (exch G C y).card := by
  set N := C.filter fun x => G.Adj x y with hN
  have hyN : y ∉ N := fun h => hy (mem_filter.1 h).1
  have hJ₀ : G.IsClique ((insert y N : Finset V) : Set V) := by
    rw [coe_insert, SimpleGraph.isClique_insert]
    refine ⟨hC.isClique.subset (coe_subset.2 (filter_subset _ _)), fun b hb _ => ?_⟩
    exact (mem_filter.1 hb).2.symm
  obtain ⟨J, hJ₀J, hJ⟩ := exists_isMaxClique_superset G hJ₀
  have hyJ : y ∈ J := hJ₀J (mem_insert_self y N)
  have hsub : J ⊆ insert y N ∪ exch G C y := by
    intro w hw
    by_cases hwJ₀ : w ∈ insert y N
    · exact mem_union_left _ hwJ₀
    · refine mem_union_right _ ?_
      have hwy : w ≠ y := fun h => hwJ₀ (h ▸ mem_insert_self y N)
      have hadj : G.Adj w y := hJ.isClique hw hyJ hwy
      have hwC : w ∉ C := fun hwC => hwJ₀ (mem_insert_of_mem (mem_filter.2 ⟨hwC, hadj⟩))
      refine mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ w, hwC⟩, hwy, hadj, fun x hx => ?_⟩
      obtain ⟨hxC, hxw⟩ := mem_filter.1 hx
      refine mem_filter.2 ⟨hxC, fun hxy => hxw ?_⟩
      have hxJ : x ∈ J := hJ₀J (mem_insert_of_mem (mem_filter.2 ⟨hxC, hxy⟩))
      exact hJ.isClique hxJ hw fun h => hwC (h ▸ hxC)
  have h1 : C.card ≤ J.card := hmin J hJ
  have h2 : J.card ≤ (insert y N).card + (exch G C y).card :=
    (card_le_card hsub).trans (card_union_le _ _)
  have h3 : (insert y N).card = N.card + 1 := card_insert_of_notMem hyN
  have h4 : N.card + (nonNbrs G C y).card = C.card :=
    card_filter_add_card_filter_not (fun x => G.Adj x y)
  omega

/-- The arithmetic at the end of the double counting. -/
theorem arith_key {k t r D : ℕ} (hk : 1 ≤ k) (hD : 1 ≤ D) (hDr : D ≤ r) (hrt : r ≤ t)
    (h : (k - 1) + D ≤ r + (t - r) * D) : 4 * k ≤ t ^ 2 + 4 := by
  obtain ⟨a, rfl⟩ : ∃ a, t = r + a := ⟨t - r, by omega⟩
  rw [Nat.add_sub_cancel_left] at h
  have h' : ((k - 1 : ℕ) : ℤ) + D ≤ r + a * D := by exact_mod_cast h
  rw [Nat.cast_sub hk, Nat.cast_one] at h'
  have hD' : (1 : ℤ) ≤ D := by exact_mod_cast hD
  have hDr' : (D : ℤ) ≤ r := by exact_mod_cast hDr
  suffices hz : (4 * k : ℤ) ≤ ((r : ℤ) + a) ^ 2 + 4 by exact_mod_cast hz
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha
    push_cast at h' ⊢
    nlinarith [sq_nonneg ((r : ℤ) - 2)]
  · have ha' : (1 : ℤ) ≤ a := by exact_mod_cast ha
    have hmul : ((a : ℤ) - 1) * D ≤ ((a : ℤ) - 1) * r :=
      mul_le_mul_of_nonneg_left hDr' (by linarith)
    nlinarith [sq_nonneg ((a : ℤ) - r)]

/-- **Main lemma.** If no vertex of `G` is adjacent to all other vertices, then some maximal
clique `C` of `G` satisfies `4 n ≤ (n - |C| + 2)²`, where `n = |V|`. -/
theorem exists_isMaxClique_four_mul_card_le (hU : ∀ x : V, ∃ y, y ≠ x ∧ ¬ G.Adj x y) :
    ∃ C, IsMaxClique G C ∧ 4 * Fintype.card V ≤ (Fintype.card V - C.card + 2) ^ 2 := by
  classical
  obtain ⟨C, hC, hmin⟩ := exists_isMaxClique_min_card G
  refine ⟨C, hC, ?_⟩
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v⟩⟩
  · simp [Fintype.card_eq_zero]
  -- `C` is nonempty.
  have hCne : C.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have hv : v ∈ C := hC.mem_of_forall_adj (by simp [h])
    simp [h] at hv
  set T := univ \ C with hT
  -- Every vertex of `C` has a non-neighbour, and it lies outside `C`.
  have hcov : ∀ x ∈ C, ∃ y ∈ T, x ∈ nonNbrs G C y := by
    intro x hx
    obtain ⟨y, hyx, hxy⟩ := hU x
    have hyC : y ∉ C := fun hyC => hxy (hC.isClique hx hyC (Ne.symm hyx))
    exact ⟨y, mem_sdiff.2 ⟨mem_univ y, hyC⟩, mem_filter.2 ⟨hx, hxy⟩⟩
  -- Every vertex outside `C` has a non-neighbour in `C`.
  have hne : ∀ z ∈ T, (nonNbrs G C z).Nonempty := by
    intro z hz
    have hzC : z ∉ C := (mem_sdiff.1 hz).2
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    refine hzC (hC.mem_of_forall_adj fun y hy _ => ?_)
    by_contra hzy
    have hy' : y ∈ nonNbrs G C z := mem_filter.2 ⟨hy, fun hyz => hzy hyz.symm⟩
    simp [h] at hy'
  -- A cover `T₀ ⊆ T` of `C` by the sets `A y`, of minimum size.
  obtain ⟨T₀, hT₀mem, hT₀min⟩ :=
    (T.powerset.filter fun S => ∀ x ∈ C, ∃ y ∈ S, x ∈ nonNbrs G C y).exists_min_image card
      ⟨T, mem_filter.2 ⟨mem_powerset_self T, hcov⟩⟩
  obtain ⟨hT₀T, hT₀cov⟩ := mem_filter.1 hT₀mem
  rw [mem_powerset] at hT₀T
  -- Minimality of the cover: `B y` avoids `T₀` for `y ∈ T₀`.
  have hdisj : ∀ y ∈ T₀, ∀ z ∈ exch G C y, z ∉ T₀ := by
    intro y hy z hz hzT₀
    obtain ⟨-, hzy, -, hAzy⟩ := mem_filter.1 hz
    have hcov' : ∀ x ∈ C, ∃ w ∈ T₀.erase z, x ∈ nonNbrs G C w := by
      intro x hx
      obtain ⟨w, hw, hxw⟩ := hT₀cov x hx
      by_cases hwz : w = z
      · exact ⟨y, mem_erase.2 ⟨Ne.symm hzy, hy⟩, hAzy (hwz ▸ hxw)⟩
      · exact ⟨w, mem_erase.2 ⟨hwz, hw⟩, hxw⟩
    have hle := hT₀min (T₀.erase z)
      (mem_filter.2 ⟨mem_powerset.2 ((erase_subset z T₀).trans hT₀T), hcov'⟩)
    rw [card_erase_of_mem hzT₀] at hle
    have hpos : 0 < T₀.card := card_pos.2 ⟨z, hzT₀⟩
    omega
  -- The "degree" of `x ∈ C` in the cover.
  set d : V → ℕ := fun x => (T₀.filter fun y => x ∈ nonNbrs G C y).card with hd
  have hdouble : ∑ y ∈ T₀, (nonNbrs G C y).card = ∑ x ∈ C, d x := by
    have hterm : ∀ y ∈ T₀, (nonNbrs G C y).card =
        ∑ x ∈ C, if x ∈ nonNbrs G C y then 1 else 0 := by
      intro y _
      rw [← card_filter, filter_mem_eq_inter, inter_eq_right.2 (nonNbrs_subset C y)]
    rw [sum_congr rfl hterm, sum_comm]
    refine sum_congr rfl fun x _ => ?_
    simp only [hd]
    rw [card_filter]
  obtain ⟨xs, hxsC, hxsmax⟩ := C.exists_max_image d hCne
  have hdpos : ∀ x ∈ C, 1 ≤ d x := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hT₀cov x hx
    exact card_pos.2 ⟨y, mem_filter.2 ⟨hy, hxy⟩⟩
  have hdle : ∀ x, d x ≤ T₀.card := fun x => card_le_card (filter_subset _ _)
  -- Lower bound for `∑ d`.
  have hlower : (C.card - 1) + d xs ≤ ∑ x ∈ C, d x := by
    rw [← add_sum_erase C d hxsC]
    have hs : ∑ _x ∈ C.erase xs, 1 ≤ ∑ x ∈ C.erase xs, d x :=
      sum_le_sum fun x hx => hdpos x (mem_of_mem_erase hx)
    rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hxsC] at hs
    omega
  -- Upper bound for `∑ |A y|` via the exchange inequality.
  have hupper : ∑ y ∈ T₀, (nonNbrs G C y).card ≤ T₀.card + ∑ y ∈ T₀, (exch G C y).card := by
    calc ∑ y ∈ T₀, (nonNbrs G C y).card ≤ ∑ y ∈ T₀, (1 + (exch G C y).card) :=
          sum_le_sum fun y hy => card_nonNbrs_le hmin hC (mem_sdiff.1 (hT₀T hy)).2
      _ = T₀.card + ∑ y ∈ T₀, (exch G C y).card := by
          rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
  -- Double counting the sets `B y`, which lie in `T \ T₀`.
  have hsubset : ∀ y ∈ T₀, exch G C y ⊆ T \ T₀ := fun y hy z hz =>
    mem_sdiff.2 ⟨(mem_filter.1 hz).1, hdisj y hy z hz⟩
  have hexch : ∑ y ∈ T₀, (exch G C y).card ≤ (T.card - T₀.card) * d xs := by
    have h1 : ∑ y ∈ T₀, (exch G C y).card =
        ∑ z ∈ T \ T₀, (T₀.filter fun y => z ∈ exch G C y).card := by
      have hterm : ∀ y ∈ T₀, (exch G C y).card =
          ∑ z ∈ T \ T₀, if z ∈ exch G C y then 1 else 0 := by
        intro y hy
        rw [← card_filter, filter_mem_eq_inter, inter_eq_right.2 (hsubset y hy)]
      rw [sum_congr rfl hterm, sum_comm]
      simp only [card_filter]
    have h2 : ∀ z ∈ T \ T₀, (T₀.filter fun y => z ∈ exch G C y).card ≤ d xs := by
      intro z hz
      obtain ⟨xz, hxz⟩ := hne z (mem_sdiff.1 hz).1
      calc (T₀.filter fun y => z ∈ exch G C y).card ≤ d xz := by
            refine card_le_card fun y hy => ?_
            obtain ⟨hyT₀, hzy⟩ := mem_filter.1 hy
            exact mem_filter.2 ⟨hyT₀, (mem_filter.1 hzy).2.2.2 hxz⟩
        _ ≤ d xs := hxsmax xz (mem_filter.1 hxz).1
    calc ∑ y ∈ T₀, (exch G C y).card
        = ∑ z ∈ T \ T₀, (T₀.filter fun y => z ∈ exch G C y).card := h1
      _ ≤ ∑ _z ∈ T \ T₀, d xs := sum_le_sum h2
      _ = (T.card - T₀.card) * d xs := by
          rw [sum_const, card_sdiff_of_subset hT₀T, smul_eq_mul]
  have hk : 1 ≤ C.card := card_pos.2 hCne
  have hkey : (C.card - 1) + d xs ≤ T₀.card + (T.card - T₀.card) * d xs := by
    generalize (T.card - T₀.card) * d xs = E at hexch ⊢
    omega
  have h4k : 4 * C.card ≤ T.card ^ 2 + 4 :=
    arith_key hk (hdpos xs hxsC) (hdle xs) (card_le_card hT₀T) hkey
  have hTcard : T.card = Fintype.card V - C.card := by
    rw [hT, card_sdiff_of_subset (subset_univ C), card_univ]
  have hCV : C.card ≤ Fintype.card V := card_le_univ C
  rw [← hTcard]
  have hn : Fintype.card V = C.card + T.card := by omega
  rw [hn]
  nlinarith

end CliqueTransversal
