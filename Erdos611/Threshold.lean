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

public import Erdos611.Defs
public import Erdos611.Exchange
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Lattice.Nat

@[expose] public section

/-!
# The Bollobás–Erdős threshold

If every maximal clique of a graph `G` on `n` vertices has at least `n + 3 - 2 √n` vertices,
then some vertex lies in every maximal clique, so `τ(G) = 1`.

By `exists_isMaxClique_four_mul_card_le`, a graph without a universal vertex has a maximal clique
of size at most `n + 2 - 2 √n`; hence the hypothesis forces a universal vertex `u`, and `{u}` is a
clique transversal. It is a minimum one because every maximal clique is big:
`n + 3 - 2 √n = (√n - 1)² + 2 ≥ 2`.
-/

namespace CliqueTransversal

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

omit [Fintype V] in
/-- A universal vertex lies in every maximal clique. -/
theorem IsMaxClique.mem_of_universal {u : V} (hu : ∀ w, w ≠ u → G.Adj u w) {s : Finset V}
    (hs : IsMaxClique G s) : u ∈ s :=
  hs.mem_of_forall_adj fun y _ hyu => hu y hyu

omit [Fintype V] in
/-- If `G` has a universal vertex and a maximal clique with at least two vertices, then
`τ(G) = 1`. -/
theorem cliqueTransversalNumber_eq_one {u : V} (hu : ∀ w, w ≠ u → G.Adj u w)
    (hbig : ∃ s, IsBigMaximalClique G s) : cliqueTransversalNumber G = 1 := by
  have h1 : 1 ∈ {k | ∃ T : Finset V, IsCliqueTransversal G T ∧ T.card = k} :=
    ⟨{u}, fun s hs => ⟨u, IsMaxClique.mem_of_universal hu hs.1, mem_singleton_self u⟩,
      card_singleton u⟩
  have h0 : 0 ∉ {k | ∃ T : Finset V, IsCliqueTransversal G T ∧ T.card = k} := by
    rintro ⟨T, hT, hT0⟩
    obtain ⟨s, hs⟩ := hbig
    obtain ⟨v, -, hvT⟩ := hT s hs
    rw [card_eq_zero] at hT0
    simp [hT0] at hvT
  refine le_antisymm (Nat.sInf_le h1) ?_
  have hmem := Nat.sInf_mem ⟨1, h1⟩
  rcases Nat.eq_zero_or_pos (sInf {k | ∃ T : Finset V, IsCliqueTransversal G T ∧ T.card = k})
    with h | h
  · rw [h] at hmem
    exact absurd hmem h0
  · exact h

/-- If every maximal clique of `G` has at least `n + 3 - 2 √n` vertices, where `n = |V|`, then
`G` has a universal vertex. -/
theorem exists_universal {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (h : AllMaximalCliquesAtLeast G
      ((Fintype.card V : ℝ) + 3 - 2 * Real.sqrt (Fintype.card V : ℝ))) :
    ∃ u : V, ∀ w, w ≠ u → G.Adj u w := by
  classical
  by_contra hno
  have hU : ∀ x : V, ∃ y, y ≠ x ∧ ¬ G.Adj x y := by
    intro x
    by_contra hx
    exact hno ⟨x, fun w hw => by_contra fun hn => hx ⟨w, hw, hn⟩⟩
  obtain ⟨C, hC, h4⟩ := exists_isMaxClique_four_mul_card_le hU
  have hle := h _ ⟨C, hC, rfl⟩
  have hCn : C.card ≤ Fintype.card V := card_le_univ C
  have hCn' : (C.card : ℝ) ≤ Fintype.card V := by exact_mod_cast hCn
  have h4' : (4 : ℝ) * Fintype.card V ≤ ((Fintype.card V : ℝ) - C.card + 2) ^ 2 := by
    have h4r := (Nat.cast_le (α := ℝ)).2 h4
    push_cast [Nat.cast_sub hCn] at h4r
    exact h4r
  have hsq := Real.sq_sqrt (Nat.cast_nonneg (Fintype.card V) : (0 : ℝ) ≤ Fintype.card V)
  have hnn := Real.sqrt_nonneg (Fintype.card V : ℝ)
  have hs : 2 * Real.sqrt (Fintype.card V) ≤ (Fintype.card V : ℝ) - C.card + 2 := by
    nlinarith
  linarith

/-- **The Bollobás–Erdős theorem** (Erdős Problem 611). If every maximal clique of a graph `G` on
`n` vertices has at least `n + 3 - 2 √n` vertices, then `τ(G) = 1`. -/
theorem bollobas_erdos : ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
    AllMaximalCliquesAtLeast G ((n : ℝ) + 3 - 2 * Real.sqrt (n : ℝ)) →
      cliqueTransversalNumber G = 1 := by
  classical
  intro n G h
  have h' : AllMaximalCliquesAtLeast G
      ((Fintype.card (Fin n) : ℝ) + 3 - 2 * Real.sqrt (Fintype.card (Fin n) : ℝ)) := by
    simpa only [Fintype.card_fin] using h
  obtain ⟨u, hu⟩ := exists_universal G h'
  refine cliqueTransversalNumber_eq_one hu ?_
  obtain ⟨s, -, hs⟩ := exists_isMaxClique_superset G (s := ∅) (by simp)
  refine ⟨s, hs, ?_⟩
  have hle := h _ ⟨s, hs, rfl⟩
  have hsq := Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have h2 : (2 : ℝ) ≤ n + 3 - 2 * Real.sqrt n := by
    nlinarith [sq_nonneg (Real.sqrt n - 1)]
  exact_mod_cast h2.trans hle

end CliqueTransversal
