module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen He, Nika Salia, Casey Tompkins, Xiutao
   Zhu, "Turán-Type Extremal Results for Distance-$k$ Graphs", arXiv:2604.28060,
   https://arxiv.org/abs/2604.28060. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.DistanceExtremal
public import PaperLib.Combinatorics.SimpleGraph.DistanceRegular
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2604_28060.DistanceThree.LowerBound
public import Papers.arxiv_2604_28060.DistanceThree.OddBasic

import Papers.arxiv_2604_28060.DistanceThree.OddCase3
import Papers.arxiv_2604_28060.DistanceThree.OddCase4

/-!
# Theorem G3: Exact Extremal Number for Triangle-Free Distance-Three Graphs

This module completes the proof of Theorem `\label{G3}` from
`Main.tex` (`arXiv:2604.28060`): for every `n ≥ 18`, the maximum
number of edges in a triangle-free distance-$3$ graph on `n` vertices is
$$\mathrm{ex}_3(n, K_3) = \left\lfloor \frac{(n - 2)^2}{4} \right\rfloor.$$

## Main declarations

- `Papers.arxiv_2604_28060.card_edgeFinset_distGraph_three_le_of_odd`: upper bound for all odd
  orders `n ≥ 19`, combining Case 3 (`odd_case3_contradiction`, directly and by `X ↔ Y` symmetry)
  with Case 4 (`odd_case4_contradiction`).
- `Papers.arxiv_2604_28060.card_edgeFinset_distGraph_three_le`: unified upper bound for all
  finite simple graphs on `n ≥ 18` vertices with triangle-free distance-$3$ graph.
- `Papers.arxiv_2604_28060.distExtremalNumber_three_top_fin_three`: exact formula
  `SimpleGraph.distExtremalNumber 3 n (⊤ : SimpleGraph (Fin 3)) = (n - 2) ^ 2 / 4` for `18 ≤ n`.
- `Papers.arxiv_2604_28060.isDistExtremal_three_balancedDoubleBroom`: intended-domain witness
  confirming `balancedDoubleBroom 3 n` is distance-$3$ `K₃`-extremal for `18 ≤ n`.
- `Papers.arxiv_2604_28060.isDistExtremal_three_nonDoubleBroomExtremal`: intended-domain witness
  confirming `nonDoubleBroomExtremal n` is also distance-$3$ `K₃`-extremal for `18 ≤ n` with a
  non-isomorphic distance-$3$ graph.

## Source correspondence

Corresponds to `Main.tex` (`arXiv:2604.28060`):
- Theorem `\label{G3}` (lines 146–151, proof assembled at lines 254–1037):
  `card_edgeFinset_distGraph_three_le`, `distExtremalNumber_three_top_fin_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_28060

open Finset

private lemma sort_three_pos {V : Type*} [DecidableEq V] (f : V → ℕ) {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : 1 ≤ f a) (hb : 1 ≤ f b) (hc : 1 ≤ f c) :
    ∃ p q r : V,
      p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
      ({p, q, r} : Finset V) = {a, b, c} ∧
      f q ≤ f p ∧ f r ≤ f q ∧ 1 ≤ f r := by
  by_cases h1 : f b ≤ f a
  · by_cases h2 : f c ≤ f b
    · exact ⟨a, b, c, hab, hac, hbc, rfl, h1, h2, hc⟩
    · by_cases h3 : f c ≤ f a
      · refine ⟨a, c, b, hac, hab, hbc.symm, ?_, h3, by omega, hb⟩
        ext x; simp only [mem_insert, mem_singleton]; tauto
      · refine ⟨c, a, b, hac.symm, hbc.symm, hab, ?_, by omega, h1, hb⟩
        ext x; simp only [mem_insert, mem_singleton]; tauto
  · by_cases h2 : f c ≤ f a
    · refine ⟨b, a, c, hab.symm, hbc, hac, ?_, by omega, h2, hc⟩
      ext x; simp only [mem_insert, mem_singleton]; tauto
    · by_cases h3 : f c ≤ f b
      · refine ⟨b, c, a, hbc, hab.symm, hac.symm, ?_, h3, by omega, ha⟩
        ext x; simp only [mem_insert, mem_singleton]; tauto
      · refine ⟨c, b, a, hbc.symm, hac.symm, hab.symm, ?_, by omega, by omega, ha⟩
        ext x; simp only [mem_insert, mem_singleton]; tauto

/-- Upper bound for triangle-free distance-$3$ graphs of odd order `n ≥ 19`. -/
theorem card_edgeFinset_distGraph_three_le_of_odd {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel (G.distGraph 3).Adj] (hn : 19 ≤ Fintype.card V) (hodd : Odd (Fintype.card V))
    (hcf : (G.distGraph 3).CliqueFree 3) :
    #(G.distGraph 3).edgeFinset ≤ (Fintype.card V - 2) ^ 2 / 4 := by
  classical
  by_contra hlt
  have he : (Fintype.card V - 2) ^ 2 / 4 + 1 ≤ #(G.distGraph 3).edgeFinset := by omega
  obtain ⟨v, u, v₁, v₂, v₃, hmax, hΔ, huY, hXcard, hYcard, _, _, h12, h13, h23, _, hXV, hYV,
    hcov, hord12, hord23, _⟩ := odd_partition_params G hcf hn hodd he
  by_cases hX3 : 1 ≤ #((G.distGraph 3).neighborFinset v₃ ∩ (G.distGraph 3).neighborFinset u)
  · exact odd_case3_contradiction G hcf hn hodd he hmax huY h12 h13 h23 hXV hYV hcov
      hord12 hord23 hX3
  · have hX3z : #((G.distGraph 3).neighborFinset v₃ ∩ (G.distGraph 3).neighborFinset u) = 0 := by
      omega
    by_cases hYz :
        #((G.distGraph 3).neighborFinset v₁ ∩ (G.distGraph 3).neighborFinset v) = 0 ∨
        #((G.distGraph 3).neighborFinset v₂ ∩ (G.distGraph 3).neighborFinset v) = 0 ∨
        #((G.distGraph 3).neighborFinset v₃ ∩ (G.distGraph 3).neighborFinset v) = 0
    · exact odd_case4_contradiction G hcf hn hodd he hmax huY h12 h13 h23 hXV hYV hcov
        hord12 hX3z hYz
    · push Not at hYz
      obtain ⟨hY1, hY2, hY3⟩ := hYz
      obtain ⟨p, q, r, hpq, hpr, hqr, hset, hordpq, hordqr, hrpos⟩ :=
        sort_three_pos (fun z ↦ #((G.distGraph 3).neighborFinset z ∩
          (G.distGraph 3).neighborFinset v)) h12 h13 h23 (by omega) (by omega) (by omega)
      have hmax_u : ∀ w, (G.distGraph 3).degree w ≤ (G.distGraph 3).degree u := fun w ↦ by
        have hdu : (G.distGraph 3).degree u = (G.distGraph 3).degree v := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree,
            ← SimpleGraph.card_neighborFinset_eq_degree, hXcard, hYcard]
        rw [hdu]
        exact hmax w
      have hvX : v ∈ (G.distGraph 3).neighborFinset u :=
        ((G.distGraph 3).mem_neighborFinset u v).mpr
          (((G.distGraph 3).mem_neighborFinset v u).mp huY).symm
      have hcov' : (G.distGraph 3).neighborFinset v ∪ (G.distGraph 3).neighborFinset u ∪
          {p, q, r} = Finset.univ := by
        rw [Finset.union_comm ((G.distGraph 3).neighborFinset v), hset]
        exact hcov
      exact odd_case3_contradiction G hcf hn hodd he hmax_u hvX hpq hpr hqr
        (hset ▸ hYV) (hset ▸ hXV) hcov' hordpq hordqr hrpos

/-- **Upper bound of Theorem `\label{G3}`**: every finite simple graph `G` on `n ≥ 18` vertices
whose distance-$3$ graph `G.distGraph 3` is triangle-free satisfies
`#(G.distGraph 3).edgeFinset ≤ (n - 2) ^ 2 / 4`. -/
theorem card_edgeFinset_distGraph_three_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel (G.distGraph 3).Adj] (hn : 18 ≤ Fintype.card V)
    (hcf : (G.distGraph 3).CliqueFree 3) :
    #(G.distGraph 3).edgeFinset ≤ (Fintype.card V - 2) ^ 2 / 4 := by
  rcases Nat.even_or_odd (Fintype.card V) with heven | hodd
  · exact card_edgeFinset_distGraph_three_le_of_even G hn heven hcf
  · have hn19 : 19 ≤ Fintype.card V := by
      obtain ⟨k, hk⟩ := hodd
      omega
    exact card_edgeFinset_distGraph_three_le_of_odd G hn19 hodd hcf

/-- **Theorem `\label{G3}`**: for all `n ≥ 18`, the distance-$3$ triangle-free extremal number is
`SimpleGraph.distExtremalNumber 3 n (⊤ : SimpleGraph (Fin 3)) = (n - 2) ^ 2 / 4`. -/
theorem distExtremalNumber_three_top_fin_three {n : ℕ} (hn : 18 ≤ n) :
    SimpleGraph.distExtremalNumber 3 n (⊤ : SimpleGraph (Fin 3)) = (n - 2) ^ 2 / 4 := by
  refine le_antisymm ?_ (lower_bound_distExtremalNumber_three (by omega))
  rw [← Fintype.card_fin n, SimpleGraph.distExtremalNumber_top_fin_le_iff]
  intro G _ hcf
  simpa [Fintype.card_fin] using card_edgeFinset_distGraph_three_le G (by simpa using hn) hcf

/-- Intended-domain witness: for every `n ≥ 18`, the balanced double broom `balancedDoubleBroom 3 n`
is distance-$3$ `K₃`-extremal. -/
theorem isDistExtremal_three_balancedDoubleBroom {n : ℕ} (hn : 18 ≤ n) :
    (SimpleGraph.balancedDoubleBroom 3 n).IsDistExtremal 3 (⊤ : SimpleGraph (Fin 3)) := by
  classical
  rw [SimpleGraph.isDistExtremal_iff, SimpleGraph.card_balancedDoubleBroom (by omega),
    distExtremalNumber_three_top_fin_three hn]
  refine ⟨SimpleGraph.cliqueFree_iff_free_top_fin.mp
      (SimpleGraph.distGraph_balancedDoubleBroom_cliqueFree (by omega)), ?_⟩
  exact SimpleGraph.card_edgeFinset_distGraph_three_balancedDoubleBroom n

/-- Intended-domain witness: for every `n ≥ 18`, `nonDoubleBroomExtremal n` is also distance-$3$
`K₃`-extremal (with a distance-$3$ graph non-isomorphic to that of the balanced double broom). -/
theorem isDistExtremal_three_nonDoubleBroomExtremal {n : ℕ} (hn : 18 ≤ n) :
    (nonDoubleBroomExtremal n).IsDistExtremal 3 (⊤ : SimpleGraph (Fin 3)) := by
  classical
  have hcard : Fintype.card (Unit ⊕ Fin (n / 2) ⊕ Fin (n - 1 - n / 2)) = n := by
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
    omega
  rw [SimpleGraph.isDistExtremal_iff, hcard, distExtremalNumber_three_top_fin_three hn]
  refine ⟨SimpleGraph.cliqueFree_iff_free_top_fin.mp
      (distGraph_three_nonDoubleBroomExtremal_cliqueFree n), ?_⟩
  exact card_edgeFinset_distGraph_three_nonDoubleBroomExtremal (by omega)

end Papers.arxiv_2604_28060
