module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aryan Sanghi, Anubhav Dhar, Sudeshna Kolay,
   "On Euler Paths and the Maximum Degree Growth of Iterated Higher Order Line Graphs",
   arXiv:2602.09585 (v1), https://arxiv.org/abs/2602.09585v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09585.Defs

import PaperLib.Combinatorics.SimpleGraph.Chordal.LineGraphTree
import PaperLib.Combinatorics.SimpleGraph.Eulerian
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Preliminaries: Line-Graph Degree Formula, Prisner's Theorem, and Whitney's Theorem

This module formalizes the preliminary structural results on line graphs and iterated line graphs
from Section 1 and Section 2 of Aryan Sanghi, Anubhav Dhar, and Sudeshna Kolay,
*"On Euler Paths and the Maximum Degree Growth of Iterated Higher Order Line Graphs"*
(`arXiv:2602.09585v1`), under standard Lean axioms.

## Main declarations

- **Line-graph degree & subgraph containment**: `degree_lineGraph_edge_add_two`,
  `proposition_degree_lineGraph_edge`, `proposition_subgraph_lineGraph_indContained`.
- **Prisner's Eulerian characterization**: `isEulerianCircuitGraph_lineGraph_of_not_isPathGraph`,
  `prisner_eulerian_mono`, `counterexample_prisner_mono_path`, `proposition_prisner`.
- **Whitney's line-graph isomorphism theorem**: `lineGraph_clawGraph_three_iso`,
  `proposition_whitney_lineGraph_iso`.

## Source correspondence

- `Introduction.tex:19-23`: Prisner's characterization (`proposition_prisner`), monotonicity
  for non-path connected graphs (`prisner_eulerian_mono`), and path boundary counterexample
  (`counterexample_prisner_mono_path`).
- `Introduction.tex:70-72`: line-graph vertex degree formula
  `proposition_degree_lineGraph_edge`.
- `Introduction.tex:74-76`: induced subgraph preservation under line graphs
  `proposition_subgraph_lineGraph_indContained`.
- `Introduction.tex:79-81`: Whitney's line-graph isomorphism theorem
  `proposition_whitney_lineGraph_iso`.

## Formalization Notes

- `Source_Files/Introduction.tex:23` (`arXiv:2602.09585v1`): the prose remark states without
  excluding path graphs that if `L^t(G)` is Eulerian then `L^r(G)` is Eulerian for all `r ≥ t`.
  For `G = P_2`, `L^1(P_2) ≃ P_1` is Eulerian whereas `L^2(P_2)` has empty vertex set and is not
  connected (`counterexample_prisner_mono_path`); `prisner_eulerian_mono` states the sharp
  repaired monotonicity for connected non-path graphs.
-/

public section

namespace Papers.arxiv_2602_09585

open SimpleGraph

/-! ### 1. Degree Formula and Subgraph Preservation in Line Graphs -/

section DegreeAndSubgraph

universe u v

private lemma one_le_degree_of_adj {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (hadj : G.Adj u v) : 1 ≤ G.degree u := by
  classical
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr hadj⟩

private lemma neighborFinset_lineGraph_eq {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (hadj : G.Adj u v) :
    (G.lineGraph).neighborFinset ⟨s(u, v), hadj⟩ =
      (G.incidentEdgeSetFinset u ∪ G.incidentEdgeSetFinset v) \ {⟨s(u, v), hadj⟩} := by
  ext e'
  simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.lineGraph_adj_iff_exists,
    Finset.mem_sdiff, Finset.mem_union, SimpleGraph.mem_incidentEdgeSetFinset_iff,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hne, w, hw1, hw2⟩
    refine ⟨?_, Ne.symm hne⟩
    rcases Sym2.mem_iff.mp hw1 with rfl | rfl
    · exact Or.inl hw2
    · exact Or.inr hw2
  · rintro ⟨hu | hv, hne⟩
    · exact ⟨Ne.symm hne, u, Sym2.mem_mk_left u v, hu⟩
    · exact ⟨Ne.symm hne, v, Sym2.mem_mk_right u v, hv⟩

private lemma inter_incidentEdgeSetFinset_eq_singleton {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {u v : V} (hadj : G.Adj u v) :
    G.incidentEdgeSetFinset u ∩ G.incidentEdgeSetFinset v = {⟨s(u, v), hadj⟩} := by
  apply Finset.coe_injective
  rw [Finset.coe_inter, G.coe_incidentEdgeSetFinset, G.coe_incidentEdgeSetFinset,
    Finset.coe_singleton]
  exact G.inter_incidentEdgeSet_eq_singleton hadj

/-- Additive form of the line-graph vertex degree identity:
`deg_{L(G)}(uv) + 2 = deg_G(u) + deg_G(v)`. -/
theorem degree_lineGraph_edge_add_two {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (hadj : G.Adj u v) :
    (G.lineGraph).degree ⟨s(u, v), hadj⟩ + 2 = G.degree u + G.degree v := by
  have hmem : (⟨s(u, v), hadj⟩ : G.edgeSet) ∈
      G.incidentEdgeSetFinset u ∪ G.incidentEdgeSetFinset v :=
    Finset.mem_union_left _ (SimpleGraph.mem_incidentEdgeSetFinset_iff.mpr (Sym2.mem_mk_left u v))
  have hdeg : (G.lineGraph).degree ⟨s(u, v), hadj⟩ + 1 =
      (G.incidentEdgeSetFinset u ∪ G.incidentEdgeSetFinset v).card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_lineGraph_eq G hadj,
      Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hmem), Finset.card_singleton]
    have hpos : 1 ≤ (G.incidentEdgeSetFinset u ∪ G.incidentEdgeSetFinset v).card :=
      Finset.card_pos.mpr ⟨⟨s(u, v), hadj⟩, hmem⟩
    omega
  have hunion := Finset.card_union_add_card_inter
    (G.incidentEdgeSetFinset u) (G.incidentEdgeSetFinset v)
  rw [inter_incidentEdgeSetFinset_eq_singleton G hadj, Finset.card_singleton,
    G.card_incidentEdgeSetFinset_eq_degree u, G.card_incidentEdgeSetFinset_eq_degree v] at hunion
  omega

/-- Degree of an edge vertex `uv` in `L(G)`:
`deg_{L(G)}(uv) = deg_G(u) + deg_G(v) - 2`. -/
theorem proposition_degree_lineGraph_edge {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (hadj : G.Adj u v) :
    (G.lineGraph).degree ⟨s(u, v), hadj⟩ = G.degree u + G.degree v - 2 := by
  have h := degree_lineGraph_edge_add_two G hadj; omega

/-- If `G₁` is a subgraph of `G₂`, then `L(G₁)` is an induced subgraph of `L(G₂)`. -/
theorem proposition_subgraph_lineGraph_indContained {V₁ : Type u} {V₂ : Type v}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (h : G₁ ⊑ G₂) :
    G₁.lineGraph ⊴ G₂.lineGraph :=
  h.isIndContained_lineGraph

end DegreeAndSubgraph

/-! ### 2. Prisner's Characterization of Iterated Eulerian Line Graphs -/

section Prisner

universe u

private lemma isPathGraph_of_card_le_one {V : Type u} [Fintype V] (G : SimpleGraph V)
    (hconn : G.Connected) (hcard : Fintype.card V ≤ 1) : IsPathGraph G := by
  classical
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
  have hacyc : G.IsAcyclic := fun v c hc ↦ by
    have h3 := hc.three_le_length
    have hle : c.support.tail.length ≤ Fintype.card V := hc.support_nodup.length_le_card
    rw [List.length_tail, Walk.length_support] at hle; omega
  refine isPathGraph_iff_isTree_and_degree_le_two.mpr ⟨⟨hconn, hacyc⟩, fun v ↦ ?_⟩
  have hlt := G.degree_lt_card_verts v; omega

private lemma exists_degree_le_one_of_isPathGraph {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hp : IsPathGraph G) : ∃ v : V, G.degree v ≤ 1 := by
  classical
  obtain ⟨n, hn, ⟨e⟩⟩ := hp
  refine ⟨e.symm ⟨0, by omega⟩, ?_⟩
  rw [e.symm.degree_eq ⟨0, by omega⟩, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : (SimpleGraph.pathGraph n).neighborFinset ⟨0, by omega⟩ ⊆
      ({⟨min 1 (n - 1), by omega⟩} : Finset (Fin n)) := fun w hw ↦ by
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj] at hw
    simp only [Finset.mem_singleton, Fin.ext_iff]; have := w.isLt; omega
  exact (Finset.card_le_card hsub).trans (by simp)

private lemma not_isCycleGraph_of_isPathGraph {V : Type u} [Finite V] {G : SimpleGraph V}
    (hp : IsPathGraph G) : ¬ IsCycleGraph G := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rintro ⟨m, hm, ⟨e⟩⟩
  obtain ⟨v, hv⟩ := exists_degree_le_one_of_isPathGraph hp; rw [← e.degree_eq v] at hv
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h2 := SimpleGraph.cycleGraph_degree_three_le (n := k) (v := e v); omega

private lemma degree_le_two_of_isPathGraph {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hp : IsPathGraph G) (v : V) : G.degree v ≤ 2 :=
  (isPathGraph_iff_isTree_and_degree_le_two.mp hp).2 v

private lemma not_isPathGraph_lineGraph {V : Type u} [Finite V] (H : SimpleGraph V)
    (hconn : H.Connected) (hnpath : ¬ IsPathGraph H) : ¬ IsPathGraph H.lineGraph := by
  classical
  have : Fintype V := Fintype.ofFinite V
  intro hpL
  have hacycL := (isPathGraph_iff_isTree_and_degree_le_two.mp hpL).1.isAcyclic
  have hdeg_le_two : ∀ v : V, H.degree v ≤ 2 := fun v ↦ by
    by_contra hgt
    have h3 : 2 < (H.incidentEdgeSetFinset v).card := by
      rw [H.card_incidentEdgeSetFinset_eq_degree v]; omega
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp h3
    have ha1 := H.isClique_incidentEdgeSet v (by simpa using ha) (by simpa using hb) hab
    have ha2 := H.isClique_incidentEdgeSet v (by simpa using hb) (by simpa using hc) hbc
    have ha3 := H.isClique_incidentEdgeSet v (by simpa using hc) (by simpa using ha) hac.symm
    let cyc : H.lineGraph.Walk a a := .cons ha1 (.cons ha2 (.cons ha3 .nil))
    exact hacycL cyc ((Walk.cons_isCycle_iff (.cons ha2 (.cons ha3 .nil)) ha1).mpr
      ⟨by simp [hab, hac, hbc, Ne.symm], by simp [hab, hac, hbc, Ne.symm]⟩)
  rcases isPathGraph_or_isCycleGraph_of_degree_le_two hconn hdeg_le_two with hp | ⟨m, hm, ⟨isoC⟩⟩
  · exact hnpath hp
  · exact not_isCycleGraph_of_isPathGraph
      ((iso_isPathGraph_iff (isoC.lineGraph.trans (lineGraph_cycleGraph_iso hm))).mp hpL)
      ⟨m, hm, ⟨Iso.refl⟩⟩

private lemma finite_iterVerts {V : Type u} [Finite V] (G : SimpleGraph V) (t : ℕ) :
    Finite (iterVerts G t) := by
  induction t with
  | zero => exact ‹Finite V›
  | succ t ih =>
    rw [iterVerts_succ]
    have := ih
    exact Subtype.finite

private lemma not_isPathGraph_iterLineGraph {V : Type u} [Finite V] (G : SimpleGraph V)
    (hconn : G.Connected) (hnpath : ¬ IsPathGraph G) (t : ℕ) :
    ¬ IsPathGraph (iterLineGraph G t) := by
  induction t with
  | zero => exact hnpath
  | succ t ih =>
    intro hp
    have hne_succ : Nonempty (iterVerts G (t + 1)) := by
      obtain ⟨n, hn, ⟨e⟩⟩ := hp; exact ⟨e.symm ⟨0, by omega⟩⟩
    have hne_t : Nonempty (iterVerts G t) := by obtain ⟨⟨⟨u, _⟩, _⟩⟩ := hne_succ; exact ⟨u⟩
    have := finite_iterVerts G t
    exact not_isPathGraph_lineGraph (iterLineGraph G t) (connected_iterLineGraph hconn t) ih hp

private lemma even_lineGraph_degree_iff {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {u v : V} (hadj : H.Adj u v) :
    Even (H.lineGraph.degree ⟨s(u, v), hadj⟩) ↔ (Even (H.degree u) ↔ Even (H.degree v)) := by
  have hu1 := one_le_degree_of_adj H hadj
  have hv1 := one_le_degree_of_adj H hadj.symm
  have hd := degree_lineGraph_edge_add_two H hadj
  constructor
  · rintro ⟨k, hk⟩
    rcases Nat.even_or_odd (H.degree u) with ⟨ku, hku⟩ | ⟨ku, hku⟩ <;>
    rcases Nat.even_or_odd (H.degree v) with ⟨kv, hkv⟩ | ⟨kv, hkv⟩
    · exact ⟨fun _ ↦ ⟨kv, hkv⟩, fun _ ↦ ⟨ku, hku⟩⟩
    · omega
    · omega
    · exact ⟨fun h ↦ (Nat.not_even_iff_odd.mpr ⟨ku, hku⟩ h).elim,
        fun h ↦ (Nat.not_even_iff_odd.mpr ⟨kv, hkv⟩ h).elim⟩
  · intro hpar
    rcases Nat.even_or_odd (H.degree u) with ⟨ku, hku⟩ | ⟨ku, hku⟩
    · obtain ⟨kv, hkv⟩ := hpar.mp ⟨ku, hku⟩; exact ⟨ku + kv - 1, by omega⟩
    · have hnv : ¬ Even (H.degree v) := fun hv ↦ Nat.not_even_iff_odd.mpr ⟨ku, hku⟩ (hpar.mpr hv)
      obtain ⟨kv, hkv⟩ := Nat.not_even_iff_odd.mp hnv; exact ⟨ku + kv, by omega⟩

/-- If a connected finite graph `H` is not a path graph and admits an Eulerian circuit, then its
line graph `H.lineGraph` also admits an Eulerian circuit and is not a path graph. -/
theorem isEulerianCircuitGraph_lineGraph_of_not_isPathGraph {V : Type u} [Finite V]
    (H : SimpleGraph V) (hconn : H.Connected) (hnpath : ¬ IsPathGraph H)
    (heul : IsEulerianCircuitGraph H) :
    IsEulerianCircuitGraph H.lineGraph ∧ ¬ IsPathGraph H.lineGraph := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨_, heven⟩ := isEulerianCircuitGraph_iff_forall_even_degree.mp heul
  have hcard2 : 2 ≤ Fintype.card V := by
    by_contra hlt; exact hnpath (isPathGraph_of_card_le_one H hconn (by omega))
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have : Nonempty H.edgeSet := nonempty_edgeSet_of_connected_nontrivial hconn
  refine ⟨isEulerianCircuitGraph_iff_forall_even_degree.mpr ⟨connected_lineGraph hconn, ?_⟩,
    not_isPathGraph_lineGraph H hconn hnpath⟩
  rintro ⟨e, he⟩; induction e using Sym2.ind with | _ u v =>
    exact (even_lineGraph_degree_iff H (H.mem_edgeSet.mp he)).mpr
      ⟨fun _ ↦ heven v, fun _ ↦ heven u⟩

/-- For any connected graph `G` that is not a path graph, if `L^t(G)` has an Eulerian circuit,
then `L^r(G)` has an Eulerian circuit for every `r ≥ t`. -/
theorem prisner_eulerian_mono {V : Type u} [Finite V] (G : SimpleGraph V)
    (hconn : G.Connected) (hnpath : ¬ IsPathGraph G) {t : ℕ}
    (ht : IsEulerianCircuitGraph (iterLineGraph G t)) {r : ℕ} (hr : t ≤ r) :
    IsEulerianCircuitGraph (iterLineGraph G r) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr; clear hr
  induction d with
  | zero => exact ht
  | succ d ih =>
    have hne_td : Nonempty (iterVerts G (t + d)) := ih.1.nonempty
    exact (isEulerianCircuitGraph_lineGraph_of_not_isPathGraph (iterLineGraph G (t + d))
      (connected_iterLineGraph hconn (t + d)) (not_isPathGraph_iterLineGraph G hconn hnpath (t + d))
      ih).1

private noncomputable def iterLineGraphPathGraphIso :
    (m : ℕ) → iterLineGraph (SimpleGraph.pathGraph (m + 1)) m ≃g SimpleGraph.pathGraph 1
  | 0 => Iso.refl
  | m + 1 =>
    (iterLineGraphLineGraphIso (SimpleGraph.pathGraph (m + 2)) m).trans
      ((isoIterLineGraph (lineGraph_pathGraph_iso (m + 1)) m).trans (iterLineGraphPathGraphIso m))

private lemma isEulerianCircuitGraph_pathGraph_one :
    IsEulerianCircuitGraph (SimpleGraph.pathGraph 1) := by
  refine isEulerianCircuitGraph_iff_forall_even_degree.mpr
    ⟨⟨fun i j ↦ by fin_cases i; fin_cases j; exact .rfl⟩, fun i ↦ ?_⟩
  fin_cases i
  have hdeg : (SimpleGraph.pathGraph 1).degree (0 : Fin 1) = 0 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro w hw; fin_cases w; rw [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj] at hw
    omega
  change Even ((SimpleGraph.pathGraph 1).degree (0 : Fin 1)); rw [hdeg]; exact Even.zero

/-- Counterexample showing that monotonicity of Eulerian iterated line graphs fails for path
graphs: `L^1(P_2) ≃ P_1` has an Eulerian circuit, while `L^2(P_2)` has empty vertex set and is
not connected. -/
theorem counterexample_prisner_mono_path :
    IsEulerianCircuitGraph (iterLineGraph (SimpleGraph.pathGraph 2) 1) ∧
      ¬ IsEulerianCircuitGraph (iterLineGraph (SimpleGraph.pathGraph 2) 2) := by
  refine ⟨(iso_isEulerianCircuitGraph_iff (iterLineGraphPathGraphIso 1)).mpr
    isEulerianCircuitGraph_pathGraph_one, fun h2 ↦ ?_⟩
  have hne : Nonempty (iterVerts (SimpleGraph.pathGraph 2) 2) := h2.1.nonempty
  have hiso : iterLineGraph (SimpleGraph.pathGraph 2) 2 ≃g (SimpleGraph.pathGraph 1).lineGraph :=
    (iterLineGraphSuccIso (SimpleGraph.pathGraph 2) 1).trans (iterLineGraphPathGraphIso 1).lineGraph
  obtain ⟨e⟩ := hne; rcases hiso e with ⟨s, hs⟩
  induction s using Sym2.ind with | _ a b =>
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj] at hs
    fin_cases a; fin_cases b; simp at hs

private lemma isEulerianCircuitGraph_of_isPathGraph {V : Type u} (G : SimpleGraph V)
    (hp : IsPathGraph G) : ∃ t : ℕ, IsEulerianCircuitGraph (iterLineGraph G t) := by
  obtain ⟨n, hn, ⟨e⟩⟩ := hp; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact ⟨m, (iso_isEulerianCircuitGraph_iff
    ((isoIterLineGraph e m).trans (iterLineGraphPathGraphIso m))).mpr
    isEulerianCircuitGraph_pathGraph_one⟩

private lemma isEulerianCircuitGraph_one_of_forall_odd_degree {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hodd : ∀ v : V, Odd (G.degree v)) : IsEulerianCircuitGraph (iterLineGraph G 1) := by
  classical
  obtain ⟨v₀⟩ := hconn.nonempty
  have hcard2 : 2 ≤ Fintype.card V := by
    by_contra hlt; have hdeg0 : G.degree v₀ = 0 := by have := G.degree_lt_card_verts v₀; omega
    obtain ⟨k, hk⟩ := hodd v₀; omega
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hne : Nonempty G.edgeSet := nonempty_edgeSet_of_connected_nontrivial hconn
  refine (iso_isEulerianCircuitGraph_iff
    ((iterLineGraphSuccIso G 0).trans (iterLineGraphZeroIso G).lineGraph)).mpr ?_
  refine isEulerianCircuitGraph_iff_forall_even_degree.mpr ⟨connected_lineGraph hconn, ?_⟩
  rintro ⟨e, he⟩; induction e using Sym2.ind with | _ u v =>
    exact (even_lineGraph_degree_iff G (G.mem_edgeSet.mp he)).mpr
      ⟨fun hu ↦ (Nat.not_even_iff_odd.mpr (hodd u) hu).elim,
       fun hv ↦ (Nat.not_even_iff_odd.mpr (hodd v) hv).elim⟩

private lemma forall_odd_degree_lineGraph_of_bipartite_critical {V : Type u} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcrit : ∀ u v : V, G.Adj u v → (Odd (G.degree u) ↔ Even (G.degree v)))
    (e : G.edgeSet) : Odd (G.lineGraph.degree e) := by
  rcases e with ⟨e, he⟩; induction e using Sym2.ind with | _ u v =>
    have hadj : G.Adj u v := G.mem_edgeSet.mp he
    rw [← Nat.not_even_iff_odd, even_lineGraph_degree_iff G hadj]
    have hpar := hcrit u v hadj; rw [← Nat.not_even_iff_odd] at hpar; tauto

private structure HasMixedEdgesAndTriangle {W : Type u} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] : Prop where
  conn : H.Connected
  has_crit : ∃ e : Sym2 W, IsCriticalEdge H e
  has_noncrit : ∃ e : Sym2 W, IsNonCriticalEdge H e
  has_triangle : ∃ a b c : W, H.Adj a b ∧ H.Adj b c ∧ H.Adj c a

private lemma exists_critical_edge_of_not_same_parity {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hnot : ¬ ∀ u v : V, Even (G.degree u) ↔ Even (G.degree v)) :
    ∃ e : Sym2 V, IsCriticalEdge G e := by
  have hex : ∃ u v : V, ¬ (Even (G.degree u) ↔ Even (G.degree v)) := by
    by_contra h; exact hnot fun u v ↦ by by_contra huv; exact h ⟨u, v, huv⟩
  obtain ⟨u, v, hpar⟩ := hex; obtain ⟨p⟩ := hconn u v
  suffices ∀ {a b : V} (q : G.Walk a b), ¬ (Even (G.degree a) ↔ Even (G.degree b)) →
      ∃ e : Sym2 V, IsCriticalEdge G e from this p hpar
  intro a b q; induction q with
  | nil => intro h; exact (h Iff.rfl).elim
  | @cons x y _ hxy _ ih =>
    intro hxz
    by_cases hxy_par : Even (G.degree x) ↔ Even (G.degree y)
    · exact ih fun hyz ↦ hxz (hxy_par.trans hyz)
    · refine ⟨s(x, y), isCriticalEdge_mk_iff.mpr ⟨hxy, ?_⟩⟩
      simp only [← Nat.not_even_iff_odd] at hxy_par ⊢; tauto

private lemma exists_nonCritical_edge_of_not_bipartite_critical {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hnot : ¬ (G.IsBipartite ∧ ∀ u v : V, G.Adj u v → (Odd (G.degree u) ↔ Even (G.degree v)))) :
    ∃ e : Sym2 V, IsNonCriticalEdge G e := by
  by_contra hall; push Not at hall
  have hcrit : ∀ u v : V, G.Adj u v → (Odd (G.degree u) ↔ Even (G.degree v)) := by
    intro u v hadj; have hnc := hall s(u, v); rw [isNonCriticalEdge_mk_iff] at hnc
    have hnot_iff : ¬ (Odd (G.degree u) ↔ Odd (G.degree v)) := fun h ↦ hnc ⟨hadj, h⟩
    rw [← Nat.not_odd_iff_even]; tauto
  refine hnot ⟨SimpleGraph.IsBipartiteWith.isBipartite
    (s := {v : V | Even (G.degree v)}) (t := {v : V | Odd (G.degree v)}) ⟨?_, ?_⟩, hcrit⟩
  · rw [Set.disjoint_left]; intro v hev hodd; exact (Nat.not_even_iff_odd.mpr hodd) hev
  · intro u v hadj; have hpar := hcrit u v hadj; rw [← Nat.not_even_iff_odd] at hpar
    rcases Nat.even_or_odd (G.degree u) with hev | hodd
    · exact Or.inl ⟨hev, Nat.not_even_iff_odd.mp fun hv ↦ by tauto⟩
    · exact Or.inr ⟨hodd, by rw [← Nat.not_even_iff_odd] at hodd; tauto⟩

private lemma exists_critical_edge_lineGraph_of_mixed {W : Type u} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hconnL : H.lineGraph.Connected)
    (hcrit : ∃ e : Sym2 W, IsCriticalEdge H e) (hnoncrit : ∃ e : Sym2 W, IsNonCriticalEdge H e) :
    ∃ e : Sym2 H.edgeSet, IsCriticalEdge H.lineGraph e := by
  obtain ⟨ec, hec⟩ := hcrit; induction ec using Sym2.ind with | _ u₁ v₁ =>
    rw [isCriticalEdge_mk_iff] at hec; obtain ⟨en, hen⟩ := hnoncrit
    induction en using Sym2.ind with | _ u₂ v₂ =>
      rw [isNonCriticalEdge_mk_iff] at hen
      have hne_ev : ¬ Even (H.lineGraph.degree ⟨s(u₁, v₁), hec.1⟩) := by
        rw [even_lineGraph_degree_iff H hec.1]; rw [← Nat.not_even_iff_odd] at hec; tauto
      have hev : Even (H.lineGraph.degree ⟨s(u₂, v₂), hen.1⟩) := by
        rw [even_lineGraph_degree_iff H hen.1]; simp only [← Nat.not_even_iff_odd] at hen; tauto
      refine exists_critical_edge_of_not_same_parity H.lineGraph hconnL fun hall ↦
        hne_ev ((hall ⟨s(u₁, v₁), hec.1⟩ ⟨s(u₂, v₂), hen.1⟩).mpr hev)

private lemma exists_nonCritical_edge_of_triangle {W : Type u} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] {a b c : W} (hab : H.Adj a b) (hbc : H.Adj b c) (hca : H.Adj c a) :
    ∃ e : Sym2 W, IsNonCriticalEdge H e := by
  by_cases h1 : Odd (H.degree a) ↔ Odd (H.degree b)
  · exact ⟨s(a, b), isNonCriticalEdge_mk_iff.mpr ⟨hab, h1⟩⟩
  · by_cases h2 : Odd (H.degree b) ↔ Odd (H.degree c)
    · exact ⟨s(b, c), isNonCriticalEdge_mk_iff.mpr ⟨hbc, h2⟩⟩
    · exact ⟨s(c, a), isNonCriticalEdge_mk_iff.mpr ⟨hca, by tauto⟩⟩

private lemma hasMixedEdgesAndTriangle_lineGraph_base {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hcrit : ∃ e : Sym2 V, IsCriticalEdge G e) (hnoncrit : ∃ e : Sym2 V, IsNonCriticalEdge G e)
    {v : V} (hv3 : 3 ≤ G.degree v) : HasMixedEdgesAndTriangle G.lineGraph := by
  have hne : Nonempty G.edgeSet := by obtain ⟨ec, hec⟩ := hcrit; exact ⟨⟨ec, hec.1⟩⟩
  have hconnL : G.lineGraph.Connected := connected_lineGraph hconn
  have h3 : 2 < (G.incidentEdgeSetFinset v).card := by
    rw [G.card_incidentEdgeSetFinset_eq_degree v]; omega
  obtain ⟨e₁, h1, e₂, h2, e₃, h3m, h12, h13, h23⟩ := Finset.two_lt_card.mp h3
  have ha12 := G.isClique_incidentEdgeSet v (by simpa using h1) (by simpa using h2) h12
  have ha23 := G.isClique_incidentEdgeSet v (by simpa using h2) (by simpa using h3m) h23
  have ha31 := G.isClique_incidentEdgeSet v (by simpa using h3m) (by simpa using h1) h13.symm
  exact ⟨hconnL, exists_critical_edge_lineGraph_of_mixed G hconnL hcrit hnoncrit,
    exists_nonCritical_edge_of_triangle G.lineGraph ha12 ha23 ha31, ⟨e₁, e₂, e₃, ha12, ha23, ha31⟩⟩

private lemma hasMixedEdgesAndTriangle_lineGraph_step {W : Type u} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (h : HasMixedEdgesAndTriangle H) :
    HasMixedEdgesAndTriangle H.lineGraph := by
  obtain ⟨hconn, hcrit, hnoncrit, a, b, c, hab, hbc, hca⟩ := h
  have hne : Nonempty H.edgeSet := ⟨⟨s(a, b), hab⟩⟩
  have hconnL : H.lineGraph.Connected := connected_lineGraph hconn
  let e₁ : H.edgeSet := ⟨s(a, b), hab⟩; let e₂ : H.edgeSet := ⟨s(b, c), hbc⟩
  let e₃ : H.edgeSet := ⟨s(c, a), hca⟩
  have hne : ∀ {x y z : W} (hxy : H.Adj x y) (_ : H.Adj y z) (hzx : H.Adj z x),
      (⟨s(x, y), hxy⟩ : H.edgeSet) ≠ ⟨s(y, z), ‹_›⟩ := fun hxy _ hzx heq ↦ by
    rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨rfl, _⟩ | ⟨h1, _⟩
    · exact hxy.ne rfl
    · exact hzx.ne h1.symm
  have ha12 : H.lineGraph.Adj e₁ e₂ := SimpleGraph.lineGraph_adj_iff_exists.mpr
    ⟨hne hab hbc hca, b, Sym2.mem_mk_right a b, Sym2.mem_mk_left b c⟩
  have ha23 : H.lineGraph.Adj e₂ e₃ := SimpleGraph.lineGraph_adj_iff_exists.mpr
    ⟨hne hbc hca hab, c, Sym2.mem_mk_right b c, Sym2.mem_mk_left c a⟩
  have ha31 : H.lineGraph.Adj e₃ e₁ := SimpleGraph.lineGraph_adj_iff_exists.mpr
    ⟨hne hca hab hbc, a, Sym2.mem_mk_right c a, Sym2.mem_mk_left a b⟩
  exact ⟨hconnL, exists_critical_edge_lineGraph_of_mixed H hconnL hcrit hnoncrit,
    exists_nonCritical_edge_of_triangle H.lineGraph ha12 ha23 ha31, ⟨e₁, e₂, e₃, ha12, ha23, ha31⟩⟩

/-- **Prisner's theorem (2000)**: a connected finite graph `G` has some iterated line graph
`L^t(G)` admitting an Eulerian circuit if and only if `G` is a path graph, all vertices of `G`
have the same degree parity, or `G` is bipartite and every edge joins an odd-degree vertex to an
even-degree vertex. -/
theorem proposition_prisner {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) :
    (∃ t : ℕ, IsEulerianCircuitGraph (iterLineGraph G t)) ↔
      IsPathGraph G ∨
        (∀ u v : V, (Even (G.degree u) ↔ Even (G.degree v))) ∨
        (G.IsBipartite ∧ ∀ u v : V, G.Adj u v → (Odd (G.degree u) ↔ Even (G.degree v))) := by
  classical
  constructor
  · rintro ⟨t, ht⟩; by_contra hnone
    have hnpath : ¬ IsPathGraph G := fun h ↦ hnone (.inl h)
    have hnot_same : ¬ ∀ u v : V, (Even (G.degree u) ↔ Even (G.degree v)) :=
      fun h ↦ hnone (.inr (.inl h))
    have hnot_bip : ¬ (G.IsBipartite ∧
        ∀ u v : V, G.Adj u v → (Odd (G.degree u) ↔ Even (G.degree v))) :=
      fun h ↦ hnone (.inr (.inr h))
    have hcrit := exists_critical_edge_of_not_same_parity G hconn hnot_same
    have hnoncrit := exists_nonCritical_edge_of_not_bipartite_critical G hnot_bip
    have hncycle : ¬ IsCycleGraph G := by
      rintro ⟨n, hn, ⟨isoC⟩⟩; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      apply hnot_same; intro u v
      rw [← isoC.degree_eq u, ← isoC.degree_eq v, SimpleGraph.cycleGraph_degree_three_le,
        SimpleGraph.cycleGraph_degree_three_le]
    have hex_deg3 : ∃ v : V, 3 ≤ G.degree v := by
      by_contra hle2
      have hdeg2 : ∀ v : V, G.degree v ≤ 2 := fun v ↦ by
        by_contra hgt; exact hle2 ⟨v, by omega⟩
      rcases isPathGraph_or_isCycleGraph_of_degree_le_two hconn hdeg2 with hp | hc
      · exact hnpath hp
      · exact hncycle hc
    obtain ⟨v₀, hv₀⟩ := hex_deg3
    have hmix : ∀ k : ℕ, HasMixedEdgesAndTriangle (iterLineGraph G (k + 1)) := fun k ↦ by
      induction k with
      | zero => exact hasMixedEdgesAndTriangle_lineGraph_base G hconn hcrit hnoncrit hv₀
      | succ k ih => exact hasMixedEdgesAndTriangle_lineGraph_step (iterLineGraph G (k + 1)) ih
    have contr_crit : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
        IsEulerianCircuitGraph H → (∃ e : Sym2 W, IsCriticalEdge H e) → False := by
      intro W _ H _ heul ⟨ec, hec⟩
      obtain ⟨_, heven⟩ := isEulerianCircuitGraph_iff_forall_even_degree.mp heul
      induction ec using Sym2.ind with | _ u v =>
        rw [isCriticalEdge_mk_iff] at hec
        have hu := heven u; have hv := heven v; rw [← Nat.not_even_iff_odd] at hec; tauto
    cases t with
    | zero => exact contr_crit G ht hcrit
    | succ k => exact contr_crit (iterLineGraph G (k + 1)) ht (hmix k).has_crit
  · rintro (hp | hsame | ⟨_, hcrit⟩)
    · exact isEulerianCircuitGraph_of_isPathGraph G hp
    · obtain ⟨v₀⟩ := hconn.nonempty
      rcases Nat.even_or_odd (G.degree v₀) with hev₀ | hodd₀
      · exact ⟨0, isEulerianCircuitGraph_iff_forall_even_degree.mpr
          ⟨hconn, fun v ↦ (hsame v v₀).mpr hev₀⟩⟩
      · exact ⟨1, isEulerianCircuitGraph_one_of_forall_odd_degree G hconn fun v ↦
          Nat.not_even_iff_odd.mp fun hev ↦
            (Nat.not_even_iff_odd.mpr hodd₀) ((hsame v v₀).mp hev)⟩
    · by_cases hp : IsPathGraph G
      · exact isEulerianCircuitGraph_of_isPathGraph G hp
      · have hcard2 : 2 ≤ Fintype.card V := by
          by_contra hlt; exact hp (isPathGraph_of_card_le_one G hconn (by omega))
        have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        have hne : Nonempty G.edgeSet := nonempty_edgeSet_of_connected_nontrivial hconn
        exact ⟨2, (iso_isEulerianCircuitGraph_iff (iterLineGraphLineGraphIso G 1)).mpr
          (isEulerianCircuitGraph_one_of_forall_odd_degree G.lineGraph
            (connected_lineGraph hconn)
            (forall_odd_degree_lineGraph_of_bipartite_critical G hcrit))⟩

end Prisner

/-! ### 3. Whitney's Line-Graph Isomorphism Theorem -/

section Whitney

universe u v

/-- Explicit isomorphism between the line graph of the `3`-leaf claw and `cycleGraph 3`. -/
noncomputable def lineGraph_clawGraph_three_iso :
    (SimpleGraph.clawGraph 3).lineGraph ≃g SimpleGraph.cycleGraph 3 := by
  let toEdge : Fin 3 → (SimpleGraph.clawGraph 3).edgeSet := fun i ↦
    ⟨s(none, some i), by simp⟩
  have hinj : Function.Injective toEdge := fun i j hij ↦ by
    rcases Sym2.eq_iff.mp (congrArg Subtype.val hij) with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Option.some.inj h2
    · exact (Option.some_ne_none j h1.symm).elim
  have hsurj : Function.Surjective toEdge := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with | _ a b =>
      rw [SimpleGraph.mem_edgeSet, clawGraph_adj] at he
      rcases a with _ | i <;> rcases b with _ | j
      · exact (he.1 rfl).elim
      · exact ⟨j, Subtype.ext rfl⟩
      · exact ⟨i, Subtype.ext Sym2.eq_swap⟩
      · simp at he
  refine Iso.symm ⟨Equiv.ofBijective toEdge ⟨hinj, hsurj⟩, fun {i j} ↦ ?_⟩
  change (SimpleGraph.clawGraph 3).lineGraph.Adj (toEdge i) (toEdge j) ↔
    (SimpleGraph.cycleGraph 3).Adj i j
  rw [SimpleGraph.lineGraph_adj_iff_exists]
  constructor
  · rintro ⟨hne, _⟩
    have hij : i ≠ j := fun h ↦ hne (congrArg toEdge h)
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  · intro hadj; exact ⟨hinj.ne hadj.ne, none, by simp [toEdge], by simp [toEdge]⟩

private lemma nonempty_lineGraph_iso_of_triangle_claw {V₁ : Type u} {V₂ : Type v}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h : (IsTriangleGraph G₁ ∧ IsClawGraph G₂) ∨ (IsClawGraph G₁ ∧ IsTriangleGraph G₂)) :
    Nonempty (G₁.lineGraph ≃g G₂.lineGraph) := by
  have htri_claw : (SimpleGraph.cycleGraph 3).lineGraph ≃g (SimpleGraph.clawGraph 3).lineGraph :=
    (lineGraph_cycleGraph_iso le_rfl).trans lineGraph_clawGraph_three_iso.symm
  rcases h with ⟨⟨f₁⟩, ⟨f₂⟩⟩ | ⟨⟨f₁⟩, ⟨f₂⟩⟩
  · exact ⟨f₁.lineGraph.trans (htri_claw.trans f₂.lineGraph.symm)⟩
  · exact ⟨f₁.lineGraph.trans (htri_claw.symm.trans f₂.lineGraph.symm)⟩

private lemma connected_le_three_edges_cases {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) (hm : G.edgeFinset.card ≤ 3) :
    (G.edgeFinset.card = 0 ∧ Nonempty (G ≃g SimpleGraph.pathGraph 1)) ∨
    (G.edgeFinset.card = 1 ∧ Nonempty (G ≃g SimpleGraph.pathGraph 2)) ∨
    (G.edgeFinset.card = 2 ∧ Nonempty (G ≃g SimpleGraph.pathGraph 3)) ∨
    (G.edgeFinset.card = 3 ∧
      (Nonempty (G ≃g SimpleGraph.pathGraph 4) ∨ IsTriangleGraph G ∨ IsClawGraph G)) := by
  classical
  have hV_ge : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
  have hV_le : Fintype.card V ≤ G.edgeFinset.card + 1 := by
    have := hconn.card_vert_le_card_edgeSet_add_one
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet] at this
  have hE_le := G.card_edgeFinset_le_card_choose_two
  have htree_path : ∀ k : ℕ, k ≤ 3 → G.edgeFinset.card + 1 = k → Fintype.card V = k →
      Nonempty (G ≃g SimpleGraph.pathGraph k) := fun k _ he hk ↦ by
    have htree : G.IsTree := SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]; omega⟩
    have hiso := htree.nonempty_iso_pathGraph_of_degree_le_two fun v ↦ by
      have := G.degree_lt_card_verts v; omega
    rwa [hk] at hiso
  have hV_ge3_of_2 : 2 ≤ G.edgeFinset.card → 3 ≤ Fintype.card V := fun _ ↦ by
    by_contra hlt
    have hch : (Fintype.card V).choose 2 ≤ 1 := by
      rcases (by omega : Fintype.card V = 1 ∨ Fintype.card V = 2) with h | h <;> rw [h] <;> decide
    omega
  rcases Nat.eq_zero_or_pos G.edgeFinset.card with hm0 | hm_pos
  · left; obtain ⟨n, _, ⟨iso⟩⟩ := isPathGraph_of_card_le_one G hconn (by omega)
    have hn1 : n = 1 := by
      have := Fintype.card_congr iso.toEquiv; rw [Fintype.card_fin] at this; omega
    subst hn1; exact ⟨hm0, ⟨iso⟩⟩
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm_pos) with hm1 | hm_ge2
    · right; left
      have hV2 : Fintype.card V = 2 := by
        by_contra hne
        have hch : (1 : ℕ).choose 2 = 0 := by decide
        rw [(by omega : Fintype.card V = 1), hch] at hE_le; omega
      exact ⟨hm1.symm, htree_path 2 (by omega) (by omega) hV2⟩
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm_ge2) with hm2 | hm3
      · right; right; left
        exact ⟨hm2.symm, htree_path 3 (by omega) (by omega) (by have := hV_ge3_of_2 hm_ge2; omega)⟩
      · right; right; right; have hm_eq3 : G.edgeFinset.card = 3 := by omega
        refine ⟨hm_eq3, ?_⟩
        rcases eq_or_lt_of_le (hV_ge3_of_2 hm_ge2) with hV3 | hV4
        · right; left
          rcases isPathGraph_or_isCycleGraph_of_degree_le_two hconn
              (fun v ↦ by have := G.degree_lt_card_verts v; omega) with
            ⟨n, _, ⟨iso⟩⟩ | ⟨n, _, ⟨iso⟩⟩
          · have hn3 : n = 3 := by
              have := Fintype.card_congr iso.toEquiv; rw [Fintype.card_fin] at this; omega
            subst hn3; have he := iso.card_edgeFinset_eq
            have hpe := (SimpleGraph.isTree_pathGraph_add_one 2).card_edgeFinset
            rw [Fintype.card_fin] at hpe
            change (SimpleGraph.pathGraph 3).edgeFinset.card + 1 = 3 at hpe; omega
          · have hn3 : n = 3 := by
              have := Fintype.card_congr iso.toEquiv; rw [Fintype.card_fin] at this; omega
            subst hn3; exact ⟨iso⟩
        · have hV_eq4 : Fintype.card V = 4 := by omega
          by_cases hdeg2 : ∀ v : V, G.degree v ≤ 2
          · have htree : G.IsTree := SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, by
              rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]
              omega⟩
            have hiso := htree.nonempty_iso_pathGraph_of_degree_le_two hdeg2
            rw [hV_eq4] at hiso; exact Or.inl hiso
          · right; right
            have hprol : ¬ IsProlific G := fun hp ↦ by have := hp.2.2; omega
            rw [isProlific_iff_connected_and_not_path_cycle_claw] at hprol
            by_contra hnclaw
            refine hprol ⟨hconn, fun hp ↦ hdeg2 (degree_le_two_of_isPathGraph hp), ?_, hnclaw⟩
            rintro ⟨n, hn, ⟨iso⟩⟩; apply hdeg2; intro v; rw [← iso.degree_eq v]
            obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
            exact le_of_eq SimpleGraph.cycleGraph_degree_three_le

private lemma whitney_small_edges {V₁ : Type u} {V₂ : Type v} [Fintype V₁] [Finite V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj]
    (hconn₁ : G₁.Connected) (hconn₂ : G₂.Connected) (hnotiso : IsEmpty (G₁ ≃g G₂))
    (hm : G₁.edgeFinset.card ≤ 3) (φ : G₁.lineGraph ≃g G₂.lineGraph) :
    (IsTriangleGraph G₁ ∧ IsClawGraph G₂) ∨ (IsClawGraph G₁ ∧ IsTriangleGraph G₂) := by
  classical
  have : Fintype V₂ := Fintype.ofFinite V₂
  have hm_eq : G₁.edgeFinset.card = G₂.edgeFinset.card := by
    rw [SimpleGraph.edgeFinset_card, SimpleGraph.edgeFinset_card]
    exact Fintype.card_congr φ.toEquiv
  have hEL_eq : G₁.lineGraph.edgeFinset.card = G₂.lineGraph.edgeFinset.card := φ.card_edgeFinset_eq
  rcases connected_le_three_edges_cases G₁ hconn₁ hm with
    ⟨h0, ⟨e₁⟩⟩ | ⟨h1, ⟨e₁⟩⟩ | ⟨h2, ⟨e₁⟩⟩ | ⟨h3, hcases₁⟩ <;>
  rcases connected_le_three_edges_cases G₂ hconn₂ (by omega) with
    ⟨h0', ⟨e₂⟩⟩ | ⟨h1', ⟨e₂⟩⟩ | ⟨h2', ⟨e₂⟩⟩ | ⟨h3', hcases₂⟩
  all_goals try omega
  · exact (hnotiso.false (e₁.trans e₂.symm)).elim
  · exact (hnotiso.false (e₁.trans e₂.symm)).elim
  · exact (hnotiso.false (e₁.trans e₂.symm)).elim
  · have hP4_edges : (SimpleGraph.pathGraph 4).lineGraph.edgeFinset.card = 2 := by
      rw [(lineGraph_pathGraph_iso 3).card_edgeFinset_eq]
      have ht := (SimpleGraph.isTree_pathGraph_add_one 2).card_edgeFinset
      rw [Fintype.card_fin] at ht; change (SimpleGraph.pathGraph 3).edgeFinset.card + 1 = 3 at ht
      omega
    have hC3_raw : (SimpleGraph.cycleGraph 3).edgeFinset.card = 3 := by
      have hsum := (SimpleGraph.cycleGraph 3).sum_degrees_eq_twice_card_edges
      have hdeg : ∑ v : Fin 3, (SimpleGraph.cycleGraph 3).degree v = 6 := by
        simp [SimpleGraph.cycleGraph_degree_three_le (n := 0)]
      omega
    have hC3_edges : (SimpleGraph.cycleGraph 3).lineGraph.edgeFinset.card = 3 := by
      rw [(lineGraph_cycleGraph_iso le_rfl).card_edgeFinset_eq, hC3_raw]
    have hK13_edges : (SimpleGraph.clawGraph 3).lineGraph.edgeFinset.card = 3 := by
      rw [lineGraph_clawGraph_three_iso.card_edgeFinset_eq, hC3_raw]
    have hP4 : G₁ ≃g SimpleGraph.pathGraph 4 → G₁.lineGraph.edgeFinset.card = 2 := fun iso ↦
      iso.lineGraph.card_edgeFinset_eq.trans hP4_edges
    have hC3_1 : IsTriangleGraph G₁ → G₁.lineGraph.edgeFinset.card = 3 := fun ht ↦
      let ⟨iso⟩ := isTriangleGraph_iff.mp ht; iso.lineGraph.card_edgeFinset_eq.trans hC3_edges
    have hK13_1 : IsClawGraph G₁ → G₁.lineGraph.edgeFinset.card = 3 := fun hc ↦
      let ⟨iso⟩ := isClawGraph_iff.mp hc; iso.lineGraph.card_edgeFinset_eq.trans hK13_edges
    have hP4_2 : G₂ ≃g SimpleGraph.pathGraph 4 → G₂.lineGraph.edgeFinset.card = 2 := fun iso ↦
      iso.lineGraph.card_edgeFinset_eq.trans hP4_edges
    have hC3_2 : IsTriangleGraph G₂ → G₂.lineGraph.edgeFinset.card = 3 := fun ht ↦
      let ⟨iso⟩ := isTriangleGraph_iff.mp ht; iso.lineGraph.card_edgeFinset_eq.trans hC3_edges
    have hK13_2 : IsClawGraph G₂ → G₂.lineGraph.edgeFinset.card = 3 := fun hc ↦
      let ⟨iso⟩ := isClawGraph_iff.mp hc; iso.lineGraph.card_edgeFinset_eq.trans hK13_edges
    rcases hcases₁ with ⟨⟨p₁⟩⟩ | ht₁ | hc₁ <;> rcases hcases₂ with ⟨⟨p₂⟩⟩ | ht₂ | hc₂
    · exact (hnotiso.false (p₁.trans p₂.symm)).elim
    · have := hP4 p₁; have := hC3_2 ht₂; omega
    · have := hP4 p₁; have := hK13_2 hc₂; omega
    · have := hC3_1 ht₁; have := hP4_2 p₂; omega
    · obtain ⟨t₁⟩ := isTriangleGraph_iff.mp ht₁; obtain ⟨t₂⟩ := isTriangleGraph_iff.mp ht₂
      exact (hnotiso.false (t₁.trans t₂.symm)).elim
    · exact Or.inl ⟨ht₁, hc₂⟩
    · have := hK13_1 hc₁; have := hP4_2 p₂; omega
    · exact Or.inr ⟨hc₁, ht₂⟩
    · obtain ⟨c₁⟩ := isClawGraph_iff.mp hc₁; obtain ⟨c₂⟩ := isClawGraph_iff.mp hc₂
      exact (hnotiso.false (c₁.trans c₂.symm)).elim

private theorem isClique_triangle_case {V : Type u} (G : SimpleGraph V)
    {K : Set G.edgeSet} (hK : G.lineGraph.IsClique K) (hstar : ¬ ∃ v : V, K ⊆ G.incidentEdgeSet v)
    (hKne : K.Nonempty) :
    ∃ (a b c : V) (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a),
      K = {⟨s(a, b), hab⟩, ⟨s(b, c), hbc⟩, ⟨s(c, a), hca⟩} := by
  obtain ⟨⟨e₁, he₁_mem⟩, he₁⟩ := hKne
  rcases e₁ with ⟨a, b⟩
  have hab : G.Adj a b := he₁_mem
  have hna : ¬ K ⊆ G.incidentEdgeSet a := fun h ↦ hstar ⟨a, h⟩
  have hnb : ¬ K ⊆ G.incidentEdgeSet b := fun h ↦ hstar ⟨b, h⟩
  rw [Set.not_subset] at hna hnb
  obtain ⟨e₂, he₂, ha₂⟩ := hna; obtain ⟨e₃, he₃, hb₃⟩ := hnb
  have hne12 : (⟨s(a, b), hab⟩ : G.edgeSet) ≠ e₂ := fun h ↦ ha₂ (h ▸ Sym2.mem_mk_left a b)
  have hne13 : (⟨s(a, b), hab⟩ : G.edgeSet) ≠ e₃ := fun h ↦ hb₃ (h ▸ Sym2.mem_mk_right a b)
  obtain ⟨-, w₁, hw1_1, hw1_2⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp (hK he₁ he₂ hne12)
  obtain ⟨-, w₂, hw2_1, hw2_3⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp (hK he₁ he₃ hne13)
  have hb₂ : b ∈ (e₂.1 : Sym2 V) := by
    rcases Sym2.mem_iff.mp hw1_1 with rfl | rfl
    · exact (ha₂ hw1_2).elim
    · exact hw1_2
  have ha₃ : a ∈ (e₃.1 : Sym2 V) := by
    rcases Sym2.mem_iff.mp hw2_1 with rfl | rfl
    · exact hw2_3
    · exact (hb₃ hw2_3).elim
  have hne23 : e₂ ≠ e₃ := fun h ↦ hb₃ (h ▸ hb₂)
  obtain ⟨-, c, hc₂, hc₃⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp (hK he₂ he₃ hne23)
  have he₂_eq : e₂.1 = s(b, c) :=
    (Sym2.mem_and_mem_iff fun h ↦ hb₃ (by rw [← h] at hc₃; exact hc₃)).mp ⟨hb₂, hc₂⟩
  have he₃_eq : e₃.1 = s(c, a) :=
    (Sym2.mem_and_mem_iff fun h ↦ ha₂ (by rw [h] at hc₂; exact hc₂)).mp ⟨hc₃, ha₃⟩
  have hbc : G.Adj b c := by rw [← SimpleGraph.mem_edgeSet, ← he₂_eq]; exact e₂.2
  have hca : G.Adj c a := by rw [← SimpleGraph.mem_edgeSet, ← he₃_eq]; exact e₃.2
  refine ⟨a, b, c, hab, hbc, hca, Set.Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases hx1 : x = ⟨s(a, b), hab⟩; · exact Or.inl hx1
    by_cases hx2 : x = ⟨s(b, c), hbc⟩; · exact Or.inr (Or.inl hx2)
    by_cases hx3 : x = ⟨s(c, a), hca⟩; · exact Or.inr (Or.inr hx3)
    exfalso
    have hx2' : x ≠ e₂ := fun h ↦ hx2 (h.trans (Subtype.ext he₂_eq))
    have hx3' : x ≠ e₃ := fun h ↦ hx3 (h.trans (Subtype.ext he₃_eq))
    obtain ⟨-, u₁, hu1x, hu1⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp (hK hx he₁ hx1)
    obtain ⟨-, u₂, hu2x, hu2⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp (hK hx he₂ hx2')
    obtain ⟨-, u₃, hu3x, hu3⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp (hK hx he₃ hx3')
    rw [he₂_eq] at hu2; rw [he₃_eq] at hu3
    rcases Sym2.mem_iff.mp hu1 with rfl | rfl
    · rcases Sym2.mem_iff.mp hu2 with rfl | rfl
      · exact hx1 (Subtype.ext ((Sym2.mem_and_mem_iff hab.ne).mp ⟨hu1x, hu2x⟩))
      · exact hx3 (Subtype.ext ((Sym2.mem_and_mem_iff hca.ne).mp ⟨hu2x, hu1x⟩))
    · rcases Sym2.mem_iff.mp hu3 with rfl | rfl
      · exact hx2 (Subtype.ext ((Sym2.mem_and_mem_iff hbc.ne).mp ⟨hu1x, hu3x⟩))
      · exact hx1 (Subtype.ext ((Sym2.mem_and_mem_iff hab.ne).mp ⟨hu3x, hu1x⟩))
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact he₁
    · convert he₂ using 1; exact Subtype.ext he₂_eq.symm
    · convert he₃ using 1; exact Subtype.ext he₃_eq.symm

private lemma isClique_lineGraph_cases {V : Type u} [Nonempty V] (G : SimpleGraph V)
    {K : Set G.edgeSet} (hK : G.lineGraph.IsClique K) :
    (∃ v : V, K ⊆ G.incidentEdgeSet v) ∨
      ∃ (a b c : V) (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a),
        K = {⟨s(a, b), hab⟩, ⟨s(b, c), hbc⟩, ⟨s(c, a), hca⟩} := by
  by_cases hstar : ∃ v : V, K ⊆ G.incidentEdgeSet v
  · exact Or.inl hstar
  · refine Or.inr (isClique_triangle_case G hK hstar ?_)
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    obtain ⟨v₀⟩ := ‹Nonempty V›; exact hstar ⟨v₀, by simp [hemp]⟩

private noncomputable def fin4EquivOfFour {V : Type u} {x0 x1 x2 x3 : V}
    (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h03 : x0 ≠ x3)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3)
    (hall : ∀ x : V, x = x0 ∨ x = x1 ∨ x = x2 ∨ x = x3) : Fin 4 ≃ V :=
  Equiv.ofBijective ![x0, x1, x2, x3] ⟨fun i j h ↦ by
      fin_cases i <;> fin_cases j <;>
        (try rfl) <;>
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h <;>
        first
        | exact absurd h h01 | exact absurd h h02 | exact absurd h h03
        | exact absurd h h01.symm | exact absurd h h02.symm | exact absurd h h03.symm
        | exact absurd h h12 | exact absurd h h12.symm | exact absurd h h13
        | exact absurd h h13.symm | exact absurd h h23 | exact absurd h h23.symm,
    fun x ↦ by
      rcases hall x with rfl | rfl | rfl | rfl <;>
        first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩⟩

private lemma whitney_fin4_iso {V₁ : Type u} {V₂ : Type v}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    {x0 x1 x2 x3 : V₁} (e1 : Fin 4 ≃ V₁) (he1 : e1 = ![x0, x1, x2, x3])
    (hx01 : G₁.Adj x0 x1) (hx02 : G₁.Adj x0 x2) (hx03 : G₁.Adj x0 x3)
    {y0 y1 y2 y3 : V₂} (hy01 : y0 ≠ y1) (hy02 : y0 ≠ y2) (hy03 : y0 ≠ y3)
    (hy12 : y1 ≠ y2) (hy13 : y1 ≠ y3) (hy23 : y2 ≠ y3)
    (hyall : ∀ y : V₂, y = y0 ∨ y = y1 ∨ y = y2 ∨ y = y3)
    (ha01 : G₂.Adj y0 y1) (ha02 : G₂.Adj y0 y2) (ha03 : G₂.Adj y0 y3)
    (hb12 : G₂.Adj y1 y2 ↔ G₁.Adj x1 x2)
    (hb23 : G₂.Adj y2 y3 ↔ G₁.Adj x2 x3)
    (hb31 : G₂.Adj y3 y1 ↔ G₁.Adj x3 x1) : Nonempty (G₁ ≃g G₂) := by
  let e2 : Fin 4 ≃ V₂ := fin4EquivOfFour hy01 hy02 hy03 hy12 hy13 hy23 hyall
  refine ⟨⟨e1.symm.trans e2, fun {a₁ a₂} ↦ ?_⟩⟩
  obtain ⟨i, rfl⟩ := e1.surjective a₁; obtain ⟨j, rfl⟩ := e1.surjective a₂
  dsimp only [Equiv.trans_apply]; rw [e1.symm_apply_apply, e1.symm_apply_apply]
  change G₂.Adj (e2 i) (e2 j) ↔ G₁.Adj (e1 i) (e1 j)
  have h1 : ∀ k : Fin 4, e1 k = ![x0, x1, x2, x3] k := fun k ↦ congrFun he1 k
  have h2 : ∀ k : Fin 4, e2 k = ![y0, y1, y2, y3] k := fun _ ↦ rfl
  rw [h1 i, h1 j, h2 i, h2 j]
  fin_cases i <;> fin_cases j <;>
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  all_goals first
    | exact ⟨fun h ↦ (h.ne rfl).elim, fun h ↦ (h.ne rfl).elim⟩
    | exact ⟨fun _ ↦ hx01, fun _ ↦ ha01⟩ | exact ⟨fun _ ↦ hx01.symm, fun _ ↦ ha01.symm⟩
    | exact ⟨fun _ ↦ hx02, fun _ ↦ ha02⟩ | exact ⟨fun _ ↦ hx02.symm, fun _ ↦ ha02.symm⟩
    | exact ⟨fun _ ↦ hx03, fun _ ↦ ha03⟩ | exact ⟨fun _ ↦ hx03.symm, fun _ ↦ ha03.symm⟩
    | exact hb12 | exact (G₂.adj_comm _ _).trans (hb12.trans (G₁.adj_comm _ _))
    | exact hb23 | exact (G₂.adj_comm _ _).trans (hb23.trans (G₁.adj_comm _ _))
    | exact hb31 | exact (G₂.adj_comm _ _).trans (hb31.trans (G₁.adj_comm _ _))

private lemma whitney_star_to_triangle_fin4_cases {V₁ : Type u} {V₂ : Type v}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (φ : G₁.lineGraph ≃g G₂.lineGraph)
    {v u₁ u₂ u₃ : V₁} {a b c d : V₂}
    (hv_u1 : G₁.Adj v u₁) (hv_u2 : G₁.Adj v u₂) (hv_u3 : G₁.Adj v u₃)
    (hu12 : u₁ ≠ u₂) (hu23 : u₂ ≠ u₃) (hu31 : u₃ ≠ u₁)
    (hab : G₂.Adj a b) (hbc : G₂.Adj b c) (hca : G₂.Adj c a)
    (hda : d ≠ a) (hdb : d ≠ b) (hdc : d ≠ c)
    (hV1_all : ∀ x : V₁, x = v ∨ x = u₁ ∨ x = u₂ ∨ x = u₃)
    (hV2_all : ∀ y : V₂, y = d ∨ y = a ∨ y = b ∨ y = c)
    (h12_iff : G₁.Adj u₁ u₂ ↔ G₂.Adj b d)
    (h23_iff : G₁.Adj u₂ u₃ ↔ G₂.Adj c d)
    (h31_iff : G₁.Adj u₃ u₁ ↔ G₂.Adj a d) {e0 : G₁.edgeSet}
    (he0_cases : ((φ e0).1 = s(b, d) ∧ e0.1 = s(u₁, u₂)) ∨
      ((φ e0).1 = s(c, d) ∧ e0.1 = s(u₂, u₃)) ∨ ((φ e0).1 = s(a, d) ∧ e0.1 = s(u₃, u₁))) :
    Nonempty (G₁ ≃g G₂) := by
  let e1 : Fin 4 ≃ V₁ :=
    fin4EquivOfFour hv_u1.ne hv_u2.ne hv_u3.ne hu12 hu31.symm hu23 hV1_all
  have he1 : ⇑e1 = ![v, u₁, u₂, u₃] := funext fun i ↦ by fin_cases i <;> rfl
  have hV_bac : ∀ y : V₂, y = b ∨ y = a ∨ y = c ∨ y = d := fun y ↦ (hV2_all y).elim
    (fun h ↦ .inr (.inr (.inr h))) fun h ↦ h.elim (fun h ↦ .inr (.inl h)) fun h ↦
    h.elim .inl fun h ↦ .inr (.inr (.inl h))
  have hV_abc : ∀ y : V₂, y = a ∨ y = b ∨ y = c ∨ y = d := fun y ↦ (hV2_all y).elim
    (fun h ↦ .inr (.inr (.inr h))) fun h ↦ h.elim .inl fun h ↦
    h.elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr (.inl h))
  have hV_cbd : ∀ y : V₂, y = c ∨ y = b ∨ y = d ∨ y = a := fun y ↦ (hV2_all y).elim
    (fun h ↦ .inr (.inr (.inl h))) fun h ↦ h.elim (fun h ↦ .inr (.inr (.inr h))) fun h ↦
    h.elim (fun h ↦ .inr (.inl h)) .inl
  have hV_cdb : ∀ y : V₂, y = c ∨ y = d ∨ y = a ∨ y = b := fun y ↦ (hV2_all y).elim
    (fun h ↦ .inr (.inl h)) fun h ↦ h.elim (fun h ↦ .inr (.inr (.inl h))) fun h ↦
    h.elim (fun h ↦ .inr (.inr (.inr h))) .inl
  have hV_abd : ∀ y : V₂, y = a ∨ y = b ∨ y = d ∨ y = c := fun y ↦ (hV2_all y).elim
    (fun h ↦ .inr (.inr (.inl h))) fun h ↦ h.elim .inl fun h ↦
    h.elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr (.inr h))
  by_cases h12 : G₁.Adj u₁ u₂ <;> by_cases h23 : G₁.Adj u₂ u₃ <;> by_cases h31 : G₁.Adj u₃ u₁
  · exact whitney_fin4_iso G₁ G₂ e1 he1 hv_u1 hv_u2 hv_u3 hab.ne hca.ne.symm hda.symm hbc.ne
      hdb.symm hdc.symm hV_abc hab hca.symm (h31_iff.mp h31) ⟨fun _ ↦ h12, fun _ ↦ hbc⟩
      ⟨fun _ ↦ h23, fun _ ↦ h23_iff.mp h23⟩ ⟨fun _ ↦ h31, fun _ ↦ (h12_iff.mp h12).symm⟩
  · exact whitney_fin4_iso G₁ G₂ e1 he1 hv_u1 hv_u2 hv_u3 hab.ne.symm hbc.ne hdb.symm hca.ne.symm
      hda.symm hdc.symm hV_bac hab.symm hbc (h12_iff.mp h12) ⟨fun _ ↦ h12, fun _ ↦ hca.symm⟩
      ⟨fun _ ↦ h23, fun _ ↦ h23_iff.mp h23⟩
      ⟨fun h ↦ (h31 (h31_iff.mpr h.symm)).elim, fun h ↦ (h31 h).elim⟩
  · exact whitney_fin4_iso G₁ G₂ e1 he1 hv_u1 hv_u2 hv_u3 hab.ne hca.ne.symm hda.symm hbc.ne
      hdb.symm hdc.symm hV_abc hab hca.symm (h31_iff.mp h31) ⟨fun _ ↦ h12, fun _ ↦ hbc⟩
      ⟨fun h ↦ (h23 (h23_iff.mpr h)).elim, fun h ↦ (h23 h).elim⟩
      ⟨fun _ ↦ h31, fun _ ↦ (h12_iff.mp h12).symm⟩
  · exact whitney_fin4_iso G₁ G₂ e1 he1 hv_u1 hv_u2 hv_u3 hab.ne.symm hbc.ne hdb.symm hca.ne.symm
      hda.symm hdc.symm hV_bac hab.symm hbc (h12_iff.mp h12) ⟨fun _ ↦ h12, fun _ ↦ hca.symm⟩
      ⟨fun h ↦ (h23 (h23_iff.mpr h)).elim, fun h ↦ (h23 h).elim⟩
      ⟨fun h ↦ (h31 (h31_iff.mpr h.symm)).elim, fun h ↦ (h31 h).elim⟩
  · exact whitney_fin4_iso G₁ G₂ e1 he1 hv_u1 hv_u2 hv_u3 hbc.ne.symm hdc.symm hca.ne hdb.symm
      hab.ne.symm hda hV_cbd hbc.symm (h23_iff.mp h23) hca
      ⟨fun h ↦ (h12 (h12_iff.mpr h)).elim, fun h ↦ (h12 h).elim⟩
      ⟨fun _ ↦ h23, fun _ ↦ (h31_iff.mp h31).symm⟩ ⟨fun _ ↦ h31, fun _ ↦ hab⟩
  · exact whitney_fin4_iso G₁ G₂ e1 he1 hv_u1 hv_u2 hv_u3 hdc.symm hca.ne hbc.ne.symm hda hdb
      hab.ne hV_cdb (h23_iff.mp h23) hca hbc.symm
      ⟨fun h ↦ (h31 (h31_iff.mpr h.symm)).elim, fun h ↦ (h12 h).elim⟩
      ⟨fun _ ↦ h23, fun _ ↦ hab⟩ ⟨fun h ↦ (h12 (h12_iff.mpr h)).elim, fun h ↦ (h31 h).elim⟩
  · exact whitney_fin4_iso G₁ G₂ e1 he1 hv_u1 hv_u2 hv_u3 hab.ne hda.symm hca.ne.symm hdb.symm
      hbc.ne hdc hV_abd hab (h31_iff.mp h31) hca.symm
      ⟨fun h ↦ (h12 (h12_iff.mpr h)).elim, fun h ↦ (h12 h).elim⟩
      ⟨fun h ↦ (h23 (h23_iff.mpr h.symm)).elim, fun h ↦ (h23 h).elim⟩
      ⟨fun _ ↦ h31, fun _ ↦ hbc.symm⟩
  · exfalso
    rcases he0_cases with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · exact h12 (by rw [← SimpleGraph.mem_edgeSet, ← h]; exact e0.2)
    · exact h23 (by rw [← SimpleGraph.mem_edgeSet, ← h]; exact e0.2)
    · exact h31 (by rw [← SimpleGraph.mem_edgeSet, ← h]; exact e0.2)

private lemma whitney_star_to_triangle_iso {V₁ : Type u} {V₂ : Type v} [Fintype V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj]
    (hconn₁ : G₁.Connected) (hconn₂ : G₂.Connected)
    (h4 : 4 ≤ G₁.edgeFinset.card) (φ : G₁.lineGraph ≃g G₂.lineGraph)
    {v : V₁} {a b c : V₂} (hab : G₂.Adj a b) (hbc : G₂.Adj b c) (hca : G₂.Adj c a)
    (himg : φ '' G₁.incidentEdgeSet v = {⟨s(a, b), hab⟩, ⟨s(b, c), hbc⟩, ⟨s(c, a), hca⟩}) :
    Nonempty (G₁ ≃g G₂) := by
  classical
  let e_ab : G₂.edgeSet := ⟨s(a, b), hab⟩; let e_bc : G₂.edgeSet := ⟨s(b, c), hbc⟩
  let e_ca : G₂.edgeSet := ⟨s(c, a), hca⟩
  let f₁ : G₁.edgeSet := φ.symm e_ab; let f₂ : G₁.edgeSet := φ.symm e_bc
  let f₃ : G₁.edgeSet := φ.symm e_ca
  have htri_ne : ∀ {x y z : V₂} (hxy : G₂.Adj x y) (_ : G₂.Adj y z) (hzx : G₂.Adj z x),
      (⟨s(x, y), hxy⟩ : G₂.edgeSet) ≠ ⟨s(y, z), ‹_›⟩ := fun hxy _ hzx h ↦ by
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨rfl, _⟩ | ⟨h1, _⟩
    · exact hxy.ne rfl
    · exact hzx.ne h1.symm
  have he_ab_bc : e_ab ≠ e_bc := htri_ne hab hbc hca
  have he_bc_ca : e_bc ≠ e_ca := htri_ne hbc hca hab
  have he_ca_ab : e_ca ≠ e_ab := htri_ne hca hab hbc
  have hstar_eq : G₁.incidentEdgeSet v = {f₁, f₂, f₃} := by
    ext e
    have h1 : e ∈ G₁.incidentEdgeSet v ↔ φ e ∈ φ '' G₁.incidentEdgeSet v :=
      ⟨fun he ↦ ⟨e, he, rfl⟩, fun ⟨e', he', h⟩ ↦ φ.injective h ▸ he'⟩
    rw [h1, himg]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, f₁, f₂, f₃, e_ab, e_bc, e_ca]
    exact ⟨fun h ↦ by rcases h with h | h | h <;> simp [(φ.eq_symm_apply).mpr h],
      fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩
  have hv_f1 : v ∈ (f₁.1 : Sym2 V₁) := by change f₁ ∈ G₁.incidentEdgeSet v; rw [hstar_eq]; simp
  have hv_f2 : v ∈ (f₂.1 : Sym2 V₁) := by change f₂ ∈ G₁.incidentEdgeSet v; rw [hstar_eq]; simp
  have hv_f3 : v ∈ (f₃.1 : Sym2 V₁) := by change f₃ ∈ G₁.incidentEdgeSet v; rw [hstar_eq]; simp
  let u₁ : V₁ := Sym2.Mem.other hv_f1; let u₂ : V₁ := Sym2.Mem.other hv_f2
  let u₃ : V₁ := Sym2.Mem.other hv_f3
  have hf1_eq : f₁.1 = s(v, u₁) := (Sym2.other_spec hv_f1).symm
  have hf2_eq : f₂.1 = s(v, u₂) := (Sym2.other_spec hv_f2).symm
  have hf3_eq : f₃.1 = s(v, u₃) := (Sym2.other_spec hv_f3).symm
  have hv_u1 : G₁.Adj v u₁ := by rw [← SimpleGraph.mem_edgeSet, ← hf1_eq]; exact f₁.2
  have hv_u2 : G₁.Adj v u₂ := by rw [← SimpleGraph.mem_edgeSet, ← hf2_eq]; exact f₂.2
  have hv_u3 : G₁.Adj v u₃ := by rw [← SimpleGraph.mem_edgeSet, ← hf3_eq]; exact f₃.2
  have hu12 : u₁ ≠ u₂ := fun h ↦
    he_ab_bc (φ.symm.injective (Subtype.ext (by rw [hf1_eq, hf2_eq, h])))
  have hu23 : u₂ ≠ u₃ := fun h ↦
    he_bc_ca (φ.symm.injective (Subtype.ext (by rw [hf2_eq, hf3_eq, h])))
  have hu31 : u₃ ≠ u₁ := fun h ↦
    he_ca_ab (φ.symm.injective (Subtype.ext (by rw [hf3_eq, hf1_eq, h])))
  have hedge_out_V1 : ∀ e : G₁.edgeSet, e ∉ G₁.incidentEdgeSet v →
      (∃ f ∈ G₁.incidentEdgeSet v, G₁.lineGraph.Adj e f) →
      e.1 = s(u₁, u₂) ∨ e.1 = s(u₂, u₃) ∨ e.1 = s(u₃, u₁) := by
    intro e he_not ⟨f, hf_in, hadj⟩
    have hφe_not : φ e ∉ ({e_ab, e_bc, e_ca} : Set G₂.edgeSet) := fun hm ↦ by
      rw [← himg] at hm; obtain ⟨e', he', heq⟩ := hm; exact he_not (φ.injective heq ▸ he')
    have hφf_in : φ f ∈ ({e_ab, e_bc, e_ca} : Set G₂.edgeSet) := by
      rw [← himg]; exact ⟨f, hf_in, rfl⟩
    obtain ⟨-, z, hz1, hz2⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp (φ.map_adj_iff.mpr hadj)
    have hz_abc : z = a ∨ z = b ∨ z = c := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hφf_in
      rcases hφf_in with h | h | h <;> rw [h] at hz2 <;>
        rcases Sym2.mem_iff.mp hz2 with rfl | rfl <;> tauto
    have mk_adj : ∀ {ex : G₂.edgeSet} {x₁ x₂ : V₂}, ex ∈ ({e_ab, e_bc, e_ca} : Set G₂.edgeSet) →
        ex.1 = s(x₁, x₂) → z ∈ s(x₁, x₂) → G₁.lineGraph.Adj e (φ.symm ex) := by
      intro ex x₁ x₂ hx hxs hzx
      have h2 : G₂.lineGraph.Adj (φ e) ex :=
        SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨fun h ↦ hφe_not (h ▸ hx), z, hz1, hxs ▸ hzx⟩
      have h1 := φ.symm.map_adj_iff.mpr h2
      rwa [φ.symm_apply_apply] at h1
    have get_u : ∀ {fi : G₁.edgeSet} {ui : V₁}, fi.1 = s(v, ui) → G₁.lineGraph.Adj e fi →
        ui ∈ (e.1 : Sym2 V₁) := fun hfi ha ↦ by
      obtain ⟨-, x, hxe, hxf⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp ha; rw [hfi] at hxf
      exact (Sym2.mem_iff.mp hxf).elim (fun h ↦ (he_not (h ▸ hxe)).elim) (fun h ↦ h ▸ hxe)
    rcases hz_abc with rfl | rfl | rfl
    · exact Or.inr (Or.inr ((Sym2.mem_and_mem_iff hu31).mp
        ⟨get_u hf3_eq (mk_adj (by simp) rfl (Sym2.mem_mk_right c z)),
         get_u hf1_eq (mk_adj (by simp) rfl (Sym2.mem_mk_left z b))⟩))
    · exact Or.inl ((Sym2.mem_and_mem_iff hu12).mp
        ⟨get_u hf1_eq (mk_adj (by simp) rfl (Sym2.mem_mk_right a z)),
         get_u hf2_eq (mk_adj (by simp) rfl (Sym2.mem_mk_left z c))⟩)
    · exact Or.inr (Or.inl ((Sym2.mem_and_mem_iff hu23).mp
        ⟨get_u hf2_eq (mk_adj (by simp) rfl (Sym2.mem_mk_right b z)),
         get_u hf3_eq (mk_adj (by simp) rfl (Sym2.mem_mk_left z a))⟩))
  have hS1_closed : ∀ x y : V₁, (x = v ∨ x = u₁ ∨ x = u₂ ∨ x = u₃) → G₁.Adj x y →
      y = v ∨ y = u₁ ∨ y = u₂ ∨ y = u₃ := by
    intro x y hx hxy
    by_cases hyv : y = v; · exact Or.inl hyv
    have hstep : ∀ (x' : V₁) (hx'v : x' ≠ v) (hxy' : G₁.Adj x' y) {fi : G₁.edgeSet},
        fi ∈ G₁.incidentEdgeSet v → x' ∈ (fi.1 : Sym2 V₁) → y = u₁ ∨ y = u₂ ∨ y = u₃ := by
      intro x' hx'v hxy' fi hfi hxi
      have he_not : (⟨s(x', y), hxy'⟩ : G₁.edgeSet) ∉ G₁.incidentEdgeSet v := by
        change v ∉ s(x', y); simp [Sym2.mem_iff, hx'v.symm, Ne.symm hyv]
      have ha : G₁.lineGraph.Adj ⟨s(x', y), hxy'⟩ fi := SimpleGraph.lineGraph_adj_iff_exists.mpr
        ⟨fun h ↦ he_not (h ▸ hfi), x', Sym2.mem_mk_left x' y, hxi⟩
      rcases hedge_out_V1 ⟨s(x', y), hxy'⟩ he_not ⟨fi, hfi, ha⟩ with h | h | h <;>
        have hy : y ∈ (⟨s(x', y), hxy'⟩ : G₁.edgeSet).1 := Sym2.mem_mk_right x' y <;>
        rw [h, Sym2.mem_iff] at hy <;> tauto
    rcases hx with rfl | rfl | rfl | rfl
    · have hmem : (⟨s(x, y), hxy⟩ : G₁.edgeSet) ∈ G₁.incidentEdgeSet x := Sym2.mem_mk_left x y
      rw [hstar_eq] at hmem
      rcases hmem with h | h | h
      · exact Or.inr (Or.inl (Sym2.congr_right.mp ((congrArg Subtype.val h).trans hf1_eq)))
      · exact Or.inr (Or.inr (Or.inl
          (Sym2.congr_right.mp ((congrArg Subtype.val h).trans hf2_eq))))
      · exact Or.inr (Or.inr (Or.inr
          (Sym2.congr_right.mp ((congrArg Subtype.val h).trans hf3_eq))))
    · exact Or.inr (hstep _ hv_u1.ne.symm hxy (by rw [hstar_eq]; simp)
        (hf1_eq ▸ Sym2.mem_mk_right v u₁))
    · exact Or.inr (hstep _ hv_u2.ne.symm hxy (by rw [hstar_eq]; simp)
        (hf2_eq ▸ Sym2.mem_mk_right v u₂))
    · exact Or.inr (hstep _ hv_u3.ne.symm hxy (by rw [hstar_eq]; simp)
        (hf3_eq ▸ Sym2.mem_mk_right v u₃))
  have hV1_all : ∀ x : V₁, x = v ∨ x = u₁ ∨ x = u₂ ∨ x = u₃ := fun x ↦ by
    obtain ⟨p⟩ := hconn₁ v x
    suffices ∀ {y z : V₁} (q : G₁.Walk y z),
        (y = v ∨ y = u₁ ∨ y = u₂ ∨ y = u₃) → (z = v ∨ z = u₁ ∨ z = u₂ ∨ z = u₃) from
      this p (Or.inl rfl)
    intro y z q; induction q with
    | nil => exact id
    | @cons y₁ y₂ _ hy₁₂ _ ih => exact fun hy₁ ↦ ih (hS1_closed y₁ y₂ hy₁ hy₁₂)
  have hE1_exists : ∃ e : G₁.edgeSet, e ∉ G₁.incidentEdgeSet v := by
    by_contra hsub; push Not at hsub
    have hfin : G₁.incidentEdgeSetFinset v = {f₁, f₂, f₃} :=
      Finset.coe_injective (by rw [G₁.coe_incidentEdgeSetFinset, hstar_eq]; simp)
    have huniv : G₁.incidentEdgeSetFinset v = Finset.univ := by
      ext e; simp only [SimpleGraph.mem_incidentEdgeSetFinset_iff, Finset.mem_univ, iff_true]
      exact hsub e
    have hle3 : ({f₁, f₂, f₃} : Finset G₁.edgeSet).card ≤ 3 := (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
    have hcard : G₁.edgeFinset.card ≤ 3 := by
      rw [SimpleGraph.edgeFinset_card, ← Finset.card_univ, ← huniv, hfin]; exact hle3
    omega
  have hE2_classify : ∀ e : G₂.edgeSet, e ∉ ({e_ab, e_bc, e_ca} : Set G₂.edgeSet) →
      ∃ d : V₂, d ≠ a ∧ d ≠ b ∧ d ≠ c ∧
        ((e.1 = s(b, d) ∧ (φ.symm e).1 = s(u₁, u₂)) ∨
         (e.1 = s(c, d) ∧ (φ.symm e).1 = s(u₂, u₃)) ∨
         (e.1 = s(a, d) ∧ (φ.symm e).1 = s(u₃, u₁))) := by
    intro e he_not
    have he1_not : φ.symm e ∉ G₁.incidentEdgeSet v := fun hm ↦
      he_not (by rw [← himg]; exact ⟨φ.symm e, hm, φ.apply_symm_apply e⟩)
    have hV1_e :
        (φ.symm e).1 = s(u₁, u₂) ∨ (φ.symm e).1 = s(u₂, u₃) ∨ (φ.symm e).1 = s(u₃, u₁) := by
      rcases hfe : φ.symm e with ⟨s, hs⟩; rw [hfe] at he1_not
      induction s using Sym2.ind with | _ x y =>
        change s(x, y) = s(u₁, u₂) ∨ s(x, y) = s(u₂, u₃) ∨ s(x, y) = s(u₃, u₁)
        have hxy : G₁.Adj x y := hs
        have hvx : x ≠ v := fun h ↦ he1_not (by change v ∈ s(x, y); simp [h])
        have hvy : y ≠ v := fun h ↦ he1_not (by change v ∈ s(x, y); simp [h])
        rcases hV1_all x with rfl | rfl | rfl | rfl <;>
        rcases hV1_all y with rfl | rfl | rfl | rfl <;>
          first | exact (hvx rfl).elim | exact (hvy rfl).elim | exact (hxy.ne rfl).elim
                | exact Or.inl rfl | exact Or.inl Sym2.eq_swap
                | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inl Sym2.eq_swap)
                | exact Or.inr (Or.inr rfl) | exact Or.inr (Or.inr Sym2.eq_swap)
    have hstep : ∀ {p q r : V₂} {epq eqr erp : G₂.edgeSet} {ui uj uk : V₁} {fi fj fk : G₁.edgeSet},
        epq.1 = s(p, q) → eqr.1 = s(q, r) → erp.1 = s(r, p) →
        e ≠ epq → e ≠ eqr → e ≠ erp → fi = φ.symm epq → fj = φ.symm eqr → fk = φ.symm erp →
        fi.1 = s(v, ui) → fj.1 = s(v, uj) → fk.1 = s(v, uk) →
        G₁.Adj v ui → G₁.Adj v uj → ui ≠ uk → uj ≠ uk →
        (φ.symm e).1 = s(ui, uj) → ∃ d : V₂, d ≠ p ∧ d ≠ q ∧ d ≠ r ∧ e.1 = s(q, d) := by
      intro p q r epq eqr erp ui uj uk fi fj fk hpq _ hrp hne1 _ hne3
        hfi _ hfk hfi' _ hfk' hvi hvj hi_k hj_k h12
      have ha1 : G₂.lineGraph.Adj e epq := φ.symm.map_adj_iff.mp (by
        have hne1' : φ.symm e ≠ fi := hfi ▸ φ.symm.injective.ne hne1
        rw [← hfi]; exact SimpleGraph.lineGraph_adj_iff_exists.mpr
          ⟨hne1', ui, h12 ▸ Sym2.mem_mk_left ui uj, hfi' ▸ Sym2.mem_mk_right v ui⟩)
      have hna3 : ¬ G₂.lineGraph.Adj e erp := fun ha3 ↦ by
        have h13 := φ.symm.map_adj_iff.mpr ha3; rw [← hfk] at h13
        obtain ⟨-, z, hz1, hz3⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp h13
        rw [h12] at hz1; rw [hfk'] at hz3
        rcases Sym2.mem_iff.mp hz1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hz3 with h | h <;>
          first | exact hvi.ne h.symm | exact hi_k h | exact hvj.ne h.symm | exact hj_k h
      have hp_not : p ∉ (e.1 : Sym2 V₂) := fun hpe ↦ hna3 (SimpleGraph.lineGraph_adj_iff_exists.mpr
        ⟨hne3, p, hpe, hrp ▸ Sym2.mem_mk_right r p⟩)
      have hr_not : r ∉ (e.1 : Sym2 V₂) := fun hre ↦ hna3 (SimpleGraph.lineGraph_adj_iff_exists.mpr
        ⟨hne3, r, hre, hrp ▸ Sym2.mem_mk_left r p⟩)
      obtain ⟨-, x, hxe, hx1⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp ha1; rw [hpq] at hx1
      have hqe : q ∈ (e.1 : Sym2 V₂) :=
        (Sym2.mem_iff.mp hx1).elim (fun h ↦ (hp_not (h ▸ hxe)).elim) (fun h ↦ h ▸ hxe)
      let d := Sym2.Mem.other hqe; have hed : e.1 = s(q, d) := (Sym2.other_spec hqe).symm
      have hqd : G₂.Adj q d := by rw [← SimpleGraph.mem_edgeSet, ← hed]; exact e.2
      exact ⟨d, fun h ↦ hp_not (hed ▸ h ▸ Sym2.mem_mk_right q d), hqd.ne.symm,
        fun h ↦ hr_not (hed ▸ h ▸ Sym2.mem_mk_right q d), hed⟩
    have hne_ab : e ≠ e_ab := fun h ↦ he_not (by simp [h])
    have hne_bc : e ≠ e_bc := fun h ↦ he_not (by simp [h])
    have hne_ca : e ≠ e_ca := fun h ↦ he_not (by simp [h])
    rcases hV1_e with h12 | h23 | h31
    · obtain ⟨d, hda, hdb, hdc, hed⟩ := hstep (p := a) (q := b) (r := c) rfl rfl rfl
        hne_ab hne_bc hne_ca rfl rfl rfl hf1_eq hf2_eq hf3_eq hv_u1 hv_u2 hu31.symm hu23 h12
      exact ⟨d, hda, hdb, hdc, Or.inl ⟨hed, h12⟩⟩
    · obtain ⟨d, hdb, hdc, hda, hed⟩ := hstep (p := b) (q := c) (r := a) rfl rfl rfl
        hne_bc hne_ca hne_ab rfl rfl rfl hf2_eq hf3_eq hf1_eq hv_u2 hv_u3 hu12.symm hu31 h23
      exact ⟨d, hda, hdb, hdc, Or.inr (Or.inl ⟨hed, h23⟩)⟩
    · obtain ⟨d, hdc, hda, hdb, hed⟩ := hstep (p := c) (q := a) (r := b) rfl rfl rfl
        hne_ca hne_ab hne_bc rfl rfl rfl hf3_eq hf1_eq hf2_eq hv_u3 hv_u1 hu23.symm hu12 h31
      exact ⟨d, hda, hdb, hdc, Or.inr (Or.inr ⟨hed, h31⟩)⟩
  obtain ⟨e0, he0_not⟩ := hE1_exists
  have hφe0_not : φ e0 ∉ ({e_ab, e_bc, e_ca} : Set G₂.edgeSet) := fun hm ↦ by
    rw [← himg] at hm; obtain ⟨e', he', heq⟩ := hm; exact he0_not (φ.injective heq ▸ he')
  obtain ⟨d, hda, hdb, hdc, he0_cases⟩ := hE2_classify (φ e0) hφe0_not
  have hd_unique : ∀ e : G₂.edgeSet, e ∉ ({e_ab, e_bc, e_ca} : Set G₂.edgeSet) →
      (e.1 = s(b, d) ∧ (φ.symm e).1 = s(u₁, u₂)) ∨
      (e.1 = s(c, d) ∧ (φ.symm e).1 = s(u₂, u₃)) ∨
      (e.1 = s(a, d) ∧ (φ.symm e).1 = s(u₃, u₁)) := by
    intro e he_not
    by_cases heq : e = φ e0; · subst heq; exact he0_cases
    obtain ⟨d', hd'a, hd'b, hd'c, he_cases⟩ := hE2_classify e he_not
    have hne1 : φ.symm e ≠ φ.symm (φ e0) := φ.symm.injective.ne heq
    have hadj1 : G₁.lineGraph.Adj (φ.symm e) (φ.symm (φ e0)) := by
      rw [φ.symm_apply_apply]
      have hne1' : φ.symm e ≠ e0 := by simpa [φ.symm_apply_apply] using hne1
      rcases he_cases with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ <;>
      rcases he0_cases with ⟨_, h0⟩ | ⟨_, h0⟩ | ⟨_, h0⟩ <;> rw [φ.symm_apply_apply] at h0
      · exact (hne1' (Subtype.ext (h1.trans h0.symm))).elim
      · exact SimpleGraph.lineGraph_adj_iff_exists.mpr
          ⟨hne1', u₂, h1 ▸ Sym2.mem_mk_right _ _, h0 ▸ Sym2.mem_mk_left _ _⟩
      · exact SimpleGraph.lineGraph_adj_iff_exists.mpr
          ⟨hne1', u₁, h1 ▸ Sym2.mem_mk_left _ _, h0 ▸ Sym2.mem_mk_right _ _⟩
      · exact SimpleGraph.lineGraph_adj_iff_exists.mpr
          ⟨hne1', u₂, h1 ▸ Sym2.mem_mk_left _ _, h0 ▸ Sym2.mem_mk_right _ _⟩
      · exact (hne1' (Subtype.ext (h1.trans h0.symm))).elim
      · exact SimpleGraph.lineGraph_adj_iff_exists.mpr
          ⟨hne1', u₃, h1 ▸ Sym2.mem_mk_right _ _, h0 ▸ Sym2.mem_mk_left _ _⟩
      · exact SimpleGraph.lineGraph_adj_iff_exists.mpr
          ⟨hne1', u₁, h1 ▸ Sym2.mem_mk_right _ _, h0 ▸ Sym2.mem_mk_left _ _⟩
      · exact SimpleGraph.lineGraph_adj_iff_exists.mpr
          ⟨hne1', u₃, h1 ▸ Sym2.mem_mk_left _ _, h0 ▸ Sym2.mem_mk_right _ _⟩
      · exact (hne1' (Subtype.ext (h1.trans h0.symm))).elim
    obtain ⟨-, w, hw1, hw0⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp (φ.symm.map_adj_iff.mp hadj1)
    have hdd' : d' = d := by
      rcases he_cases with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
      rcases he0_cases with ⟨h0, h0'⟩ | ⟨h0, h0'⟩ | ⟨h0, h0'⟩
      all_goals first
        | exact (heq (φ.symm.injective (Subtype.ext (h1'.trans h0'.symm)))).elim
        | (rw [h1] at hw1; rw [h0] at hw0;
           rcases Sym2.mem_iff.mp hw1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hw0 with h | h <;>
           first | exact h | exact (hab.ne h).elim | exact (hab.ne h.symm).elim
                 | exact (hbc.ne h).elim | exact (hbc.ne h.symm).elim
                 | exact (hca.ne h).elim | exact (hca.ne h.symm).elim
                 | exact (hda h.symm).elim | exact (hdb h.symm).elim | exact (hdc h.symm).elim
                 | exact (hd'a h).elim | exact (hd'b h).elim | exact (hd'c h).elim)
    rwa [hdd'] at he_cases
  have hS2_closed : ∀ y₁ y₂ : V₂, (y₁ = d ∨ y₁ = a ∨ y₁ = b ∨ y₁ = c) → G₂.Adj y₁ y₂ →
      y₂ = d ∨ y₂ = a ∨ y₂ = b ∨ y₂ = c := fun y₁ y₂ _ hy₁₂ ↦ by
    have hz : y₂ ∈ s(y₁, y₂) := Sym2.mem_mk_right y₁ y₂
    by_cases htri : (⟨s(y₁, y₂), hy₁₂⟩ : G₂.edgeSet) ∈ ({e_ab, e_bc, e_ca} : Set G₂.edgeSet)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff] at htri
      rcases htri with h | h | h <;>
        (have h' : s(y₁, y₂) = _ := h; rw [h', Sym2.mem_iff] at hz;
         rcases hz with rfl | rfl <;> simp)
    · rcases hd_unique ⟨s(y₁, y₂), hy₁₂⟩ htri with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
        (have h' : s(y₁, y₂) = _ := h; rw [h', Sym2.mem_iff] at hz;
         rcases hz with rfl | rfl <;> simp)
  have hV2_all : ∀ x : V₂, x = d ∨ x = a ∨ x = b ∨ x = c := fun x ↦ by
    obtain ⟨p⟩ := hconn₂ a x
    suffices ∀ {y z : V₂} (q : G₂.Walk y z),
        (y = d ∨ y = a ∨ y = b ∨ y = c) → (z = d ∨ z = a ∨ z = b ∨ z = c) from
      this p (Or.inr (Or.inl rfl))
    intro y z q; induction q with
    | nil => exact id
    | @cons y₁ y₂ _ hy₁₂ _ ih => exact fun hy₁ ↦ ih (hS2_closed y₁ y₂ hy₁ hy₁₂)
  have hout_iff : ∀ {x y : V₁} {z : V₂}, x ≠ v → y ≠ v →
      (∀ e : G₂.edgeSet, (e.1 = s(b, d) ∧ (φ.symm e).1 = s(u₁, u₂)) ∨
        (e.1 = s(c, d) ∧ (φ.symm e).1 = s(u₂, u₃)) ∨
        (e.1 = s(a, d) ∧ (φ.symm e).1 = s(u₃, u₁)) →
        (e.1 = s(z, d) ↔ (φ.symm e).1 = s(x, y))) → (G₁.Adj x y ↔ G₂.Adj z d) := by
    intro x y z hxv hyv hmatch; refine ⟨fun hadj ↦ ?_, fun hadj ↦ ?_⟩
    · have hnot : (⟨s(x, y), hadj⟩ : G₁.edgeSet) ∉ G₁.incidentEdgeSet v := by
        change v ∉ s(x, y); simp [Sym2.mem_iff, hxv.symm, hyv.symm]
      have hφ_not : φ ⟨s(x, y), hadj⟩ ∉ ({e_ab, e_bc, e_ca} : Set G₂.edgeSet) := fun hm ↦ by
        rw [← himg] at hm; obtain ⟨e', he', heq⟩ := hm; exact hnot (φ.injective heq ▸ he')
      have heq := (hmatch _ (hd_unique _ hφ_not)).mpr (by rw [φ.symm_apply_apply])
      rw [← SimpleGraph.mem_edgeSet, ← heq]; exact (φ ⟨s(x, y), hadj⟩).2
    · have hnot : (⟨s(z, d), hadj⟩ : G₂.edgeSet) ∉ ({e_ab, e_bc, e_ca} : Set G₂.edgeSet) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff, not_or]
        dsimp only [e_ab, e_bc, e_ca]; have hz : d ∈ s(z, d) := Sym2.mem_mk_right z d
        refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
          (rw [h, Sym2.mem_iff] at hz; rcases hz with h' | h' <;>
            first | exact hda h' | exact hdb h' | exact hdc h')
      have heq := (hmatch _ (hd_unique ⟨s(z, d), hadj⟩ hnot)).mp rfl
      rw [← SimpleGraph.mem_edgeSet, ← heq]; exact (φ.symm ⟨s(z, d), hadj⟩).2
  have h12_iff : G₁.Adj u₁ u₂ ↔ G₂.Adj b d := hout_iff hv_u1.ne.symm hv_u2.ne.symm fun e h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, Sym2.eq_iff, Sym2.eq_iff] <;>
      simp [hab.ne, hbc.ne.symm, hdb, hdb.symm, hu12, hu12.symm, hu23.symm, hu31]
  have h23_iff : G₁.Adj u₂ u₃ ↔ G₂.Adj c d := hout_iff hv_u2.ne.symm hv_u3.ne.symm fun e h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, Sym2.eq_iff, Sym2.eq_iff] <;>
      simp [hbc.ne, hca.ne.symm, hdc, hdc.symm, hu12, hu23, hu23.symm, hu31.symm]
  have h31_iff : G₁.Adj u₃ u₁ ↔ G₂.Adj a d := hout_iff hv_u3.ne.symm hv_u1.ne.symm fun e h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, Sym2.eq_iff, Sym2.eq_iff] <;>
      simp [hab.ne.symm, hca.ne, hda, hda.symm, hu12.symm, hu23, hu31, hu31.symm]
  have he0' : ((φ e0).1 = s(b, d) ∧ e0.1 = s(u₁, u₂)) ∨
      ((φ e0).1 = s(c, d) ∧ e0.1 = s(u₂, u₃)) ∨ ((φ e0).1 = s(a, d) ∧ e0.1 = s(u₃, u₁)) := by
    simpa [φ.symm_apply_apply] using he0_cases
  exact whitney_star_to_triangle_fin4_cases G₁ G₂ φ hv_u1 hv_u2 hv_u3 hu12 hu23 hu31
    hab hbc hca hda hdb hdc hV1_all hV2_all h12_iff h23_iff h31_iff he0'

private lemma whitney_degree_one_nbr_ge_two {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) (h4 : 4 ≤ G.edgeFinset.card)
    {u v : V} (hu : G.degree u = 1) (huv : G.Adj u v) : 2 ≤ G.degree v := by
  classical
  have hpos : 1 ≤ G.degree v := one_le_degree_of_adj G huv.symm
  by_contra hlt; have hv1 : G.degree v = 1 := by omega
  have hsub : G.edgeFinset ⊆ {s(u, v)} := fun e he ↦ by
    induction e using Sym2.ind with | _ x y =>
      rw [SimpleGraph.mem_edgeFinset] at he
      have hx : x = u ∨ x = v := by
        obtain ⟨p⟩ := hconn u x
        suffices ∀ {a b : V} (q : G.Walk a b), (a = u ∨ a = v) → (b = u ∨ b = v) from
          this p (Or.inl rfl)
        intro a b q; induction q with
        | nil => exact id
        | @cons a₁ a₂ _ ha₁₂ _ ih =>
          rintro (rfl | rfl)
          · obtain ⟨_, -, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hu
            exact ih (Or.inr ((huniq a₂ ha₁₂).trans (huniq v huv).symm))
          · obtain ⟨_, -, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv1
            exact ih (Or.inl ((huniq a₂ ha₁₂).trans (huniq u huv.symm).symm))
      rcases hx with rfl | rfl
      · obtain ⟨_, -, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hu
        simp [(huniq y he).trans (huniq v huv).symm]
      · obtain ⟨_, -, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv1
        simp [(huniq y he).trans (huniq u huv.symm).symm, Sym2.eq_swap]
  have hcard1 : G.edgeFinset.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
  omega

private lemma whitney_degree_ge_one {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) (h4 : 4 ≤ G.edgeFinset.card) (v : V) :
    1 ≤ G.degree v := by
  have hnt : Nontrivial V := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    have h0 : G.edgeFinset.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro e he
      induction e using Sym2.ind with | _ x y =>
        rw [SimpleGraph.mem_edgeFinset] at he; exact he.ne (Subsingleton.elim x y)
    omega
  obtain ⟨w, hw⟩ := exists_ne v; obtain ⟨p⟩ := hconn v w
  cases p with
  | nil => exact (hw rfl).elim
  | @cons _ u _ hvu _ => exact one_le_degree_of_adj G hvu

private lemma whitney_star_map_unique {V₁ : Type u} {V₂ : Type v} [Fintype V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj]
    (φ : G₁.lineGraph ≃g G₂.lineGraph)
    (hstar : ∀ v : V₁, 2 ≤ G₁.degree v → ∃ w : V₂, φ '' G₁.incidentEdgeSet v ⊆ G₂.incidentEdgeSet w)
    (v : V₁) (hv : 2 ≤ G₁.degree v) :
    ∃! w : V₂, φ '' G₁.incidentEdgeSet v ⊆ G₂.incidentEdgeSet w := by
  classical
  obtain ⟨w, hw⟩ := hstar v hv; refine ⟨w, hw, fun w' hw' ↦ ?_⟩; by_contra hne
  have h2 : 1 < (G₁.incidentEdgeSetFinset v).card := by
    rw [G₁.card_incidentEdgeSetFinset_eq_degree v]; omega
  obtain ⟨e₁, he1, e₂, he2, he12⟩ := Finset.one_lt_card.mp h2
  exact he12 (φ.injective (G₂.subsingleton_inter_incidentEdgeSet (Ne.symm hne)
    ⟨hw ⟨e₁, by simpa using he1, rfl⟩, hw' ⟨e₁, by simpa using he1, rfl⟩⟩
    ⟨hw ⟨e₂, by simpa using he2, rfl⟩, hw' ⟨e₂, by simpa using he2, rfl⟩⟩))

private lemma whitney_star_map_deg {V₁ : Type u} {V₂ : Type v} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (φ : G₁.lineGraph ≃g G₂.lineGraph) {v : V₁} {w : V₂} (hv : 2 ≤ G₁.degree v)
    (hsub : φ '' G₁.incidentEdgeSet v ⊆ G₂.incidentEdgeSet w) : 2 ≤ G₂.degree w := by
  classical
  have hfin : (G₁.incidentEdgeSetFinset v).image φ ⊆ G₂.incidentEdgeSetFinset w := fun e he ↦ by
    rw [Finset.mem_image] at he; obtain ⟨e', he', rfl⟩ := he
    simpa using hsub ⟨e', by simpa using he', rfl⟩
  have hle := Finset.card_le_card hfin
  rw [Finset.card_image_of_injective _ φ.injective, G₁.card_incidentEdgeSetFinset_eq_degree,
    G₂.card_incidentEdgeSetFinset_eq_degree] at hle
  exact hv.trans hle

private lemma whitney_leaf_image {V₁ : Type u} {V₂ : Type v} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hconn₁ : G₁.Connected) (hconn₂ : G₂.Connected)
    (h4₁ : 4 ≤ G₁.edgeFinset.card) (h4₂ : 4 ≤ G₂.edgeFinset.card)
    (φ : G₁.lineGraph ≃g G₂.lineGraph)
    (f1 : {v : V₁ // 2 ≤ G₁.degree v} → V₂) (f2 : {w : V₂ // 2 ≤ G₂.degree w} → V₁)
    (hf1_sub : ∀ v, φ '' G₁.incidentEdgeSet v.1 ⊆ G₂.incidentEdgeSet (f1 v))
    (hf2_sub : ∀ w, φ.symm '' G₂.incidentEdgeSet w.1 ⊆ G₁.incidentEdgeSet (f2 w))
    (hf2_deg : ∀ w, 2 ≤ G₁.degree (f2 w)) (hf1_f2 : ∀ w, f1 ⟨f2 w, hf2_deg w⟩ = w.1)
    (u : V₁) (hu : G₁.degree u = 1) :
    ∃ w : V₂, G₂.degree w = 1 ∧ ∃ (v : V₁) (huv : G₁.Adj u v) (hv2 : 2 ≤ G₁.degree v),
      (φ ⟨s(u, v), huv⟩).1 = s(f1 ⟨v, hv2⟩, w) := by
  classical
  obtain ⟨v, huv, -⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hu
  have hv2 := whitney_degree_one_nbr_ge_two G₁ hconn₁ h4₁ hu huv
  have hmem_fv : f1 ⟨v, hv2⟩ ∈ ((φ ⟨s(u, v), huv⟩).1 : Sym2 V₂) :=
    hf1_sub ⟨v, hv2⟩ ⟨⟨s(u, v), huv⟩, Sym2.mem_mk_right u v, rfl⟩
  let w : V₂ := Sym2.Mem.other hmem_fv
  have heq_φ : (φ ⟨s(u, v), huv⟩).1 = s(f1 ⟨v, hv2⟩, w) := (Sym2.other_spec hmem_fv).symm
  have hw1 : G₂.degree w = 1 := by
    by_contra hne1
    have hw2 : 2 ≤ G₂.degree w := by have := whitney_degree_ge_one G₂ hconn₂ h4₂ w; omega
    have hmem : f2 ⟨w, hw2⟩ ∈ (s(u, v) : Sym2 V₁) := by
      simpa using hf2_sub ⟨w, hw2⟩ ⟨φ ⟨s(u, v), huv⟩,
        by change w ∈ (φ ⟨s(u, v), huv⟩).1; rw [heq_φ]; simp, rfl⟩
    rcases Sym2.mem_iff.mp hmem with h | h
    · have := hf2_deg ⟨w, hw2⟩; rw [h] at this; omega
    · have hwf : w = f1 ⟨v, hv2⟩ := (hf1_f2 ⟨w, hw2⟩).symm.trans (congrArg f1 (Subtype.ext h))
      have hadj2 : G₂.Adj (f1 ⟨v, hv2⟩) w := by
        rw [← SimpleGraph.mem_edgeSet, ← heq_φ]; exact (φ ⟨s(u, v), huv⟩).2
      exact hadj2.ne hwf.symm
  exact ⟨w, hw1, v, huv, hv2, heq_φ⟩

private noncomputable def whitney_ext_map {V₁ : Type u} {V₂ : Type v} [Fintype V₁]
    (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] (hconn₁ : G₁.Connected)
    (h4₁ : 4 ≤ G₁.edgeFinset.card) (f1 : {v : V₁ // 2 ≤ G₁.degree v} → V₂)
    {P : V₂ → V₁ → Prop} (hleaf1 : ∀ u : V₁, G₁.degree u = 1 → ∃ w : V₂, P w u) : V₁ → V₂ :=
  fun u ↦ if hu : 2 ≤ G₁.degree u then f1 ⟨u, hu⟩
  else (hleaf1 u (by have := whitney_degree_ge_one G₁ hconn₁ h4₁ u; omega)).choose

private lemma whitney_ext_mem {V₁ : Type u} {V₂ : Type v} [Fintype V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj]
    (hconn₁ : G₁.Connected) (h4₁ : 4 ≤ G₁.edgeFinset.card) (φ : G₁.lineGraph ≃g G₂.lineGraph)
    (f1 : {v : V₁ // 2 ≤ G₁.degree v} → V₂)
    (hf1_sub : ∀ v, φ '' G₁.incidentEdgeSet v.1 ⊆ G₂.incidentEdgeSet (f1 v))
    {P : V₂ → V₁ → Prop} (hleaf1 : ∀ u : V₁, G₁.degree u = 1 →
      ∃ w : V₂, P w u ∧ ∃ (v : V₁) (huv : G₁.Adj u v) (hv2 : 2 ≤ G₁.degree v),
        (φ ⟨s(u, v), huv⟩).1 = s(f1 ⟨v, hv2⟩, w))
    (u : V₁) (e : G₁.edgeSet) (hue : u ∈ (e.1 : Sym2 V₁)) :
    whitney_ext_map G₁ hconn₁ h4₁ f1 hleaf1 u ∈ ((φ e).1 : Sym2 V₂) := by
  classical
  by_cases hu : 2 ≤ G₁.degree u
  · simp only [whitney_ext_map, hu, ↓reduceDIte]; exact hf1_sub ⟨u, hu⟩ ⟨e, hue, rfl⟩
  · simp only [whitney_ext_map, hu, ↓reduceDIte]
    have hu1 : G₁.degree u = 1 := by have := whitney_degree_ge_one G₁ hconn₁ h4₁ u; omega
    obtain ⟨_, v, huv, _, heq⟩ := (hleaf1 u hu1).choose_spec
    have he_eq : e = ⟨s(u, v), huv⟩ := by
      obtain ⟨_, -, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hu1
      have hex : e.1 = s(u, Sym2.Mem.other hue) := (Sym2.other_spec hue).symm
      have hux : G₁.Adj u (Sym2.Mem.other hue) := by
        rw [← SimpleGraph.mem_edgeSet, ← hex]; exact e.2
      exact Subtype.ext (hex.trans (by rw [(huniq _ hux).trans (huniq v huv).symm]))
    rw [he_eq, heq]; exact Sym2.mem_mk_right _ _

private lemma whitney_ext_deg {V₁ : Type u} {V₂ : Type v} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hconn₁ : G₁.Connected) (h4₁ : 4 ≤ G₁.edgeFinset.card) (φ : G₁.lineGraph ≃g G₂.lineGraph)
    (f1 : {v : V₁ // 2 ≤ G₁.degree v} → V₂) (hf1_deg : ∀ v, 2 ≤ G₂.degree (f1 v))
    (hleaf1 : ∀ u : V₁, G₁.degree u = 1 →
      ∃ w : V₂, G₂.degree w = 1 ∧ ∃ (v : V₁) (huv : G₁.Adj u v) (hv2 : 2 ≤ G₁.degree v),
        (φ ⟨s(u, v), huv⟩).1 = s(f1 ⟨v, hv2⟩, w))
    (u : V₁) :
    2 ≤ G₁.degree u ↔ 2 ≤ G₂.degree (whitney_ext_map G₁ hconn₁ h4₁ f1 hleaf1 u) := by
  by_cases hu : 2 ≤ G₁.degree u
  · refine ⟨fun _ ↦ ?_, fun _ ↦ hu⟩
    rw [show whitney_ext_map G₁ hconn₁ h4₁ f1 hleaf1 u = f1 ⟨u, hu⟩ by
      simp only [whitney_ext_map, hu, ↓reduceDIte]]
    exact hf1_deg ⟨u, hu⟩
  · refine ⟨fun h ↦ (hu h).elim, fun h ↦ ?_⟩
    rw [show whitney_ext_map G₁ hconn₁ h4₁ f1 hleaf1 u =
        (hleaf1 u (by have := whitney_degree_ge_one G₁ hconn₁ h4₁ u; omega)).choose by
      simp only [whitney_ext_map, hu, ↓reduceDIte]] at h
    have h1 := (hleaf1 u (by have := whitney_degree_ge_one G₁ hconn₁ h4₁ u; omega)).choose_spec.1
    omega

private lemma whitney_ext_leftInverse {V₁ : Type u} {V₂ : Type v} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hconn₁ : G₁.Connected) (h4₁ : 4 ≤ G₁.edgeFinset.card) (φ : G₁.lineGraph ≃g G₂.lineGraph)
    (f1 : {v : V₁ // 2 ≤ G₁.degree v} → V₂) (f2 : {w : V₂ // 2 ≤ G₂.degree w} → V₁)
    (hf1_deg : ∀ v, 2 ≤ G₂.degree (f1 v)) (hf2_f1 : ∀ v, f2 ⟨f1 v, hf1_deg v⟩ = v.1)
    (toF : V₁ → V₂) (invF : V₂ → V₁)
    (htoF_eq : ∀ (u : V₁) (hu : 2 ≤ G₁.degree u), toF u = f1 ⟨u, hu⟩)
    (hinvF_eq : ∀ (w : V₂) (hw : 2 ≤ G₂.degree w), invF w = f2 ⟨w, hw⟩)
    (htoF_deg : ∀ u : V₁, 2 ≤ G₁.degree u ↔ 2 ≤ G₂.degree (toF u))
    (hinvF_deg : ∀ w : V₂, 2 ≤ G₂.degree w ↔ 2 ≤ G₁.degree (invF w))
    (htoF_mem : ∀ (u : V₁) (e : G₁.edgeSet), u ∈ (e.1 : Sym2 V₁) →
      toF u ∈ ((φ e).1 : Sym2 V₂))
    (hinvF_mem : ∀ (w : V₂) (e : G₂.edgeSet), w ∈ (e.1 : Sym2 V₂) →
      invF w ∈ ((φ.symm e).1 : Sym2 V₁)) : Function.LeftInverse invF toF := fun u ↦ by
  by_cases hu : 2 ≤ G₁.degree u
  · have h2 : 2 ≤ G₂.degree (toF u) := (htoF_deg u).mp hu
    rw [hinvF_eq (toF u) h2, show (⟨toF u, h2⟩ : {w : V₂ // 2 ≤ G₂.degree w}) =
      ⟨f1 ⟨u, hu⟩, hf1_deg ⟨u, hu⟩⟩ from Subtype.ext (htoF_eq u hu)]
    exact hf2_f1 ⟨u, hu⟩
  · have hu1 : G₁.degree u = 1 := by have := whitney_degree_ge_one G₁ hconn₁ h4₁ u; omega
    obtain ⟨v, huv, -⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hu1
    have hmem : invF (toF u) ∈ (s(u, v) : Sym2 V₁) := by
      simpa using hinvF_mem (toF u) (φ ⟨s(u, v), huv⟩)
        (htoF_mem u ⟨s(u, v), huv⟩ (Sym2.mem_mk_left u v))
    rcases Sym2.mem_iff.mp hmem with h | h
    · exact h
    · exfalso; have hv2 := whitney_degree_one_nbr_ge_two G₁ hconn₁ h4₁ hu1 huv
      rw [← h] at hv2; exact hu ((htoF_deg u).mpr ((hinvF_deg (toF u)).mpr hv2))

private lemma whitney_large_edges_iso {V₁ : Type u} {V₂ : Type v} [Fintype V₁] [Finite V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj]
    (hconn₁ : G₁.Connected) (hconn₂ : G₂.Connected)
    (h4 : 4 ≤ G₁.edgeFinset.card) (φ : G₁.lineGraph ≃g G₂.lineGraph) :
    Nonempty (G₁ ≃g G₂) := by
  classical
  have : Fintype V₂ := Fintype.ofFinite V₂
  have h4₂ : 4 ≤ G₂.edgeFinset.card := by
    have heq : G₁.edgeFinset.card = G₂.edgeFinset.card := by
      rw [SimpleGraph.edgeFinset_card, SimpleGraph.edgeFinset_card]
      exact Fintype.card_congr φ.toEquiv
    omega
  have : Nonempty V₁ := hconn₁.nonempty; have : Nonempty V₂ := hconn₂.nonempty
  by_cases hstar1 : ∀ v : V₁, 2 ≤ G₁.degree v →
      ∃ w : V₂, φ '' G₁.incidentEdgeSet v ⊆ G₂.incidentEdgeSet w
  · by_cases hstar2 : ∀ w : V₂, 2 ≤ G₂.degree w →
        ∃ v : V₁, φ.symm '' G₂.incidentEdgeSet w ⊆ G₁.incidentEdgeSet v
    · let f1 : {v : V₁ // 2 ≤ G₁.degree v} → V₂ :=
        fun v ↦ (whitney_star_map_unique G₁ G₂ φ hstar1 v.1 v.2).choose
      have hf1_sub : ∀ v, φ '' G₁.incidentEdgeSet v.1 ⊆ G₂.incidentEdgeSet (f1 v) :=
        fun v ↦ (whitney_star_map_unique G₁ G₂ φ hstar1 v.1 v.2).choose_spec.1
      have hf1_deg : ∀ v, 2 ≤ G₂.degree (f1 v) :=
        fun v ↦ whitney_star_map_deg G₁ G₂ φ v.2 (hf1_sub v)
      let f2 : {w : V₂ // 2 ≤ G₂.degree w} → V₁ :=
        fun w ↦ (whitney_star_map_unique G₂ G₁ φ.symm hstar2 w.1 w.2).choose
      have hf2_sub : ∀ w, φ.symm '' G₂.incidentEdgeSet w.1 ⊆ G₁.incidentEdgeSet (f2 w) :=
        fun w ↦ (whitney_star_map_unique G₂ G₁ φ.symm hstar2 w.1 w.2).choose_spec.1
      have hf2_deg : ∀ w, 2 ≤ G₁.degree (f2 w) :=
        fun w ↦ whitney_star_map_deg G₂ G₁ φ.symm w.2 (hf2_sub w)
      have hf2_f1 : ∀ v, f2 ⟨f1 v, hf1_deg v⟩ = v.1 := fun v ↦ by
        by_contra hne; exact G₁.not_subset_incidentEdgeSet (Ne.symm hne) v.2 fun e he ↦ by
          simpa using hf2_sub ⟨f1 v, hf1_deg v⟩ ⟨φ e, hf1_sub v ⟨e, he, rfl⟩, rfl⟩
      have hf1_f2 : ∀ w, f1 ⟨f2 w, hf2_deg w⟩ = w.1 := fun w ↦ by
        by_contra hne; exact G₂.not_subset_incidentEdgeSet (Ne.symm hne) w.2 fun e he ↦ by
          simpa using hf1_sub ⟨f2 w, hf2_deg w⟩ ⟨φ.symm e, hf2_sub w ⟨e, he, rfl⟩, rfl⟩
      have hleaf1 := whitney_leaf_image G₁ G₂ hconn₁ hconn₂ h4 h4₂ φ f1 f2
        hf1_sub hf2_sub hf2_deg hf1_f2
      have hleaf2 := whitney_leaf_image G₂ G₁ hconn₂ hconn₁ h4₂ h4 φ.symm f2 f1
        hf2_sub hf1_sub hf1_deg hf2_f1
      let toF := whitney_ext_map G₁ hconn₁ h4 f1 hleaf1
      let invF := whitney_ext_map G₂ hconn₂ h4₂ f2 hleaf2
      have htoF_mem := whitney_ext_mem G₁ G₂ hconn₁ h4 φ f1 hf1_sub hleaf1
      have hinvF_mem := whitney_ext_mem G₂ G₁ hconn₂ h4₂ φ.symm f2 hf2_sub hleaf2
      have htoF_deg := whitney_ext_deg G₁ G₂ hconn₁ h4 φ f1 hf1_deg hleaf1
      have hinvF_deg := whitney_ext_deg G₂ G₁ hconn₂ h4₂ φ.symm f2 hf2_deg hleaf2
      have htoF_eq : ∀ (u : V₁) (hu : 2 ≤ G₁.degree u), toF u = f1 ⟨u, hu⟩ := fun u hu ↦ by
        simp only [toF, whitney_ext_map, hu, ↓reduceDIte]
      have hinvF_eq : ∀ (w : V₂) (hw : 2 ≤ G₂.degree w), invF w = f2 ⟨w, hw⟩ := fun w hw ↦ by
        simp only [invF, whitney_ext_map, hw, ↓reduceDIte]
      have hleft := whitney_ext_leftInverse G₁ G₂ hconn₁ h4 φ f1 f2 hf1_deg hf2_f1
        toF invF htoF_eq hinvF_eq htoF_deg hinvF_deg htoF_mem hinvF_mem
      have hright := whitney_ext_leftInverse G₂ G₁ hconn₂ h4₂ φ.symm f2 f1 hf2_deg hf1_f2
        invF toF hinvF_eq htoF_eq hinvF_deg htoF_deg hinvF_mem htoF_mem
      refine ⟨⟨⟨toF, invF, hleft, hright⟩, fun {x y} ↦ ⟨fun hadj2 ↦ ?_, fun hadj1 ↦ ?_⟩⟩⟩
      · have hne : x ≠ y := fun h ↦ hadj2.ne (congrArg toF h)
        have hx := hinvF_mem (toF x) ⟨s(toF x, toF y), hadj2⟩ (Sym2.mem_mk_left _ _)
        have hy := hinvF_mem (toF y) ⟨s(toF x, toF y), hadj2⟩ (Sym2.mem_mk_right _ _)
        change invF (toF x) ∈ ((φ.symm ⟨s(toF x, toF y), hadj2⟩).1 : Sym2 V₁) at hx
        change invF (toF y) ∈ ((φ.symm ⟨s(toF x, toF y), hadj2⟩).1 : Sym2 V₁) at hy
        rw [hleft x] at hx; rw [hleft y] at hy
        rw [← SimpleGraph.mem_edgeSet, ← (Sym2.mem_and_mem_iff hne).mp ⟨hx, hy⟩]
        exact (φ.symm ⟨s(toF x, toF y), hadj2⟩).2
      · change G₂.Adj (toF x) (toF y)
        have hne : toF x ≠ toF y := fun h ↦ hadj1.ne (hleft.injective h)
        have hx := htoF_mem x ⟨s(x, y), hadj1⟩ (Sym2.mem_mk_left x y)
        have hy := htoF_mem y ⟨s(x, y), hadj1⟩ (Sym2.mem_mk_right x y)
        rw [← SimpleGraph.mem_edgeSet, ← (Sym2.mem_and_mem_iff hne).mp ⟨hx, hy⟩]
        exact (φ ⟨s(x, y), hadj1⟩).2
    · push Not at hstar2; obtain ⟨w, _, hnot⟩ := hstar2
      have hcl : G₁.lineGraph.IsClique (φ.symm '' G₂.incidentEdgeSet w) := by
        rintro _ ⟨e₁, he1, rfl⟩ _ ⟨e₂, he2, rfl⟩ hne
        exact φ.symm.map_adj_iff.mpr
          (G₂.isClique_incidentEdgeSet w he1 he2 (fun h ↦ hne (congrArg _ h)))
      rcases isClique_lineGraph_cases G₁ hcl with ⟨v, hv⟩ | ⟨a, b, c, hab, hbc, hca, heq⟩
      · exact (hnot v hv).elim
      · obtain ⟨iso⟩ := whitney_star_to_triangle_iso G₂ G₁ hconn₂ hconn₁ h4₂ φ.symm hab hbc hca heq
        exact ⟨iso.symm⟩
  · push Not at hstar1; obtain ⟨v, _, hnot⟩ := hstar1
    have hcl : G₂.lineGraph.IsClique (φ '' G₁.incidentEdgeSet v) := by
      rintro _ ⟨e₁, he1, rfl⟩ _ ⟨e₂, he2, rfl⟩ hne
      exact φ.map_adj_iff.mpr (G₁.isClique_incidentEdgeSet v he1 he2 (fun h ↦ hne (congrArg _ h)))
    rcases isClique_lineGraph_cases G₂ hcl with ⟨w, hw⟩ | ⟨a, b, c, hab, hbc, hca, heq⟩
    · exact (hnot w hw).elim
    · exact whitney_star_to_triangle_iso G₁ G₂ hconn₁ hconn₂ h4 φ hab hbc hca heq

/-- **Whitney's theorem (1932)**: two non-isomorphic connected finite graphs `G₁` and `G₂` have
isomorphic line graphs if and only if one is `K_3` (`cycleGraph 3`) and the other is `K_{1,3}`
(`clawGraph 3`). -/
theorem proposition_whitney_lineGraph_iso {V₁ : Type u} {V₂ : Type v} [Finite V₁] [Finite V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (hconn₁ : G₁.Connected) (hconn₂ : G₂.Connected) (hnotiso : IsEmpty (G₁ ≃g G₂)) :
    Nonempty (G₁.lineGraph ≃g G₂.lineGraph) ↔
      (IsTriangleGraph G₁ ∧ IsClawGraph G₂) ∨ (IsClawGraph G₁ ∧ IsTriangleGraph G₂) := by
  classical
  have : Fintype V₁ := Fintype.ofFinite V₁; have : Fintype V₂ := Fintype.ofFinite V₂
  constructor
  · rintro ⟨φ⟩
    by_cases hm : G₁.edgeFinset.card ≤ 3
    · exact whitney_small_edges G₁ G₂ hconn₁ hconn₂ hnotiso hm φ
    · obtain ⟨iso⟩ := whitney_large_edges_iso G₁ G₂ hconn₁ hconn₂ (by omega) φ
      exact (hnotiso.false iso).elim
  · exact nonempty_lineGraph_iso_of_triangle_claw

end Whitney

end Papers.arxiv_2602_09585
