module

public import PaperLib.Combinatorics.Digraph.Basic

/-!
# Tournaments: Transitivity, Kings, Hamiltonian Paths and Cycles, and Landau's Score Criterion

This module develops the structural and extremal theory of tournaments (`Digraph.IsTournament`,
defined as digraph orientations of the complete simple graph `⊤ : SimpleGraph V`) on arbitrary and
finite vertex types, building on `PaperLib.Combinatorics.Digraph.Basic` and `TauCeti`'s
arrow-walk (`Digraph.AdjHom`, `TauCeti.ArrowWalk`) and quiver acyclicity
(`TauCeti.Quiver.IsAcyclic`) APIs:

1. **Tournaments, finite degree balances, and transitive linear orders**:
   `Digraph.IsTournament` with loopless dichotomy and Boolean converse-splitting characterizations;
   closure under `Digraph.reverse`, `Digraph.induce`, and `Digraph.Iso`; finite degree identities
   `d⁺(v) + d⁻(v) = |V| - 1` and `|A(D)| = (|V|).choose 2`; equivalence between transitivity of
   `D.Adj` and acyclicity on arbitrary vertex types; and the canonical equivalence
   `Digraph.transitiveTournamentEquivLinearOrder` between transitive tournaments on `V` and
   `LinearOrder V` via `Digraph.ofLinearOrder` and `Digraph.IsTournament.toLinearOrder`.
2. **Kings and Maurer's king theorem**:
   two-step reachability dominance (`Digraph.IsKing`); Maurer's theorems that maximum-outdegree
   vertices in finite tournaments are kings (`IsTournament.isKing_of_forall_outDegree_le`), every
   finite nonempty tournament has a king (`IsTournament.exists_isKing`), an indegree-zero vertex is
   the unique king (`IsTournament.isKing_of_inDegree_eq_zero`,
   `IsTournament.eq_of_isKing_of_inDegree_eq_zero`), kings lift from induced in-neighborhoods
   (`IsTournament.isKing_of_isKing_induce_inNeighborSet`), positive indegree everywhere forces at
   least three distinct kings (`IsTournament.exists_three_isKing_of_forall_inDegree_pos`), and no
   finite tournament has exactly two kings (`IsTournament.ncard_isKing_ne_two`).
3. **Rédei's Hamiltonian path theorem and the Moon–Camion theorem**:
   spanning Hamiltonian chains (`IsTournament.exists_hamiltonian_chain`) and simple directed
   Hamiltonian paths (`IsTournament.exists_hamiltonian_path`); vertex-pancyclicity of strongly
   connected tournaments on at least `3` vertices
   (`IsTournament.exists_isCycle_of_isStronglyConnected`); and the three-way Moon–Camion equivalence
   (`IsTournament.tfae_isStronglyConnected`).
4. **Landau's tournament score theorem and nontrivial witnesses**:
   subset-sum characterization of realizable tournament outdegrees
   (`Digraph.exists_isTournament_outDegree_eq_iff`), monotone prefix-sum characterization on `Fin n`
   (`Digraph.exists_isTournament_fin_outDegree_eq_iff_of_monotone`), and nontrivial witnesses on
   `Fin 2` and `Fin 3` (`Digraph.cycTournamentFinThree`).

## Main declarations

- `Digraph.IsTournament`, `Digraph.ofLinearOrder`, `Digraph.IsTournament.toLinearOrder`,
  `Digraph.transitiveTournamentEquivLinearOrder`
- `Digraph.IsKing`, `Digraph.IsTournament.isKing_of_forall_outDegree_le`,
  `Digraph.IsTournament.exists_isKing`,
  `Digraph.IsTournament.exists_three_isKing_of_forall_inDegree_pos`,
  `Digraph.IsTournament.ncard_isKing_ne_two`
- `Digraph.IsTournament.exists_hamiltonian_chain`, `Digraph.IsTournament.exists_hamiltonian_path`,
  `Digraph.IsTournament.exists_isCycle_of_isStronglyConnected`,
  `Digraph.IsTournament.isStronglyConnected_iff_forall_exists_isCycle`,
  `Digraph.IsTournament.isStronglyConnected_iff_exists_hamiltonian_cycle`,
  `Digraph.IsTournament.tfae_isStronglyConnected`
- `Digraph.exists_isTournament_outDegree_eq_iff`,
  `Digraph.exists_isTournament_fin_outDegree_eq_iff_of_monotone`,
  `Digraph.cycTournamentFinThree`
-/

@[expose] public section

open Finset Function Relation

namespace Digraph

/-! ### 1. Tournaments, Characterizations, Degrees, and Transitive Tournaments -/

section TournamentsAndTransitive
variable {V : Type*}

/-- A digraph `D` on `V` is a tournament if it is an orientation of the complete simple graph
`⊤ : SimpleGraph V`. -/
def IsTournament (D : Digraph V) : Prop := D.IsOrientationOf ⊤

/-- Definitional unfolding of `Digraph.IsTournament`. -/
lemma isTournament_def (D : Digraph V) : D.IsTournament = D.IsOrientationOf ⊤ := rfl

/-- A digraph is a tournament if and only if it is an orientation of `⊤ : SimpleGraph V`. -/
@[grind =] theorem isTournament_iff {D : Digraph V} : D.IsTournament ↔ D.IsOrientationOf ⊤ := .rfl

/-- Every tournament on `V` is an orientation of `⊤ : SimpleGraph V`. -/
theorem IsTournament.isOrientationOf_top {D : Digraph V} (h : D.IsTournament) :
    D.IsOrientationOf ⊤ := h

/-- Every tournament is an oriented (asymmetric) digraph. -/
theorem IsTournament.isOriented {D : Digraph V} (h : D.IsTournament) : D.IsOriented :=
  h.isOrientationOf_top.isOriented

/-- Every tournament is loopless. -/
theorem IsTournament.isLoopless {D : Digraph V} (h : D.IsTournament) : D.IsLoopless :=
  h.isOrientationOf_top.isLoopless

/-- Between any two distinct vertices of a tournament, at least one directed arc is present. -/
theorem IsTournament.adj_or_adj {D : Digraph V} (h : D.IsTournament) {u v : V} (hne : u ≠ v) :
    D.Adj u v ∨ D.Adj v u :=
  h.isOrientationOf_top.adj_or_adj_of_adj hne

/-- Between any two distinct vertices of a tournament, `(u, v)` is an arc if and only if `(v, u)`
is not an arc. -/
theorem IsTournament.adj_iff_not_adj {D : Digraph V} (h : D.IsTournament) {u v : V}
    (hne : u ≠ v) : D.Adj u v ↔ ¬ D.Adj v u :=
  ⟨h.isOriented.not_adj_symm, fun hn ↦ (h.adj_or_adj hne).resolve_right hn⟩

/-- Boolean converse-splitting characterization of tournaments: `D` is a tournament if and only if
`D ⊓ D.reverse = ⊥` and `D ⊔ D.reverse = (⊤ : SimpleGraph V).toDigraph`. -/
theorem isTournament_iff_inf_reverse_and_sup_reverse {D : Digraph V} :
    D.IsTournament ↔ D ⊓ D.reverse = ⊥ ∧ D ⊔ D.reverse = (⊤ : SimpleGraph V).toDigraph := by
  rw [isTournament_iff, isOrientationOf_iff_inf_reverse_and_sup_reverse]

/-- Adjacency characterization of tournaments: `D` is a tournament if and only if `D` is loopless
and every pair of distinct vertices has exactly one of the two arcs between them. -/
theorem isTournament_iff_isLoopless_and_forall_ne {D : Digraph V} :
    D.IsTournament ↔ D.IsLoopless ∧ ∀ ⦃u v : V⦄, u ≠ v → (D.Adj u v ↔ ¬ D.Adj v u) := by
  refine ⟨fun h ↦ ⟨h.isLoopless, fun _ _ hne ↦ h.adj_iff_not_adj hne⟩, fun ⟨hloop, hdich⟩ ↦ ?_⟩
  rw [isTournament_iff_inf_reverse_and_sup_reverse]
  refine ⟨?_, ?_⟩
  · ext u v; simp only [inf_adj, reverse_adj, bot_adj, iff_false, not_and]
    exact fun huv hvu ↦ (hdich (hloop.ne_of_adj huv)).mp huv hvu
  · ext u v; simp only [sup_adj, reverse_adj, SimpleGraph.toDigraph_adj, SimpleGraph.top_adj]
    refine ⟨fun h ↦ h.elim hloop.ne_of_adj fun hvu ↦ (hloop.ne_of_adj hvu).symm, fun hne ↦ ?_⟩
    by_cases huv : D.Adj u v
    exacts [.inl huv, .inr ((hdich hne.symm).mpr huv)]

/-- Arc reversal preserves and reflects tournaments. -/
@[simp] theorem isTournament_reverse_iff {D : Digraph V} :
    D.reverse.IsTournament ↔ D.IsTournament := by
  rw [isTournament_iff, isTournament_iff, isOrientationOf_reverse_iff]

/-- Every induced subdigraph of a tournament is a tournament. -/
theorem IsTournament.induce {D : Digraph V} (h : D.IsTournament) (S : Set V) :
    (D.induce S).IsTournament := by
  rw [isTournament_iff]
  have hS := h.isOrientationOf_top.induce S
  rwa [SimpleGraph.induce_top] at hS

/-- Digraph isomorphisms preserve and reflect the tournament property. -/
theorem Iso.isTournament_iff {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.IsTournament ↔ E.IsTournament := by
  rw [isTournament_iff_isLoopless_and_forall_ne, isTournament_iff_isLoopless_and_forall_ne,
    φ.isLoopless_iff]
  refine and_congr_right' ⟨fun h x y hne ↦ ?_, fun h u v hne ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := φ.surjective x; obtain ⟨v, rfl⟩ := φ.surjective y
    rw [φ.map_rel_iff, φ.map_rel_iff]
    exact h fun huv ↦ hne (congrArg φ huv)
  · rw [← φ.map_rel_iff, ← φ.map_rel_iff]; exact h (φ.injective.ne hne)

/-- At every vertex `v` of a finite tournament `D`, `D.outDegree v + D.inDegree v` equals
`Fintype.card V - 1`. -/
theorem IsTournament.outDegree_add_inDegree [Fintype V] {D : Digraph V} (h : D.IsTournament)
    (v : V) : D.outDegree v + D.inDegree v = Fintype.card V - 1 := by
  classical
  rw [h.isOrientationOf_top.outDegree_add_inDegree v, ← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_top, Finset.card_compl, Finset.card_singleton]

/-- Every finite tournament on `V` has `(Fintype.card V).choose 2` directed arcs. -/
theorem IsTournament.arcCount_eq_choose_two [Fintype V] {D : Digraph V} (h : D.IsTournament) :
    D.arcCount = (Fintype.card V).choose 2 := by
  classical
  rw [h.isOrientationOf_top.arcCount_eq_card_edgeFinset,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two]

/-- A tournament `D` on an arbitrary type `V` is transitive if and only if `TransGen D.Adj` is
irreflexive (no vertex reaches itself in one or more steps). -/
theorem IsTournament.isTrans_iff_irrefl_transGen {D : Digraph V} (h : D.IsTournament) :
    IsTrans V D.Adj ↔ ∀ v : V, ¬ TransGen D.Adj v v := by
  refine ⟨fun htrans v hvv ↦ ?_, fun hirr ↦ ⟨fun u v w huv hvw ↦ ?_⟩⟩
  · have hadj : ∀ {x y : V}, TransGen D.Adj x y → D.Adj x y := by
      intro x y hxy; induction hxy with
      | single hstep => exact hstep
      | tail _ hstep ih => exact htrans.trans _ _ _ ih hstep
    exact h.isLoopless.not_adj_self v (hadj hvv)
  · have huw_ne : u ≠ w := fun heq ↦ hirr u ((TransGen.single huv).tail (heq ▸ hvw))
    exact (h.adj_or_adj huw_ne).resolve_right fun hwu ↦
      hirr u (((TransGen.single huv).tail hvw).tail hwu)

/-- A tournament `D` on an arbitrary type `V` is transitive if and only if its adjacency quiver is
acyclic in the sense of `TauCeti.Quiver.IsAcyclic`. -/
theorem IsTournament.isTrans_iff_quiverIsAcyclic {D : Digraph V} (h : D.IsTournament) :
    IsTrans V D.Adj ↔ @TauCeti.Quiver.IsAcyclic V ⟨D.AdjHom⟩ := by
  rw [h.isTrans_iff_irrefl_transGen,
    @TauCeti.Quiver.isAcyclic_iff_forall_not_length_pos V ⟨D.AdjHom⟩]
  refine ⟨fun hirr v p hpos ↦ ?_, fun hacyc v hvv ↦ ?_⟩
  · cases p with
    | nil => exact Nat.lt_irrefl 0 hpos
    | @cons u _ q e =>
      exact hirr v (TransGen.tail'_iff.mpr ⟨u, D.nonempty_arrowWalk_iff_reflTransGen.mp ⟨q⟩,
        e.down⟩)
  · obtain ⟨u, hvu, huv⟩ := TransGen.tail'_iff.mp hvv
    obtain ⟨q⟩ := D.nonempty_arrowWalk_iff_reflTransGen.mpr hvu
    exact hacyc (q.cons ⟨huv⟩) (Nat.succ_pos _)

/-- The strict-order digraph associated to a linear order `l` on `V`, with an arc `(u, v)` whenever
`u < v` under `l`. -/
def ofLinearOrder (l : LinearOrder V) : Digraph V where Adj u v := @LT.lt V l.toLT u v

/-- Definitional unfolding of `Digraph.ofLinearOrder`. -/
lemma ofLinearOrder_def (l : LinearOrder V) : ofLinearOrder l = ⟨@LT.lt V l.toLT⟩ := rfl

/-- Adjacency in `ofLinearOrder l` coincides with strict inequality under `l`. -/
@[simp, grind =] theorem ofLinearOrder_adj (l : LinearOrder V) (u v : V) :
    (ofLinearOrder l).Adj u v ↔ @LT.lt V l.toLT u v := .rfl

/-- For every linear order `l` on `V`, `ofLinearOrder l` is a tournament on `V`. -/
theorem isTournament_ofLinearOrder (l : LinearOrder V) : (ofLinearOrder l).IsTournament := by
  rw [isTournament_iff_isLoopless_and_forall_ne]
  exact ⟨fun v ↦ @lt_irrefl V l.toPreorder v, fun u v hne ↦
    ⟨@lt_asymm V l.toPreorder u v, fun hn ↦ (@lt_or_gt_of_ne V l u v hne).resolve_right hn⟩⟩

/-- For every linear order `l` on `V`, `ofLinearOrder l` has transitive adjacency. -/
theorem isTrans_ofLinearOrder (l : LinearOrder V) : IsTrans V (ofLinearOrder l).Adj :=
  ⟨fun _ _ _ ↦ @lt_trans V l.toPreorder _ _ _⟩

/-- The linear order on `V` induced by a transitive tournament `D`, setting `u ≤ v` when
`u = v ∨ D.Adj u v` and `u < v` when `D.Adj u v`. -/
@[instance_reducible]
noncomputable def IsTournament.toLinearOrder {D : Digraph V} (hD : D.IsTournament)
    (htrans : IsTrans V D.Adj) : LinearOrder V where
  le u v := u = v ∨ D.Adj u v
  lt u v := D.Adj u v
  le_refl _ := .inl rfl
  le_trans u v w huv hvw := by
    rcases huv with heq | huv
    · exact heq ▸ hvw
    · rcases hvw with heq | hvw
      exacts [.inr (heq ▸ huv), .inr (htrans.trans u v w huv hvw)]
  lt_iff_le_not_ge u v := by
    refine ⟨fun huv ↦ ⟨.inr huv, ?_⟩, fun ⟨huv, hnvu⟩ ↦ ?_⟩
    · rintro (heq | hvu)
      exacts [hD.isLoopless.not_adj_self u (heq ▸ huv), hD.isOriented.not_adj_symm huv hvu]
    · exact huv.resolve_left fun heq ↦ hnvu (.inl heq.symm)
  le_antisymm u v huv hvu := by
    rcases huv with heq | huv
    · exact heq
    · rcases hvu with heq | hvu
      exacts [heq.symm, (hD.isOriented.not_adj_symm huv hvu).elim]
  le_total u v := by
    by_cases h : u = v
    exacts [.inl (.inl h), (hD.adj_or_adj h).imp .inr .inr]
  toDecidableLE := Classical.decRel _

/-- Under `hD.toLinearOrder htrans`, `u ≤ v` holds if and only if `u = v ∨ D.Adj u v`. -/
@[simp] theorem IsTournament.toLinearOrder_le {D : Digraph V} (hD : D.IsTournament)
    (htrans : IsTrans V D.Adj) (u v : V) :
    @LE.le V (hD.toLinearOrder htrans).toLE u v ↔ u = v ∨ D.Adj u v := .rfl

/-- Under `hD.toLinearOrder htrans`, `u < v` holds if and only if `D.Adj u v`. -/
@[simp] theorem IsTournament.toLinearOrder_lt {D : Digraph V} (hD : D.IsTournament)
    (htrans : IsTrans V D.Adj) (u v : V) :
    @LT.lt V (hD.toLinearOrder htrans).toLT u v ↔ D.Adj u v := .rfl

/-- Canonical bijection between transitive tournaments on an arbitrary type `V` and linear orders
on `V`, sending `D` to the reflexive closure `u = v ∨ D.Adj u v` and `l` to `ofLinearOrder l`. -/
noncomputable def transitiveTournamentEquivLinearOrder (V : Type*) :
    {D : Digraph V // D.IsTournament ∧ IsTrans V D.Adj} ≃ LinearOrder V where
  toFun D := D.2.1.toLinearOrder D.2.2
  invFun l := ⟨ofLinearOrder l, isTournament_ofLinearOrder l, isTrans_ofLinearOrder l⟩
  left_inv _ := rfl
  right_inv _ := LinearOrder.ext_lt fun _ _ ↦ .rfl

/-- The inverse of `transitiveTournamentEquivLinearOrder V` sends a linear order `l` to
`ofLinearOrder l`. -/
@[simp] theorem transitiveTournamentEquivLinearOrder_symm_apply (l : LinearOrder V) :
    ((transitiveTournamentEquivLinearOrder V).symm l : Digraph V) = ofLinearOrder l := rfl

/-- Non-strict comparison under `transitiveTournamentEquivLinearOrder V D` is `u = v ∨ D.1.Adj u v`.
-/
@[simp] theorem transitiveTournamentEquivLinearOrder_le
    (D : {D : Digraph V // D.IsTournament ∧ IsTrans V D.Adj}) (u v : V) :
    @LE.le V (transitiveTournamentEquivLinearOrder V D).toLE u v ↔ u = v ∨ D.1.Adj u v := .rfl

/-- Strict comparison under `transitiveTournamentEquivLinearOrder V D` is `D.1.Adj u v`. -/
@[simp] theorem transitiveTournamentEquivLinearOrder_lt
    (D : {D : Digraph V // D.IsTournament ∧ IsTrans V D.Adj}) (u v : V) :
    @LT.lt V (transitiveTournamentEquivLinearOrder V D).toLT u v ↔ D.1.Adj u v := .rfl

end TournamentsAndTransitive

/-! ### 2. Kings and Maurer's King Theorem -/

section KingsAndMaurer
variable {V : Type*}

/-- A vertex `v` is a king in a digraph `D` if every vertex `w` is reachable from `v` in at most
two directed steps (`w = v`, `D.Adj v w`, or `∃ u, D.Adj v u ∧ D.Adj u w`). -/
def IsKing (D : Digraph V) (v : V) : Prop :=
  ∀ w : V, w = v ∨ D.Adj v w ∨ ∃ u : V, D.Adj v u ∧ D.Adj u w

/-- Definitional unfolding of `Digraph.IsKing`. -/
lemma isKing_def (D : Digraph V) (v : V) :
    D.IsKing v = ∀ w : V, w = v ∨ D.Adj v w ∨ ∃ u : V, D.Adj v u ∧ D.Adj u w := rfl

/-- Characterization of `Digraph.IsKing` by reachability in at most two directed steps. -/
@[grind =] theorem isKing_iff {D : Digraph V} {v : V} :
    D.IsKing v ↔ ∀ w : V, w = v ∨ D.Adj v w ∨ ∃ u : V, D.Adj v u ∧ D.Adj u w := .rfl

/-- Digraph isomorphisms preserve and reflect kings. -/
theorem Iso.isKing_iff {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {v : V} :
    E.IsKing (φ v) ↔ D.IsKing v := by
  refine ⟨fun h w ↦ ?_, fun h x ↦ ?_⟩
  · rcases h (φ w) with heq | hadj | ⟨y, hvy, hyw⟩
    · exact .inl (φ.injective heq)
    · exact .inr (.inl (φ.map_rel_iff.mp hadj))
    · obtain ⟨u, rfl⟩ := φ.surjective y
      exact .inr (.inr ⟨u, φ.map_rel_iff.mp hvy, φ.map_rel_iff.mp hyw⟩)
  · obtain ⟨w, rfl⟩ := φ.surjective x
    rcases h w with rfl | hadj | ⟨u, hvu, huw⟩
    exacts [.inl rfl, .inr (.inl (φ.map_rel_iff.mpr hadj)),
      .inr (.inr ⟨φ u, φ.map_rel_iff.mpr hvu, φ.map_rel_iff.mpr huw⟩)]

/-- **Maurer's king theorem (maximum-outdegree criterion)**: in a finite tournament `D`, every
vertex `v` of maximum outdegree is a king. -/
theorem IsTournament.isKing_of_forall_outDegree_le [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) {v : V} (hv : ∀ w : V, D.outDegree w ≤ D.outDegree v) : D.IsKing v := by
  intro w
  by_cases hwv : w = v
  · exact .inl hwv
  by_cases hvw : D.Adj v w
  · exact .inr (.inl hvw)
  refine .inr (.inr ?_)
  by_contra hno
  push Not at hno
  have hsub : insert v (D.outNeighborSet v) ⊆ D.outNeighborSet w := by
    rintro u (rfl | huv)
    · exact (hD.adj_iff_not_adj hwv).mpr hvw
    · have hwu_ne : w ≠ u := fun heq ↦ hvw (heq ▸ huv)
      exact (hD.adj_iff_not_adj hwu_ne).mpr (hno u huv)
  have hlt : D.outDegree v < D.outDegree w := by
    rw [outDegree_eq_ncard, outDegree_eq_ncard]
    calc
      (D.outNeighborSet v).ncard < (D.outNeighborSet v).ncard + 1 := Nat.lt_succ_self _
      _ = (insert v (D.outNeighborSet v)).ncard :=
        (Set.ncard_insert_of_notMem (hD.isLoopless.not_adj_self v) (Set.toFinite _)).symm
      _ ≤ (D.outNeighborSet w).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
  exact Nat.not_le_of_lt hlt (hv w)

/-- Every tournament on a finite nonempty vertex type possesses at least one king. -/
theorem IsTournament.exists_isKing [Finite V] [Nonempty V] {D : Digraph V}
    (hD : D.IsTournament) : ∃ v : V, D.IsKing v := by
  cases nonempty_fintype V
  obtain ⟨v, -, hv⟩ := Finset.exists_max_image Finset.univ (fun w ↦ D.outDegree w)
    Finset.univ_nonempty
  exact ⟨v, hD.isKing_of_forall_outDegree_le fun w ↦ hv w (Finset.mem_univ w)⟩

/-- In a finite tournament `D`, a vertex `v` has indegree `0` if and only if `v` beats every other
vertex `w ≠ v`. -/
theorem IsTournament.inDegree_eq_zero_iff_forall_ne_adj [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) {v : V} : D.inDegree v = 0 ↔ ∀ w : V, w ≠ v → D.Adj v w := by
  rw [inDegree_eq_zero_iff]
  refine ⟨fun h w hw ↦ (hD.adj_iff_not_adj hw.symm).mpr (h w), fun h w ↦ ?_⟩
  by_cases hw : w = v
  exacts [hw ▸ hD.isLoopless.not_adj_self v, hD.isOriented.not_adj_symm (h w hw)]

/-- In a finite tournament `D`, any vertex `v` of indegree `0` is a king. -/
theorem IsTournament.isKing_of_inDegree_eq_zero [Fintype V] {D : Digraph V} (hD : D.IsTournament)
    {v : V} (hv : D.inDegree v = 0) : D.IsKing v := by
  intro w; by_cases hw : w = v
  exacts [.inl hw, .inr (.inl ((hD.inDegree_eq_zero_iff_forall_ne_adj.mp hv) w hw))]

/-- If `v` has indegree `0` in a finite digraph `D`, then any king `x` of `D` must equal `v`. -/
theorem IsTournament.eq_of_isKing_of_inDegree_eq_zero [Fintype V] {D : Digraph V} {v x : V}
    (hv : D.inDegree v = 0) (hx : D.IsKing x) : x = v := by
  have hno := inDegree_eq_zero_iff.mp hv
  rcases hx v with rfl | hxv | ⟨u, _, huv⟩
  exacts [rfl, (hno x hxv).elim, (hno u huv).elim]

/-- **In-neighborhood king-lifting**: in any tournament `D` on an arbitrary type `V`, a king `q` of
the induced tournament `D.induce (D.inNeighborSet k)` is also a king of `D`. -/
theorem IsTournament.isKing_of_isKing_induce_inNeighborSet {D : Digraph V} (hD : D.IsTournament)
    {k : V} {q : D.inNeighborSet k} (hq : (D.induce (D.inNeighborSet k)).IsKing q) :
    D.IsKing q.1 := by
  intro w
  by_cases hwk_eq : w = k
  · exact .inr (.inl (hwk_eq ▸ q.2))
  by_cases hwk : D.Adj w k
  · rcases hq ⟨w, hwk⟩ with heq | hadj | ⟨u, hqu, huw⟩
    exacts [.inl (congrArg Subtype.val heq), .inr (.inl (induce_adj.mp hadj)),
      .inr (.inr ⟨u.1, induce_adj.mp hqu, induce_adj.mp huw⟩)]
  · exact .inr (.inr ⟨k, q.2, (hD.adj_iff_not_adj (Ne.symm hwk_eq)).mpr hwk⟩)

/-- **Maurer's three-kings theorem**: if every vertex of a finite nonempty tournament `D` has
positive indegree, then `D` possesses at least three pairwise distinct kings. -/
theorem IsTournament.exists_three_isKing_of_forall_inDegree_pos [Fintype V] [Nonempty V]
    {D : Digraph V} (hD : D.IsTournament) (hpos : ∀ v : V, 0 < D.inDegree v) :
    ∃ k₁ k₂ k₃ : V, k₁ ≠ k₂ ∧ k₁ ≠ k₃ ∧ k₂ ≠ k₃ ∧ D.IsKing k₁ ∧ D.IsKing k₂ ∧ D.IsKing k₃ := by
  classical
  obtain ⟨k₁, hk₁⟩ := hD.exists_isKing
  have hne₁ : Nonempty (D.inNeighborSet k₁) :=
    let ⟨u, hu⟩ := inDegree_pos_iff.mp (hpos k₁); ⟨⟨u, hu⟩⟩
  obtain ⟨q₂, hq₂⟩ := (hD.induce (D.inNeighborSet k₁)).exists_isKing
  have hk₂ : D.IsKing q₂.1 := hD.isKing_of_isKing_induce_inNeighborSet hq₂
  have hne₂ : Nonempty (D.inNeighborSet q₂.1) :=
    let ⟨u, hu⟩ := inDegree_pos_iff.mp (hpos q₂.1); ⟨⟨u, hu⟩⟩
  obtain ⟨q₃, hq₃⟩ := (hD.induce (D.inNeighborSet q₂.1)).exists_isKing
  have hk₁₃ : k₁ ≠ q₃.1 := fun heq ↦
    hD.isOriented.not_adj_symm q₂.2 (Eq.ndrec (motive := fun z ↦ D.Adj z q₂.1) q₃.2 heq.symm)
  exact ⟨k₁, q₂.1, q₃.1, (hD.isLoopless.ne_of_adj q₂.2).symm, hk₁₃,
    (hD.isLoopless.ne_of_adj q₃.2).symm, hk₁, hk₂,
    hD.isKing_of_isKing_induce_inNeighborSet hq₃⟩

/-- **Absence of two-king finite tournaments**: no tournament on a finite vertex type possesses
precisely `2` kings. -/
theorem IsTournament.ncard_isKing_ne_two [Finite V] {D : Digraph V} (hD : D.IsTournament) :
    {v : V | D.IsKing v}.ncard ≠ 2 := by
  cases nonempty_fintype V
  by_cases hne : Nonempty V
  · by_cases hzero : ∃ v : V, D.inDegree v = 0
    · obtain ⟨v, hv⟩ := hzero
      have heq : {x : V | D.IsKing x} = {v} := Set.ext fun x ↦
        ⟨IsTournament.eq_of_isKing_of_inDegree_eq_zero hv,
          fun hx ↦ hx.symm ▸ hD.isKing_of_inDegree_eq_zero hv⟩
      rw [heq, Set.ncard_singleton]; decide
    · push Not at hzero
      obtain ⟨k₁, k₂, k₃, hk₁₂, hk₁₃, hk₂₃, hk₁, hk₂, hk₃⟩ :=
        hD.exists_three_isKing_of_forall_inDegree_pos fun v ↦ Nat.pos_of_ne_zero (hzero v)
      have hsub : ({k₁, k₂, k₃} : Set V) ⊆ {v : V | D.IsKing v} := by
        rintro x (rfl | rfl | rfl) <;> assumption
      have hle : ({k₁, k₂, k₃} : Set V).ncard ≤ {v : V | D.IsKing v}.ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_insert_of_notMem (by simp [hk₁₂, hk₁₃]),
        Set.ncard_insert_of_notMem (by simp [hk₂₃]), Set.ncard_singleton] at hle
      omega
  · rw [not_nonempty_iff] at hne
    rw [Set.eq_empty_of_isEmpty {v : V | D.IsKing v}, Set.ncard_empty]; decide

end KingsAndMaurer

/-! ### 3. Rédei's Hamiltonian Path Theorem and the Moon–Camion Theorem -/

section RedeiAndMoonCamion
variable {V : Type*}

/-- Insert a fresh vertex `x ∉ l` into a directed chain `l` of a tournament `D`. -/
private lemma insert_into_chain {D : Digraph V} (hD : D.IsTournament) {x : V} :
    ∀ (l : List V), l.IsChain D.Adj → x ∉ l →
      ∃ l' : List V, l'.Perm (x :: l) ∧ l'.IsChain D.Adj ∧ (l'.head? = some x ∨ l'.head? = l.head?)
  | [], _, _ => ⟨[x], .refl _, List.isChain_singleton x, .inl rfl⟩
  | y :: ys, hl, hx => by
    have hxy_ne : x ≠ y := fun heq ↦ hx (List.mem_cons.mpr (.inl heq))
    by_cases hxy : D.Adj x y
    · exact ⟨x :: y :: ys, .refl _, List.isChain_cons_cons.mpr ⟨hxy, hl⟩, .inl rfl⟩
    · have hyx : D.Adj y x := (hD.adj_iff_not_adj hxy_ne.symm).mpr hxy
      obtain ⟨ys', hperm, hchain, hhead⟩ :=
        insert_into_chain hD ys hl.tail fun hmem ↦ hx (List.mem_cons_of_mem y hmem)
      refine ⟨y :: ys', (hperm.cons y).trans (List.Perm.swap x y ys), ?_, .inr rfl⟩
      rcases ys' with _ | ⟨z, zs⟩
      · exact (List.not_mem_nil (hperm.symm.subset List.mem_cons_self)).elim
      · refine List.isChain_cons_cons.mpr ⟨?_, hchain⟩
        rcases hhead with hzx | hzy
        · injection hzx with hzx'; exact hzx' ▸ hyx
        · cases ys with
          | nil => injection hzy
          | cons w ws => injection hzy with hzw; exact hzw ▸ (List.isChain_cons_cons.mp hl).1

/-- Permute any duplicate-free list in a tournament `D` into a directed chain. -/
private lemma exists_perm_isChain_of_nodup {D : Digraph V} (hD : D.IsTournament) :
    ∀ (s : List V), s.Nodup → ∃ l : List V, l.Perm s ∧ l.IsChain D.Adj
  | [], _ => ⟨[], .refl _, List.IsChain.nil⟩
  | x :: xs, hnodup => by
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnodup
    obtain ⟨l, hperm, hchain⟩ := exists_perm_isChain_of_nodup hD xs hxs
    obtain ⟨l', hperm', hchain', -⟩ :=
      insert_into_chain hD l hchain fun hmem ↦ hx (hperm.subset hmem)
    exact ⟨l', hperm'.trans (hperm.cons x), hchain'⟩

/-- **Rédei's Hamiltonian chain theorem**: every tournament `D` on a finite vertex type `V` admits
a duplicate-free list visiting every vertex of `V` with consecutive vertices adjacent in `D`. -/
theorem IsTournament.exists_hamiltonian_chain [Fintype V] {D : Digraph V} (hD : D.IsTournament) :
    ∃ l : List V, l.Nodup ∧ (∀ v : V, v ∈ l) ∧ l.length = Fintype.card V ∧ l.IsChain D.Adj := by
  obtain ⟨l, hperm, hchain⟩ :=
    exists_perm_isChain_of_nodup hD (Finset.univ : Finset V).toList (Finset.nodup_toList _)
  exact ⟨l, hperm.nodup_iff.mpr (Finset.nodup_toList _),
    fun v ↦ hperm.symm.subset (Finset.mem_toList.mpr (Finset.mem_univ v)),
    hperm.length_eq.trans (Finset.length_toList _), hchain⟩

/-- **Rédei's Hamiltonian path theorem**: every tournament `D` on a finite nonempty vertex type `V`
admits a simple directed path `p` visiting every vertex of `V` (so `p.length + 1 = Fintype.card V`).
-/
theorem IsTournament.exists_hamiltonian_path [Fintype V] [Nonempty V] {D : Digraph V}
    (hD : D.IsTournament) :
    ∃ (s t : V) (p : TauCeti.ArrowWalk D.AdjHom s t),
      p.IsPath ∧ (∀ v : V, v ∈ p.vertices) ∧ p.length + 1 = Fintype.card V := by
  obtain ⟨l, hnodup, hmem, hlen, hchain⟩ := hD.exists_hamiltonian_chain
  have hl_ne : l ≠ [] := fun hnil ↦
    @Fintype.card_ne_zero V _ _ (by simpa [hnil] using hlen.symm)
  let s := l.head hl_ne
  let t := l.getLast hl_ne
  let p : TauCeti.ArrowWalk D.AdjHom s t :=
    (D.arrowWalkEquiv s t).symm ⟨l, hchain, List.head?_eq_some_head hl_ne,
      List.getLast?_eq_some_getLast hl_ne⟩
  have hpv : p.vertices = l := vertices_arrowWalkEquiv_symm_apply _
  have hvlen : p.vertices.length = p.length + 1 :=
    @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ s t p
  rw [hpv, hlen] at hvlen
  exact ⟨s, t, p, (TauCeti.ArrowWalk.isPath_def p).mpr (hpv ▸ hnodup),
    fun v ↦ hpv ▸ hmem v, hvlen.symm⟩

/-- In a strongly connected digraph `D`, every proper nonempty vertex cut `C` (`s ∈ C`, `t ∉ C`)
has at least one arc crossing from `C` to `Cᶜ`. -/
private lemma exists_adj_mem_notMem_of_isStronglyConnected {D : Digraph V}
    (hstrong : @Quiver.IsStronglyConnected V ⟨D.AdjHom⟩) {C : Set V} {s t : V}
    (hs : s ∈ C) (ht : t ∉ C) : ∃ x ∈ C, ∃ y ∉ C, D.Adj x y := by
  obtain ⟨p⟩ := hstrong s t
  obtain ⟨x, y, e, -, hx, hy⟩ :=
    TauCeti.ArrowWalk.exists_mem_arrows_source_mem_target_notMem (Q := D.AdjHom) p hs ht
  exact ⟨x, hx, y, hy, e.down⟩

/-- Package a base vertex `v` and interior list `xs` into a `TauCeti.ArrowWalk` cycle at `v`. -/
private lemma exists_isCycle_of_base_list {D : Digraph V} {v : V} {xs : List V}
    (hnodup : (v :: xs).Nodup) (hchain : (v :: (xs ++ [v])).IsChain D.Adj) :
    ∃ c : TauCeti.ArrowWalk D.AdjHom v v, c.IsCycle ∧ c.length = (v :: xs).length := by
  let L : List V := v :: (xs ++ [v])
  have hlast : L.getLast? = some v := by
    change ((v :: xs) ++ [v]).getLast? = some v
    exact List.getLast?_concat
  let c : TauCeti.ArrowWalk D.AdjHom v v := (D.arrowWalkEquiv v v).symm ⟨L, hchain, rfl, hlast⟩
  have hcv : c.vertices = L := vertices_arrowWalkEquiv_symm_apply _
  have hvlen : c.vertices.length = c.length + 1 :=
    @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ v v c
  have hlen : c.length = (v :: xs).length := by
    rw [hcv] at hvlen
    simp only [L, List.length_cons, List.length_append, List.length_nil] at hvlen ⊢
    omega
  refine ⟨c, (TauCeti.ArrowWalk.isCycle_def c).mpr ⟨hlen ▸ Nat.succ_pos _, ?_⟩, hlen⟩
  rw [hcv]
  exact (List.perm_append_singleton v xs).nodup_iff.mpr hnodup

/-- Insert an external vertex `w` into `a :: (ys ++ [b])` where `D.Adj a w` and some vertex of
`ys ++ [b]` fails `D.Adj · w`. -/
private lemma insert_between_adj_not_adj {D : Digraph V} (hD : D.IsTournament) {w b : V} :
    ∀ {a : V} (ys : List V),
      (a :: (ys ++ [b])).IsChain D.Adj →
      (∀ u ∈ a :: (ys ++ [b]), u ≠ w) →
      D.Adj a w →
      (∃ u ∈ ys ++ [b], ¬ D.Adj u w) →
      ∃ ys' : List V, ys'.Perm (w :: ys) ∧ (a :: (ys' ++ [b])).IsChain D.Adj
  | a, [], _, hne, haw, ⟨u, hu, hnuw⟩ => by
    have hub : u = b := by simpa using hu
    subst hub
    have hwu : D.Adj w u := (hD.adj_iff_not_adj (hne u (by simp)).symm).mpr hnuw
    exact ⟨[w], .refl _, List.isChain_cons_cons.mpr ⟨haw, List.isChain_cons_cons.mpr ⟨hwu,
      List.isChain_singleton u⟩⟩⟩
  | a, y :: rest, hchain, hne, haw, ⟨u, hu, hnuw⟩ => by
    obtain ⟨hay, hrest⟩ := List.isChain_cons_cons.mp hchain
    by_cases hyw : D.Adj y w
    · have hu_rest : u ∈ rest ++ [b] :=
        (List.mem_cons.mp hu).resolve_left fun huy ↦ hnuw (huy ▸ hyw)
      obtain ⟨rest', hperm, hchain'⟩ := insert_between_adj_not_adj hD rest hrest
        (fun z hz ↦ hne z (List.mem_cons_of_mem a hz)) hyw ⟨u, hu_rest, hnuw⟩
      exact ⟨y :: rest', (hperm.cons y).trans (List.Perm.swap w y rest),
        List.isChain_cons_cons.mpr ⟨hay, hchain'⟩⟩
    · have hwy : D.Adj w y := (hD.adj_iff_not_adj (hne y (by simp)).symm).mpr hyw
      exact ⟨w :: y :: rest, .refl _,
        List.isChain_cons_cons.mpr ⟨haw, List.isChain_cons_cons.mpr ⟨hwy, hrest⟩⟩⟩

/-- Extend a base-`v` cycle of length `k ≥ 3` (`k < |V|`) to length `k + 1` in a strongly connected
tournament `D`. -/
private lemma extend_base_cycle [Fintype V] {D : Digraph V} (hD : D.IsTournament)
    (hstrong : @Quiver.IsStronglyConnected V ⟨D.AdjHom⟩) {v : V} {xs : List V}
    (hk₃ : 3 ≤ (v :: xs).length) (hlt : (v :: xs).length < Fintype.card V)
    (hnodup : (v :: xs).Nodup) (hchain : (v :: (xs ++ [v])).IsChain D.Adj) :
    ∃ xs' : List V, (v :: xs').length = (v :: xs).length + 1 ∧
      (v :: xs').Nodup ∧ (v :: (xs' ++ [v])).IsChain D.Adj := by
  classical
  let U : Set V := {u | u ∈ v :: xs}
  have hex_out : ∃ w₀, w₀ ∉ U := by
    by_contra hall; push Not at hall
    have hcard_le : Fintype.card V ≤ (v :: xs).length := by
      calc
        Fintype.card V = #(Finset.univ : Finset V) := Finset.card_univ.symm
        _ ≤ #(v :: xs).toFinset :=
          Finset.card_le_card fun x _ ↦ List.mem_toFinset.mpr (hall x)
        _ = (v :: xs).length := List.toFinset_card_of_nodup hnodup
    omega
  obtain ⟨w₀, hw₀⟩ := hex_out
  have hnodup_insert {w : V} (hwU : w ∉ U) : (v :: w :: xs).Nodup := by
    rw [List.nodup_cons, List.nodup_cons]
    exact ⟨fun hmem ↦ (List.mem_cons.mp hmem).elim
        (fun hvw_eq ↦ hwU (hvw_eq ▸ List.mem_cons_self)) (List.nodup_cons.mp hnodup).1,
      fun hw_xs ↦ hwU (List.mem_cons_of_mem v hw_xs), (List.nodup_cons.mp hnodup).2⟩
  by_cases hmixed : ∃ w ∉ U, (∃ u ∈ U, D.Adj u w) ∧ (∃ u' ∈ U, D.Adj w u')
  · obtain ⟨w, hwU, ⟨u, huU, huw⟩, ⟨u', hu'U, hwu'⟩⟩ := hmixed
    have hnu'w : ¬ D.Adj u' w := hD.isOriented.not_adj_symm hwu'
    have hne_all : ∀ z ∈ v :: (xs ++ [v]), z ≠ w := by
      intro z hz heq; subst heq
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hwU List.mem_cons_self
      · rcases List.mem_append.mp hz' with hz_xs | hzv
        · exact hwU (List.mem_cons_of_mem v hz_xs)
        · exact hwU ((List.mem_singleton.mp hzv) ▸ List.mem_cons_self)
    by_cases hvw : D.Adj v w
    · have hu'_xs : u' ∈ xs ++ [v] := List.mem_append_left _ <|
        (List.mem_cons.mp hu'U).resolve_left fun huv_eq ↦ hnu'w (huv_eq ▸ hvw)
      obtain ⟨xs', hperm, hchain'⟩ :=
        insert_between_adj_not_adj hD xs hchain hne_all hvw ⟨u', hu'_xs, hnu'w⟩
      exact ⟨xs', by simp [hperm.length_eq],
        (hperm.cons v).nodup_iff.mpr (hnodup_insert hwU), hchain'⟩
    · have hu_xs : u ∈ xs := (List.mem_cons.mp huU).resolve_left fun huv_eq ↦ hvw (huv_eq ▸ huw)
      obtain ⟨xs₁, xs₂, rfl⟩ := List.append_of_mem hu_xs
      have hsplit : v :: ((xs₁ ++ u :: xs₂) ++ [v]) = (v :: xs₁) ++ (u :: (xs₂ ++ [v])) := by
        simp [List.append_assoc]
      rw [hsplit] at hchain
      obtain ⟨hchain₁, hchain₂, hbound⟩ := List.isChain_append.mp hchain
      obtain ⟨xs₂', hperm₂, hchain₂'⟩ := insert_between_adj_not_adj hD xs₂ hchain₂
        (fun z hz ↦ hne_all z (by rw [hsplit]; exact List.mem_append_right _ hz))
        huw ⟨v, by simp, hvw⟩
      let xs' := xs₁ ++ u :: xs₂'
      have hmid : (xs₁ ++ u :: w :: xs₂).Perm (w :: (xs₁ ++ u :: xs₂)) := by
        simpa [List.append_assoc] using (List.perm_middle (l₁ := xs₁ ++ [u]) (a := w) (l₂ := xs₂))
      have hperm : xs'.Perm (w :: (xs₁ ++ u :: xs₂)) :=
        ((hperm₂.cons u).append_left xs₁).trans hmid
      have hchain' : (v :: (xs' ++ [v])).IsChain D.Adj := by
        have hsplit' : v :: (xs' ++ [v]) = (v :: xs₁) ++ (u :: (xs₂' ++ [v])) := by
          simp [xs', List.append_assoc]
        rw [hsplit']; exact List.isChain_append.mpr ⟨hchain₁, hchain₂', hbound⟩
      exact ⟨xs', by simp [hperm.length_eq],
        (hperm.cons v).nodup_iff.mpr (hnodup_insert hwU), hchain'⟩
  · have hdich : ∀ w ∉ U, (∀ u ∈ U, D.Adj w u) ∨ (∀ u ∈ U, D.Adj u w) := by
      intro w hwU
      by_cases hex_in : ∃ u ∈ U, D.Adj u w
      · refine .inr fun u' hu'U ↦ ?_
        have hu'w_ne : u' ≠ w := fun heq ↦ hwU (heq ▸ hu'U)
        exact (hD.adj_or_adj hu'w_ne).resolve_right fun hwu' ↦
          hmixed ⟨w, hwU, hex_in, ⟨u', hu'U, hwu'⟩⟩
      · push Not at hex_in
        refine .inl fun u huU ↦ ?_
        have hwu_ne : w ≠ u := fun heq ↦ hwU (heq ▸ huU)
        exact (hD.adj_iff_not_adj hwu_ne).mpr (hex_in u huU)
    let Win : Set V := {w | w ∉ U ∧ ∀ u ∈ U, D.Adj w u}
    let Wout : Set V := {w | w ∉ U ∧ ∀ u ∈ U, D.Adj u w}
    have hvU : v ∈ U := List.mem_cons_self
    obtain ⟨u₁, hu₁U, y₀, hy₀U, hu₁y₀⟩ :=
      exists_adj_mem_notMem_of_isStronglyConnected hstrong hvU hw₀
    have hy₀_out : y₀ ∈ Wout := ⟨hy₀U, (hdich y₀ hy₀U).resolve_left fun h ↦
      hD.isOriented.not_adj_symm hu₁y₀ (h u₁ hu₁U)⟩
    obtain ⟨x₀, hx₀U, u₂, hu₂_nc, hx₀u₂⟩ :=
      exists_adj_mem_notMem_of_isStronglyConnected hstrong (C := Uᶜ) hw₀ (fun h ↦ h hvU)
    have hx₀_in : x₀ ∈ Win := ⟨hx₀U, (hdich x₀ hx₀U).resolve_right fun h ↦
      hD.isOriented.not_adj_symm hx₀u₂ (h u₂ (Classical.not_not.mp hu₂_nc))⟩
    have hy₀_not_in : y₀ ∈ Winᶜ := fun hy_in ↦
      hD.isOriented.not_adj_symm (hy₀_out.2 v hvU) (hy_in.2 v hvU)
    obtain ⟨y, hy_not_in, x, hx_not_compl, hyx⟩ :=
      exists_adj_mem_notMem_of_isStronglyConnected hstrong (C := Winᶜ) hy₀_not_in
        (fun h ↦ h hx₀_in)
    have hx_in : x ∈ Win := Classical.not_not.mp hx_not_compl
    have hy_not_U : y ∉ U := fun hyU ↦ hD.isOriented.not_adj_symm hyx (hx_in.2 y hyU)
    have hy_out : y ∈ Wout := ⟨hy_not_U, (hdich y hy_not_U).resolve_left fun hall ↦
      hy_not_in ⟨hy_not_U, hall⟩⟩
    rcases xs with _ | ⟨c₁, _ | ⟨c₂, rest⟩⟩
    · simp at hk₃
    · simp at hk₃
    · refine ⟨y :: x :: c₂ :: rest, by simp, ?_, ?_⟩
      · have hsub_nodup : (v :: c₂ :: rest).Nodup :=
          hnodup.sublist (List.cons_sublist_cons.mpr (List.sublist_cons_self c₁ (c₂ :: rest)))
        have hc₂_sub : ∀ z ∈ c₂ :: rest, z ∈ U :=
          fun z hz ↦ List.mem_cons_of_mem v (List.mem_cons_of_mem c₁ hz)
        rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
        refine ⟨?_, ?_, fun hx_rest ↦ hx_in.1 (hc₂_sub x hx_rest),
          (List.nodup_cons.mp hsub_nodup).2⟩
        · intro hv_mem
          rcases List.mem_cons.mp hv_mem with rfl | hv_mem'
          · exact hy_out.1 hvU
          · rcases List.mem_cons.mp hv_mem' with rfl | hv_rest
            exacts [hx_in.1 hvU, (List.nodup_cons.mp hsub_nodup).1 hv_rest]
        · intro hy_mem
          rcases List.mem_cons.mp hy_mem with rfl | hy_rest
          exacts [hD.isLoopless.not_adj_self y hyx, hy_out.1 (hc₂_sub y hy_rest)]
      · have hc₂U : c₂ ∈ U := List.mem_cons_of_mem v (List.mem_cons_of_mem c₁ List.mem_cons_self)
        exact List.isChain_cons_cons.mpr ⟨hy_out.2 v hvU, List.isChain_cons_cons.mpr ⟨hyx,
          List.isChain_cons_cons.mpr ⟨hx_in.2 c₂ hc₂U,
            (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hchain).2).2⟩⟩⟩

/-- **Moon–Camion vertex-pancyclicity**: in a strongly connected finite tournament `D` with
`3 ≤ Fintype.card V`, every vertex `v` belongs to a simple directed cycle of every length `k`
satisfying `3 ≤ k ≤ Fintype.card V`. -/
theorem IsTournament.exists_isCycle_of_isStronglyConnected [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) (hcard : 3 ≤ Fintype.card V)
    (hstrong : @Quiver.IsStronglyConnected V ⟨D.AdjHom⟩) (v : V) {k : ℕ}
    (hk₃ : 3 ≤ k) (hkV : k ≤ Fintype.card V) :
    ∃ c : TauCeti.ArrowWalk D.AdjHom v v, c.IsCycle ∧ c.length = k := by
  suffices hbase : ∃ xs : List V, (v :: xs).length = k ∧
      (v :: xs).Nodup ∧ (v :: (xs ++ [v])).IsChain D.Adj by
    obtain ⟨xs, hlen, hnodup, hchain⟩ := hbase
    obtain ⟨c, hc, hclen⟩ := exists_isCycle_of_base_list hnodup hchain
    exact ⟨c, hc, hclen.trans hlen⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk₃
  clear hk₃
  induction m with
  | zero =>
    have hex_ne : ∃ u : V, u ≠ v := by
      by_contra hall; push Not at hall
      have hle1 : Fintype.card V ≤ 1 :=
        Fintype.card_le_one_iff.mpr fun a b ↦ (hall a).trans (hall b).symm
      omega
    obtain ⟨u, huv_ne⟩ := hex_ne
    obtain ⟨b₀, hb₀_ne, y₀, hy₀, hb₀y₀⟩ :=
      exists_adj_mem_notMem_of_isStronglyConnected hstrong (C := ({v} : Set V)ᶜ) huv_ne
        (fun h ↦ h rfl)
    have hy₀_eq : y₀ = v := Classical.not_not.mp hy₀
    subst y₀
    have hb₀_notMem : b₀ ∉ insert v (D.outNeighborSet v) := by
      rintro (rfl | hvb₀)
      exacts [hb₀_ne rfl, hD.isOriented.not_adj_symm hb₀y₀ hvb₀]
    obtain ⟨x, hx_mem, y, hy_notMem, hxy⟩ :=
      exists_adj_mem_notMem_of_isStronglyConnected hstrong
        (C := insert v (D.outNeighborSet v)) (Set.mem_insert v _) hb₀_notMem
    have hvx : D.Adj v x := hx_mem.resolve_left fun hxv ↦ hy_notMem (.inr (hxv ▸ hxy))
    have hyv_ne : y ≠ v := fun heq ↦ hy_notMem (by rw [heq]; exact Set.mem_insert v _)
    have hyv : D.Adj y v := (hD.adj_iff_not_adj hyv_ne).mpr fun hvy ↦ hy_notMem (.inr hvy)
    refine ⟨[x, y], rfl, ?_, ?_⟩
    · rw [List.nodup_cons, List.nodup_cons]
      exact ⟨by simp [hD.isLoopless.ne_of_adj hvx, hyv_ne.symm],
        by simp [hD.isLoopless.ne_of_adj hxy], List.nodup_singleton y⟩
    · exact List.isChain_cons_cons.mpr ⟨hvx, List.isChain_cons_cons.mpr ⟨hxy,
        List.isChain_cons_cons.mpr ⟨hyv, List.isChain_singleton v⟩⟩⟩
  | succ m ih =>
    obtain ⟨xs, hlen, hnodup, hchain⟩ := ih (by omega)
    obtain ⟨xs', hlen', hnodup', hchain'⟩ :=
      extend_base_cycle hD hstrong (hlen ▸ Nat.le_add_right 3 m) (hlen ▸ hkV) hnodup hchain
    exact ⟨xs', hlen'.trans (congrArg (· + 1) hlen), hnodup', hchain'⟩

/-- Any digraph containing a Hamiltonian directed cycle is strongly connected. -/
private lemma isStronglyConnected_of_hamiltonian_cycle [Fintype V] {D : Digraph V} {v : V}
    {c : TauCeti.ArrowWalk D.AdjHom v v} (hc : c.IsCycle) (hlen : c.length = Fintype.card V) :
    @Quiver.IsStronglyConnected V ⟨D.AdjHom⟩ := by
  classical
  have hmem_all : ∀ w : V, w ∈ c.vertices := by
    have hvlen : c.vertices.length = c.length + 1 :=
      @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ v v c
    have htail_len : c.vertices.tail.length = Fintype.card V := by
      rw [List.length_tail, hvlen, hlen]; omega
    have hfinset : c.vertices.tail.toFinset = Finset.univ :=
      Finset.eq_univ_of_card _
        ((List.toFinset_card_of_nodup ((TauCeti.ArrowWalk.isCycle_def c).mp hc).2).trans htail_len)
    exact fun w ↦ List.mem_of_mem_tail (List.mem_toFinset.mp (hfinset.symm ▸ Finset.mem_univ w))
  refine (@Quiver.isStronglyConnected_iff V ⟨D.AdjHom⟩).mpr fun x y ↦ ?_
  obtain ⟨_, p₂, -⟩ :=
    @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨D.AdjHom⟩ v v c x (hmem_all x)
  obtain ⟨q₁, _, -⟩ :=
    @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨D.AdjHom⟩ v v c y (hmem_all y)
  exact ⟨TauCeti.ArrowWalk.comp (Q := D.AdjHom) p₂ q₁⟩

/-- **Moon–Camion theorem (vertex-pancyclic form)**: a finite tournament `D` with
`3 ≤ Fintype.card V` is strongly connected if and only if every vertex belongs to a simple directed
cycle of every length `3 ≤ k ≤ Fintype.card V`. -/
theorem IsTournament.isStronglyConnected_iff_forall_exists_isCycle [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) (hcard : 3 ≤ Fintype.card V) :
    @Quiver.IsStronglyConnected V ⟨D.AdjHom⟩ ↔
      ∀ (v : V) (k : ℕ), 3 ≤ k → k ≤ Fintype.card V →
        ∃ c : TauCeti.ArrowWalk D.AdjHom v v, c.IsCycle ∧ c.length = k := by
  refine ⟨fun hstrong v k hk₃ hkV ↦
    hD.exists_isCycle_of_isStronglyConnected hcard hstrong v hk₃ hkV, fun hpancyc ↦ ?_⟩
  obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨c, hc, hlen⟩ := hpancyc v (Fintype.card V) hcard le_rfl
  exact isStronglyConnected_of_hamiltonian_cycle hc hlen

/-- **Moon–Camion theorem (Hamiltonian-cycle form)**: a finite tournament `D` with
`3 ≤ Fintype.card V` is strongly connected if and only if it admits a Hamiltonian directed cycle.
-/
theorem IsTournament.isStronglyConnected_iff_exists_hamiltonian_cycle [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) (hcard : 3 ≤ Fintype.card V) :
    @Quiver.IsStronglyConnected V ⟨D.AdjHom⟩ ↔
      ∃ (v : V) (c : TauCeti.ArrowWalk D.AdjHom v v),
        c.IsCycle ∧ c.length = Fintype.card V := by
  refine ⟨fun hstrong ↦ ?_, fun ⟨v, c, hc, hlen⟩ ↦ isStronglyConnected_of_hamiltonian_cycle hc hlen⟩
  obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨c, hc, hlen⟩ :=
    hD.exists_isCycle_of_isStronglyConnected hcard hstrong v hcard le_rfl
  exact ⟨v, c, hc, hlen⟩

/-- **Moon–Camion theorem (`List.TFAE` summary)**: for a finite tournament `D` with
`3 ≤ Fintype.card V`, strong connectivity, vertex-pancyclicity for all `3 ≤ k ≤ Fintype.card V`,
and existence of a Hamiltonian directed cycle are pairwise equivalent. -/
theorem IsTournament.tfae_isStronglyConnected [Fintype V] {D : Digraph V} (hD : D.IsTournament)
    (hcard : 3 ≤ Fintype.card V) :
    List.TFAE
      [@Quiver.IsStronglyConnected V ⟨D.AdjHom⟩,
        ∀ (v : V) (k : ℕ), 3 ≤ k → k ≤ Fintype.card V →
          ∃ c : TauCeti.ArrowWalk D.AdjHom v v, c.IsCycle ∧ c.length = k,
        ∃ (v : V) (c : TauCeti.ArrowWalk D.AdjHom v v),
          c.IsCycle ∧ c.length = Fintype.card V] := by
  tfae_have 1 ↔ 2 := hD.isStronglyConnected_iff_forall_exists_isCycle hcard
  tfae_have 1 ↔ 3 := hD.isStronglyConnected_iff_exists_hamiltonian_cycle hcard
  tfae_finish

end RedeiAndMoonCamion

/-! ### 4. Landau's Tournament Score Theorem and Nontrivial Witnesses -/

section LandauAndWitnesses

/-- **Landau's tournament score theorem (subset form)**: on a finite vertex type `V`, a function
`d : V → ℕ` is the outdegree function of some tournament on `V` if and only if
`∑ v, d v = (Fintype.card V).choose 2` and `(#S).choose 2 ≤ ∑ v ∈ S, d v` for every `S : Finset V`.
-/
theorem exists_isTournament_outDegree_eq_iff {V : Type*} [Fintype V] (d : V → ℕ) :
    (∃ D : Digraph V, D.IsTournament ∧ ∀ v : V, D.outDegree v = d v) ↔
      ∑ v : V, d v = (Fintype.card V).choose 2 ∧
        ∀ S : Finset V, (#S).choose 2 ≤ ∑ v ∈ S, d v := by
  classical
  simp_rw [isTournament_iff]
  rw [(⊤ : SimpleGraph V).exists_isOrientationOf_outDegree_eq_iff d,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  refine and_congr_right' (forall_congr' fun S ↦ ?_)
  have hcard : #((⊤ : SimpleGraph V).induce (S : Set V)).edgeFinset = (#S).choose 2 := by
    rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card, SimpleGraph.induce_top,
      Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [hcard]

/-- **Landau's tournament score theorem (monotone sequence form)**: for `n : ℕ` and a nondecreasing
sequence `s : Fin n → ℕ`, there exists a tournament on `Fin n` with outdegrees `s` if and only if
`∑ i, s i = n.choose 2` and `k.choose 2 ≤ ∑ i ∈ univ.filter (·.1 < k), s i` for all `k ≤ n`. -/
theorem exists_isTournament_fin_outDegree_eq_iff_of_monotone {n : ℕ} {s : Fin n → ℕ}
    (hs : Monotone s) :
    (∃ D : Digraph (Fin n), D.IsTournament ∧ ∀ i : Fin n, D.outDegree i = s i) ↔
      ∑ i : Fin n, s i = n.choose 2 ∧
        ∀ k : ℕ, k ≤ n →
          k.choose 2 ≤ ∑ i ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k), s i := by
  rw [exists_isTournament_outDegree_eq_iff, Fintype.card_fin]
  have hinit_eq (k : ℕ) (hk : k ≤ n) :
      Finset.univ.filter (fun j : Fin n ↦ j.1 < k) =
        Finset.univ.map ⟨fun i : Fin k ↦ ⟨i.1, i.2.trans_le hk⟩,
          fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
    ext j; simp only [mem_filter, mem_univ, true_and, mem_map]
    exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.2⟩
  refine and_congr_right' ⟨fun hS k hk ↦ ?_, fun hpref S ↦ ?_⟩
  · have hcard_k : #(Finset.univ.filter (fun j : Fin n ↦ j.1 < k)) = k := by
      rw [hinit_eq k hk, Finset.card_map, Finset.card_fin]
    simpa [hcard_k] using hS (Finset.univ.filter (fun j : Fin n ↦ j.1 < k))
  · let k := #S
    have hk : k ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
    let e : Fin k ↪o Fin n := S.orderEmbOfFin rfl
    have hid_le : ∀ (m : ℕ) (hm : m < k), m ≤ (e ⟨m, hm⟩).1 := by
      intro m; induction m with
      | zero => intro hm; exact Nat.zero_le (e ⟨0, hm⟩).1
      | succ m ih =>
        intro hm
        have hm' : m < k := Nat.lt_of_succ_lt hm
        exact Nat.succ_le_of_lt
          (Nat.lt_of_le_of_lt (ih hm') (e.strictMono (Nat.lt_succ_self m)))
    have hmap_S : Finset.univ.map e.toEmbedding = S := by
      ext x; simp only [mem_map, mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ Finset.orderEmbOfFin_mem S rfl i,
        fun hx ↦ Set.mem_range.mp ((Finset.range_orderEmbOfFin S rfl).symm ▸ Finset.mem_coe.mpr hx)⟩
    calc
      (#S).choose 2 = k.choose 2 := rfl
      _ ≤ ∑ i ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k), s i := hpref k hk
      _ = ∑ i : Fin k, s ⟨i.1, i.2.trans_le hk⟩ := by rw [hinit_eq k hk, Finset.sum_map]; rfl
      _ ≤ ∑ i : Fin k, s (e i) :=
        Finset.sum_le_sum fun i _ ↦ hs (Fin.le_iff_val_le_val.mpr (hid_le i.1 i.2))
      _ = ∑ v ∈ S, s v := by rw [← hmap_S, Finset.sum_map]; rfl

/-- Nontrivial positive and negative witnesses on `Fin 2` for `IsTournament` and `IsKing`. -/
theorem exists_fin_two_isTournament_and_not_isTournament :
    (∃ D : Digraph (Fin 2), D.IsTournament ∧ ∃ v w : Fin 2, D.IsKing v ∧ ¬ D.IsKing w) ∧
      ∃ E : Digraph (Fin 2), ¬ E.IsTournament := by
  have hin0 : (ofLinearOrder (inferInstance : LinearOrder (Fin 2))).inDegree 0 = 0 :=
    inDegree_eq_zero_iff.mpr fun w hw ↦ Nat.not_lt_zero w.1 hw
  refine ⟨⟨ofLinearOrder inferInstance, isTournament_ofLinearOrder _, 0, 1,
    (isTournament_ofLinearOrder (inferInstance : LinearOrder (Fin 2))).isKing_of_inDegree_eq_zero
      hin0, fun h1 ↦ Fin.zero_ne_one (IsTournament.eq_of_isKing_of_inDegree_eq_zero hin0 h1).symm⟩,
    ⟨⊥, fun h ↦ (h.adj_or_adj Fin.zero_ne_one).elim id id⟩⟩

/-- The cyclic `3`-tournament `0 → 1 → 2 → 0` on `Fin 3`. -/
def cycTournamentFinThree : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0)

/-- Definitional unfolding of `Digraph.cycTournamentFinThree`. -/
lemma cycTournamentFinThree_def :
    cycTournamentFinThree =
      ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0)⟩ := rfl

/-- Adjacency characterization for `Digraph.cycTournamentFinThree`. -/
@[simp, grind =] theorem cycTournamentFinThree_adj (u v : Fin 3) :
    cycTournamentFinThree.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) := .rfl

/-- Decidable adjacency instance for `cycTournamentFinThree`. -/
instance instDecidableRelCycTournamentFinThreeAdj : DecidableRel cycTournamentFinThree.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0)))

/-- `cycTournamentFinThree` is a tournament on `Fin 3`. -/
theorem isTournament_cycTournamentFinThree : cycTournamentFinThree.IsTournament := by
  rw [isTournament_iff_isLoopless_and_forall_ne, isLoopless_iff]
  refine ⟨by decide, fun u v hne ↦ ?_⟩
  fin_cases u <;> fin_cases v <;> simp_all

/-- `cycTournamentFinThree` is not transitive (`0 → 1 → 2` without `0 → 2`). -/
theorem not_isTrans_cycTournamentFinThree : ¬ IsTrans (Fin 3) cycTournamentFinThree.Adj := by
  intro htrans
  have h02 : cycTournamentFinThree.Adj 0 2 := htrans.trans 0 1 2 (by decide) (by decide)
  revert h02; decide

/-- Every vertex of `cycTournamentFinThree` is a king. -/
theorem isKing_cycTournamentFinThree (v : Fin 3) : cycTournamentFinThree.IsKing v := by
  rw [isKing_iff]; intro w; fin_cases v <;> fin_cases w <;> decide

/-- `cycTournamentFinThree` is strongly connected. -/
theorem isStronglyConnected_cycTournamentFinThree :
    @Quiver.IsStronglyConnected (Fin 3) ⟨cycTournamentFinThree.AdjHom⟩ := by
  rw [cycTournamentFinThree.isStronglyConnected_iff]
  intro u v; fin_cases u <;> fin_cases v
  · exact .refl
  · exact ReflTransGen.single (by decide)
  · exact (ReflTransGen.single (b := 1) (by decide)).tail (by decide)
  · exact (ReflTransGen.single (b := 2) (by decide)).tail (by decide)
  · exact .refl
  · exact ReflTransGen.single (by decide)
  · exact ReflTransGen.single (by decide)
  · exact (ReflTransGen.single (b := 0) (by decide)).tail (by decide)
  · exact .refl

/-- Combined `[Nontrivial]` witness on `Fin 3`: `cycTournamentFinThree` is a strongly connected,
non-transitive tournament in which all `3` vertices are kings. -/
theorem exists_fin_three_cyclic_tournament :
    ∃ D : Digraph (Fin 3), D.IsTournament ∧ ¬ IsTrans (Fin 3) D.Adj ∧
      (∀ v : Fin 3, D.IsKing v) ∧ @Quiver.IsStronglyConnected (Fin 3) ⟨D.AdjHom⟩ :=
  ⟨cycTournamentFinThree, isTournament_cycTournamentFinThree, not_isTrans_cycTournamentFinThree,
    isKing_cycTournamentFinThree, isStronglyConnected_cycTournamentFinThree⟩

end LandauAndWitnesses
end Digraph
