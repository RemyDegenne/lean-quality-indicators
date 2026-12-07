module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangyu Guo, Ajay Bansal, "CaVE: A
   Constraint Storage Approach to Handling Integrity Constraints", arXiv:2607.21207,
   https://arxiv.org/abs/2607.21207, DOI: https://doi.org/10.4204/EPTCS.450.32. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21207.CaVE
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Find
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Function.Iterate

/-!
# Section 5.2.1: Hamiltonian Cycle Encoding in CaVE

Formalization of the Hamiltonian Cycle combinatorial search encoding in Section 5.2.1
(`main.tex:554–623`) of Xiangyu Guo and Ajay Bansal, *"CaVE: A Constraint Storage Approach to
Handling Integrity Constraints"* (`arXiv:2607.21207`, `main.tex`).

## Main definitions

- `HamPred`, `hamArity`, `HamVar`: signature and variables for the `airport`, `fly`, `buy`,
  `free`, and `reachable` predicates (`main.tex:567–585`).
- `hamProgram`: the grounded normal logic program for an arbitrary finite directed graph
  `G : Digraph V` and starting vertex `start : V` (`main.tex:567–584`).
- `hamOutDegHandler`, `hamInDegHandler`, `hamReachHandler`: the three CaVE constraint handlers
  enforcing out-degree `≤ 1`, in-degree `≤ 1`, and universal reachability from `start`
  (`main.tex:579–580, 585`).
- `IsDirectedHamiltonianCycle`: a single-cycle permutation `f : Equiv.Perm V` following edges
  of `G` and visiting every vertex from `start`.
- `Airport`, `sampleAirportDigraph`: concrete 6-airport digraph witnessing the paper's valid and
  invalid travel plans (`main.tex:593–612`).

## Main results

- `hamProgram_isStableModel_iff`: unconstrained stable models of `hamProgram G start` correspond
  1-to-1 with subgraphs `B ⊆ G.Adj` (confirming `2^|E|` combinations, `main.tex:572`).
- `hamProgram_cave_stableModel_iff`: constrained stable models of `hamProgram G start` satisfying
  the three CaVE constraint handlers (equivalently, their grounded propositional integrity
  constraints) correspond 1-to-1 with directed Hamiltonian cycles of `G`.
- `isHamiltonian_of_directedHamiltonianCycle`: bridge showing that on any `SimpleGraph V` with
  `3 ≤ Fintype.card V`, every directed Hamiltonian cycle from the CaVE encoding yields a
  `SimpleGraph.IsHamiltonian` witness.
- `sampleAirport_valid_tours` and `sampleAirport_invalid_tour`: concrete verification of the
  6-airport queries in `main.tex:593–612`.
-/

public section

namespace Papers.arxiv_2607_21207

universe u

/-! ### Signature, normal program, and CaVE constraints (`main.tex:567–586`) -/

/-- Predicate symbols of the Hamiltonian cycle encoding (`main.tex:567–585`). -/
inductive HamPred : Type where
  | airport
  | fly
  | buy
  | free
  | reachable
  deriving DecidableEq

/-- Predicate arities for `HamPred`. -/
@[expose]
def hamArity : HamPred → ℕ
  | .airport => 1
  | .fly => 2
  | .buy => 2
  | .free => 2
  | .reachable => 1

/-- Variables `{u, v, x, y}` used in the Hamiltonian cycle CaVE constraints (`main.tex:579–585`). -/
inductive HamVar : Type where
  | u | v | x | y
  deriving DecidableEq

/-- Helper for 1-argument ground/term tuples. -/
@[expose]
def arg1 {α : Type*} (a : α) : Fin 1 → α := fun _ ↦ a

/-- Helper for 2-argument ground/term tuples. -/
@[expose]
def arg2 {α : Type*} (a b : α) : Fin 2 → α
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b

/-- Ground atom constructor `airport(v)`. -/
def hamAirport {V : Type u} (v : V) : GroundAtom HamPred hamArity V :=
  ⟨.airport, arg1 v⟩

/-- Ground atom constructor `fly(u, v)`. -/
def hamFly {V : Type u} (u v : V) : GroundAtom HamPred hamArity V :=
  ⟨.fly, arg2 u v⟩

/-- Ground atom constructor `buy(u, v)`. -/
def hamBuy {V : Type u} (u v : V) : GroundAtom HamPred hamArity V :=
  ⟨.buy, arg2 u v⟩

/-- Ground atom constructor `free(u, v)`. -/
def hamFree {V : Type u} (u v : V) : GroundAtom HamPred hamArity V :=
  ⟨.free, arg2 u v⟩

/-- Ground atom constructor `reachable(v)`. -/
def hamReachable {V : Type u} (v : V) : GroundAtom HamPred hamArity V :=
  ⟨.reachable, arg1 v⟩

private lemma hamFly_inj {V : Type u} {u₁ v₁ u₂ v₂ : V}
    (h : hamFly u₁ v₁ = hamFly u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  have hargs : arg2 u₁ v₁ = arg2 u₂ v₂ := by injection h
  exact ⟨congrFun hargs ⟨0, by decide⟩, congrFun hargs ⟨1, by decide⟩⟩

private lemma hamBuy_inj {V : Type u} {u₁ v₁ u₂ v₂ : V}
    (h : hamBuy u₁ v₁ = hamBuy u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  have hargs : arg2 u₁ v₁ = arg2 u₂ v₂ := by injection h
  exact ⟨congrFun hargs ⟨0, by decide⟩, congrFun hargs ⟨1, by decide⟩⟩

private lemma hamFree_inj {V : Type u} {u₁ v₁ u₂ v₂ : V}
    (h : hamFree u₁ v₁ = hamFree u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  have hargs : arg2 u₁ v₁ = arg2 u₂ v₂ := by injection h
  exact ⟨congrFun hargs ⟨0, by decide⟩, congrFun hargs ⟨1, by decide⟩⟩

/-- The grounded normal logic program for the Hamiltonian Cycle encoding (`main.tex:567–584`) on a
finite directed graph `G : Digraph V` with starting vertex `start : V` (representing `'DFW`). -/
def hamProgram {V : Type u} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (start : V) :
    NormalProgram (GroundAtom HamPred hamArity V) :=
  let airportClauses : Finset (NormalClause (GroundAtom HamPred hamArity V)) :=
    Finset.univ.image fun v ↦ ⟨hamAirport v, [], []⟩
  let flyClauses :=
    (Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2).image
      fun p ↦ ⟨hamFly p.1 p.2, [], []⟩
  let buyClauses :=
    Finset.univ.image fun p : V × V ↦
      ⟨hamBuy p.1 p.2, [hamAirport p.1, hamAirport p.2, hamFly p.1 p.2], [hamFree p.1 p.2]⟩
  let freeClauses :=
    Finset.univ.image fun p : V × V ↦
      ⟨hamFree p.1 p.2, [hamAirport p.1, hamAirport p.2, hamFly p.1 p.2], [hamBuy p.1 p.2]⟩
  let reachBase :=
    Finset.univ.image fun v : V ↦ ⟨hamReachable v, [hamBuy start v], []⟩
  let reachStep :=
    Finset.univ.image fun p : V × V ↦
      ⟨hamReachable p.2, [hamAirport p.1, hamBuy p.1 p.2, hamReachable p.1], []⟩
  airportClauses ∪ flyClauses ∪ buyClauses ∪ freeClauses ∪ reachBase ∪ reachStep

/-- CaVE constraint 1 (`main.tex:579`): no airport has two distinct outgoing purchased flights,
`(constrainto [(buy u v) (buy x y)] [(eq? x u) (not (eq? v y))])`. -/
def hamOutDegHandler {V : Type u} [DecidableEq V] :
    ConstraintHandler HamPred hamArity V HamVar where
  posEmitters :=
    [⟨.buy, arg2 (.var .u) (.var .v)⟩, ⟨.buy, arg2 (.var .x) (.var .y)⟩]
  negEmitters := []
  posVerifiers := [Verifier.eq .x .u]
  negVerifiers := [Verifier.eq .v .y]

/-- CaVE constraint 2 (`main.tex:580`): no airport has two distinct incoming purchased flights,
`(constrainto [(buy u v) (buy x y)] [(not (eq? x u)) (eq? v y)])`. -/
def hamInDegHandler {V : Type u} [DecidableEq V] :
    ConstraintHandler HamPred hamArity V HamVar where
  posEmitters :=
    [⟨.buy, arg2 (.var .u) (.var .v)⟩, ⟨.buy, arg2 (.var .x) (.var .y)⟩]
  negEmitters := []
  posVerifiers := [Verifier.eq .v .y]
  negVerifiers := [Verifier.eq .x .u]

/-- CaVE constraint 3 (`main.tex:585`): every airport must be reachable from `start`,
`(constrainto [(airport u) (noto (reachable v))] [(eq? u v)])`. -/
def hamReachHandler {V : Type u} [DecidableEq V] :
    ConstraintHandler HamPred hamArity V HamVar where
  posEmitters := [⟨.airport, arg1 (.var .u)⟩]
  negEmitters := [⟨.reachable, arg1 (.var .v)⟩]
  posVerifiers := [Verifier.eq .u .v]
  negVerifiers := []

/-- Grounded finite integrity constraint set produced by grounding all three CaVE handlers via
`ConstraintHandler.groundAll`. -/
def hamGroundedConstraints {V : Type u} [Fintype V] [DecidableEq V] (start : V) :
    Finset (IntegrityConstraint (GroundAtom HamPred hamArity V)) :=
  hamOutDegHandler.groundAll (fun _ ↦ Finset.univ) start ∪
  hamInDegHandler.groundAll (fun _ ↦ Finset.univ) start ∪
  hamReachHandler.groundAll (fun _ ↦ Finset.univ) start

/-- Canonical Herbrand interpretation associated to a chosen edge subset `B : V → V → Prop` of a
digraph `G : Digraph V` with starting vertex `start`. -/
def hamModel {V : Type u} (G : Digraph V) (start : V) (B : V → V → Prop) :
    Set (GroundAtom HamPred hamArity V) :=
  {a | match a with
    | ⟨.airport, _⟩ => True
    | ⟨.fly, args⟩ => G.Adj (args ⟨0, by decide⟩) (args ⟨1, by decide⟩)
    | ⟨.buy, args⟩ => B (args ⟨0, by decide⟩) (args ⟨1, by decide⟩)
    | ⟨.free, args⟩ =>
        G.Adj (args ⟨0, by decide⟩) (args ⟨1, by decide⟩) ∧
        ¬ B (args ⟨0, by decide⟩) (args ⟨1, by decide⟩)
    | ⟨.reachable, args⟩ => Relation.TransGen B start (args ⟨0, by decide⟩)}

/-! ### Exact characterization of unconstrained stable models (`main.tex:572`) -/

private lemma mem_hamProgram_cases {V : Type u} [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] {start : V}
    {c : NormalClause (GroundAtom HamPred hamArity V)}
    (hc : c ∈ hamProgram G start) :
    (∃ v, c = ⟨hamAirport v, [], []⟩) ∨
    (∃ u v, G.Adj u v ∧ c = ⟨hamFly u v, [], []⟩) ∨
    (∃ u v, c = ⟨hamBuy u v, [hamAirport u, hamAirport v, hamFly u v], [hamFree u v]⟩) ∨
    (∃ u v, c = ⟨hamFree u v, [hamAirport u, hamAirport v, hamFly u v], [hamBuy u v]⟩) ∨
    (∃ v, c = ⟨hamReachable v, [hamBuy start v], []⟩) ∨
    (∃ u v, c = ⟨hamReachable v, [hamAirport u, hamBuy u v, hamReachable u], []⟩) := by
  unfold hamProgram at hc
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and] at hc
  rcases hc with (((((⟨v, rfl⟩ | ⟨⟨u, v⟩, hadj, rfl⟩) | ⟨⟨u, v⟩, rfl⟩) |
    ⟨⟨u, v⟩, rfl⟩) | ⟨v, rfl⟩) | ⟨⟨u, v⟩, rfl⟩)
  · exact Or.inl ⟨v, rfl⟩
  · exact Or.inr (Or.inl ⟨u, v, hadj, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨u, v, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨u, v, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, v, rfl⟩))))

private lemma airport_mem_hamProgram {V : Type u} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (start v : V) :
    ⟨hamAirport v, [], []⟩ ∈ hamProgram G start := by
  unfold hamProgram
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨v, rfl⟩))))

private lemma fly_mem_hamProgram {V : Type u} [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] (start : V) {u v : V} (hadj : G.Adj u v) :
    ⟨hamFly u v, [], []⟩ ∈ hamProgram G start := by
  unfold hamProgram
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨(u, v), hadj, rfl⟩))))

private lemma buy_mem_hamProgram {V : Type u} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (start u v : V) :
    ⟨hamBuy u v, [hamAirport u, hamAirport v, hamFly u v], [hamFree u v]⟩ ∈
      hamProgram G start := by
  unfold hamProgram
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inl (Or.inl (Or.inl (Or.inr ⟨(u, v), rfl⟩)))

private lemma free_mem_hamProgram {V : Type u} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (start u v : V) :
    ⟨hamFree u v, [hamAirport u, hamAirport v, hamFly u v], [hamBuy u v]⟩ ∈
      hamProgram G start := by
  unfold hamProgram
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inl (Or.inl (Or.inr ⟨(u, v), rfl⟩))

private lemma reachBase_mem_hamProgram {V : Type u} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (start v : V) :
    ⟨hamReachable v, [hamBuy start v], []⟩ ∈ hamProgram G start := by
  unfold hamProgram
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inl (Or.inr ⟨v, rfl⟩)

private lemma reachStep_mem_hamProgram {V : Type u} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (start u v : V) :
    ⟨hamReachable v, [hamAirport u, hamBuy u v, hamReachable u], []⟩ ∈
      hamProgram G start := by
  unfold hamProgram
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inr ⟨(u, v), rfl⟩

/-- Unconstrained stable models of `hamProgram G start` correspond 1-to-1 with subgraphs
`B ⊆ G.Adj` (`main.tex:572`). -/
theorem hamProgram_isStableModel_iff {V : Type u} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (start : V)
    (M : Set (GroundAtom HamPred hamArity V)) :
    IsStableModel (hamProgram G start) M ↔
      ∃ B : V → V → Prop, (∀ u v, B u v → G.Adj u v) ∧ M = hamModel G start B := by
  constructor
  · intro hM
    let B : V → V → Prop := fun u v ↦ hamBuy u v ∈ M
    have hAir : ∀ v, hamAirport v ∈ M := fun v ↦
      hM.satisfies_clause (airport_mem_hamProgram G start v) (by simp) (by simp)
    have hFly : ∀ u v, hamFly u v ∈ M ↔ G.Adj u v := by
      intro u v
      constructor
      · intro hf
        rcases hM.exists_support hf with ⟨c, hc, hhead, _, _⟩
        rcases mem_hamProgram_cases hc with ⟨_, rfl⟩ | ⟨u', v', hadj, rfl⟩ | ⟨_, _, rfl⟩ |
          ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩
        · cases hhead
        · rcases hamFly_inj hhead with ⟨rfl, rfl⟩
          exact hadj
        · cases hhead
        · cases hhead
        · cases hhead
        · cases hhead
      · intro hadj
        exact hM.satisfies_clause (fly_mem_hamProgram start hadj) (by simp) (by simp)
    have hBsub : ∀ u v, B u v → G.Adj u v := by
      intro u v hbuv
      rcases hM.exists_support hbuv with ⟨c, hc, hhead, hpos, _⟩
      rcases mem_hamProgram_cases hc with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨u', v', rfl⟩ |
        ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩
      · cases hhead
      · cases hhead
      · rcases hamBuy_inj hhead with ⟨rfl, rfl⟩
        exact (hFly u' v').mp (hpos (hamFly u' v') (by simp))
      · cases hhead
      · cases hhead
      · cases hhead
    have hFree : ∀ u v, hamFree u v ∈ M ↔ G.Adj u v ∧ ¬ B u v := by
      intro u v
      constructor
      · intro hf
        rcases hM.exists_support hf with ⟨c, hc, hhead, hpos, hneg⟩
        rcases mem_hamProgram_cases hc with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ |
          ⟨u', v', rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩
        · cases hhead
        · cases hhead
        · cases hhead
        · rcases hamFree_inj hhead with ⟨rfl, rfl⟩
          exact ⟨(hFly u' v').mp (hpos (hamFly u' v') (by simp)), hneg (hamBuy u' v') (by simp)⟩
        · cases hhead
        · cases hhead
      · rintro ⟨hadj, hnb⟩
        refine hM.satisfies_clause (free_mem_hamProgram G start u v) ?_ ?_
        · intro b hb
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl | rfl
          · exact hAir u
          · exact hAir v
          · exact (hFly u v).mpr hadj
        · intro b hb
          simp only [List.mem_singleton] at hb
          subst hb
          exact hnb
    have hReach : ∀ v, hamReachable v ∈ M ↔ Relation.TransGen B start v := by
      intro v
      constructor
      · intro hr
        let I : Set (GroundAtom HamPred hamArity V) :=
          {a | a ∈ M ∧ match a with
            | ⟨.reachable, args⟩ => Relation.TransGen B start (args ⟨0, by decide⟩)
            | _ => True}
        have hmod : IsDefiniteModel (reduct (hamProgram G start) M) I := by
          rw [isDefiniteModel_reduct_iff]
          intro c hc hneg hbody
          have hposM : ∀ b ∈ c.posBody, b ∈ M := fun b hb ↦ (hbody b hb).1
          have hheadM : c.head ∈ M := hM.satisfies_clause hc hposM hneg
          refine ⟨hheadM, ?_⟩
          rcases mem_hamProgram_cases hc with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ |
            ⟨_, _, rfl⟩ | ⟨w, rfl⟩ | ⟨u, w, rfl⟩
          · trivial
          · trivial
          · trivial
          · trivial
          · exact Relation.TransGen.single (hposM (hamBuy start w) (by simp))
          · have hbuw : B u w := hposM (hamBuy u w) (by simp)
            have hru : Relation.TransGen B start u := (hbody (hamReachable u) (by simp)).2
            exact Relation.TransGen.tail hru hbuw
        have hle : M ⊆ I := by
          have hEq : M = leastModel (reduct (hamProgram G start) M) := (isStableModel_iff).mp hM
          rw [hEq]
          exact leastModel_le_of_isDefiniteModel hmod
        exact (hle hr).2
      · intro htr
        induction htr with
        | single hbu =>
          exact hM.satisfies_clause (reachBase_mem_hamProgram G start _)
            (by simpa using hbu) (by simp)
        | @tail u w _ hbuw ih =>
          refine hM.satisfies_clause (reachStep_mem_hamProgram G start u w) ?_ (by simp)
          intro b hb
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl | rfl
          · exact hAir u
          · exact hbuw
          · exact ih
    refine ⟨B, hBsub, ?_⟩
    ext a
    rcases a with ⟨p, args⟩
    cases p with
    | airport =>
      have ha : GroundAtom.mk HamPred.airport args = hamAirport (args ⟨0, by decide⟩) := by
        change GroundAtom.mk HamPred.airport args = GroundAtom.mk HamPred.airport (arg1 _)
        congr 1; funext ⟨k, hk⟩; match k, hk with | 0, _ => rfl
      rw [ha]
      exact ⟨fun _ ↦ trivial, fun _ ↦ hAir _⟩
    | fly =>
      have ha : GroundAtom.mk HamPred.fly args =
          hamFly (args ⟨0, by decide⟩) (args ⟨1, by decide⟩) := by
        change GroundAtom.mk HamPred.fly args = GroundAtom.mk HamPred.fly (arg2 _ _)
        congr 1; funext ⟨k, hk⟩; match k, hk with | 0, _ => rfl | 1, _ => rfl
      rw [ha, hFly]
      rfl
    | buy =>
      have ha : GroundAtom.mk HamPred.buy args =
          hamBuy (args ⟨0, by decide⟩) (args ⟨1, by decide⟩) := by
        change GroundAtom.mk HamPred.buy args = GroundAtom.mk HamPred.buy (arg2 _ _)
        congr 1; funext ⟨k, hk⟩; match k, hk with | 0, _ => rfl | 1, _ => rfl
      rw [ha]
      rfl
    | free =>
      have ha : GroundAtom.mk HamPred.free args =
          hamFree (args ⟨0, by decide⟩) (args ⟨1, by decide⟩) := by
        change GroundAtom.mk HamPred.free args = GroundAtom.mk HamPred.free (arg2 _ _)
        congr 1; funext ⟨k, hk⟩; match k, hk with | 0, _ => rfl | 1, _ => rfl
      rw [ha, hFree]
      rfl
    | reachable =>
      have ha : GroundAtom.mk HamPred.reachable args = hamReachable (args ⟨0, by decide⟩) := by
        change GroundAtom.mk HamPred.reachable args = GroundAtom.mk HamPred.reachable (arg1 _)
        congr 1; funext ⟨k, hk⟩; match k, hk with | 0, _ => rfl
      rw [ha, hReach]
      rfl
  · rintro ⟨B, hBsub, rfl⟩
    let M := hamModel G start B
    apply isStableModel_of_subset_leastModel_and_isDefiniteModel
    · intro a ha
      have hAirL : ∀ v, hamAirport v ∈ leastModel (reduct (hamProgram G start) M) := fun v ↦
        mem_leastModel_of_reduct (airport_mem_hamProgram G start v) (by simp) (by simp)
      have hFlyL : ∀ u v, G.Adj u v → hamFly u v ∈ leastModel (reduct (hamProgram G start) M) :=
        fun u v hadj ↦
          mem_leastModel_of_reduct (fly_mem_hamProgram start hadj) (by simp) (by simp)
      have hBuyL : ∀ u v, B u v → hamBuy u v ∈ leastModel (reduct (hamProgram G start) M) := by
        intro u v hbuv
        refine mem_leastModel_of_reduct (buy_mem_hamProgram G start u v) ?_ ?_
        · intro b hb hmem
          simp only [List.mem_singleton] at hb
          subst hb
          exact hmem.2 hbuv
        · intro b hb
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl | rfl
          · exact hAirL u
          · exact hAirL v
          · exact hFlyL u v (hBsub u v hbuv)
      rcases a with ⟨p, args⟩
      cases p with
      | airport =>
        have hEq : GroundAtom.mk HamPred.airport args = hamAirport (args ⟨0, by decide⟩) := by
          change GroundAtom.mk HamPred.airport args = GroundAtom.mk HamPred.airport (arg1 _)
          congr 1; funext ⟨k, hk⟩; match k, hk with | 0, _ => rfl
        rw [hEq]
        exact hAirL _
      | fly =>
        have hEq : GroundAtom.mk HamPred.fly args =
            hamFly (args ⟨0, by decide⟩) (args ⟨1, by decide⟩) := by
          change GroundAtom.mk HamPred.fly args = GroundAtom.mk HamPred.fly (arg2 _ _)
          congr 1; funext ⟨k, hk⟩; match k, hk with | 0, _ => rfl | 1, _ => rfl
        rw [hEq]
        exact hFlyL _ _ ha
      | buy =>
        have hEq : GroundAtom.mk HamPred.buy args =
            hamBuy (args ⟨0, by decide⟩) (args ⟨1, by decide⟩) := by
          change GroundAtom.mk HamPred.buy args = GroundAtom.mk HamPred.buy (arg2 _ _)
          congr 1; funext ⟨k, hk⟩; match k, hk with | 0, _ => rfl | 1, _ => rfl
        rw [hEq]
        exact hBuyL _ _ ha
      | free =>
        have hEq : GroundAtom.mk HamPred.free args =
            hamFree (args ⟨0, by decide⟩) (args ⟨1, by decide⟩) := by
          change GroundAtom.mk HamPred.free args = GroundAtom.mk HamPred.free (arg2 _ _)
          congr 1; funext ⟨k, hk⟩; match k, hk with | 0, _ => rfl | 1, _ => rfl
        rw [hEq]
        refine mem_leastModel_of_reduct (free_mem_hamProgram G start _ _) ?_ ?_
        · intro b hb hmem
          simp only [List.mem_singleton] at hb
          subst hb
          exact ha.2 hmem
        · intro b hb
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl | rfl
          · exact hAirL _
          · exact hAirL _
          · exact hFlyL _ _ ha.1
      | reachable =>
        have hEq : GroundAtom.mk HamPred.reachable args = hamReachable (args ⟨0, by decide⟩) := by
          change GroundAtom.mk HamPred.reachable args = GroundAtom.mk HamPred.reachable (arg1 _)
          congr 1; funext ⟨k, hk⟩; match k, hk with | 0, _ => rfl
        rw [hEq]
        change Relation.TransGen B start (args ⟨0, by decide⟩) at ha
        generalize args ⟨0, by decide⟩ = v₀ at ha ⊢
        induction ha with
        | single hbu =>
          refine mem_leastModel_of_reduct (reachBase_mem_hamProgram G start _) (by simp) ?_
          intro b hb
          simp only [List.mem_singleton] at hb
          subst hb
          exact hBuyL start _ hbu
        | @tail u w _ hbuw ih =>
          refine mem_leastModel_of_reduct (reachStep_mem_hamProgram G start u w) (by simp) ?_
          intro b hb
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl | rfl
          · exact hAirL u
          · exact hBuyL u w hbuw
          · exact ih
    · rw [isDefiniteModel_reduct_iff]
      intro c hc hneg hbody
      rcases mem_hamProgram_cases hc with ⟨v, rfl⟩ | ⟨u, v, hadj, rfl⟩ | ⟨u, v, rfl⟩ |
        ⟨u, v, rfl⟩ | ⟨v, rfl⟩ | ⟨u, v, rfl⟩
      · trivial
      · exact hadj
      · have hfly : G.Adj u v := hbody (hamFly u v) (by simp)
        have hnf : ¬ (G.Adj u v ∧ ¬ B u v) := hneg (hamFree u v) (by simp)
        change B u v
        by_contra hnb
        exact hnf ⟨hfly, hnb⟩
      · exact ⟨hbody (hamFly u v) (by simp), hneg (hamBuy u v) (by simp)⟩
      · exact Relation.TransGen.single (hbody (hamBuy start v) (by simp))
      · exact Relation.TransGen.tail (hbody (hamReachable u) (by simp))
          (hbody (hamBuy u v) (by simp))

/-! ### Exact equivalence with Directed Hamiltonian Cycles -/

/-- A directed Hamiltonian cycle on a digraph `G : Digraph V` anchored at `start : V`: a
permutation `f : Equiv.Perm V` following edges of `G` whose positive orbit from `start` visits
every vertex of `V`. -/
def IsDirectedHamiltonianCycle {V : Type u} (G : Digraph V) (start : V)
    (f : Equiv.Perm V) : Prop :=
  (∀ u, G.Adj u (f u)) ∧ (∀ v, ∃ k : ℕ, 0 < k ∧ f^[k] start = v)

private lemma transGen_graph_iff_iterate {V : Type u} (f : V → V) (s t : V) :
    Relation.TransGen (fun u v ↦ f u = v) s t ↔ ∃ k : ℕ, 0 < k ∧ f^[k] s = t := by
  constructor
  · intro h
    induction h with
    | single hst => exact ⟨1, Nat.zero_lt_one, hst⟩
    | tail _ hbc ih =>
      rcases ih with ⟨k, hk, heq⟩
      refine ⟨k + 1, Nat.succ_pos k, ?_⟩
      rw [Function.iterate_succ_apply', heq, hbc]
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    clear hk
    induction m with
    | zero => exact Relation.TransGen.single rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact Relation.TransGen.tail ih rfl

private lemma mem_hamModel_ground_buy {V : Type u} (G : Digraph V) (start : V)
    (B : V → V → Prop) (a b : HamVar) (σ : HamVar → V) :
    (PredAtom.mk (arity := hamArity) .buy (arg2 (.var a) (.var b))).ground σ ∈
      hamModel G start B ↔ B (σ a) (σ b) := by
  change B ((Term.var a).eval σ) ((Term.var b).eval σ) ↔ B (σ a) (σ b)
  simp only [Term.eval_var]

private lemma mem_hamModel_ground_reachable {V : Type u} (G : Digraph V) (start : V)
    (B : V → V → Prop) (a : HamVar) (σ : HamVar → V) :
    (PredAtom.mk (arity := hamArity) .reachable (arg1 (.var a))).ground σ ∈
      hamModel G start B ↔ Relation.TransGen B start (σ a) := by
  change Relation.TransGen B start ((Term.var a).eval σ) ↔ Relation.TransGen B start (σ a)
  simp only [Term.eval_var]

private lemma hamOutDeg_satisfied_iff {V : Type u} [DecidableEq V]
    (G : Digraph V) (start : V) (B : V → V → Prop) :
    hamOutDegHandler.Satisfied (hamModel G start B) ↔
      ∀ u v y, B u v → B u y → v = y := by
  rw [ConstraintHandler.satisfied_iff_not_violated, ConstraintHandler.violated_iff]
  constructor
  · intro hsat u v y huv huy
    by_contra hne
    apply hsat
    let σ : HamVar → V | .u => u | .v => v | .x => u | .y => y
    refine ⟨σ, (ConstraintHandler.violatedAt_iff _ _ σ).mpr ⟨?_, ?_⟩⟩
    · rw [ConstraintHandler.emittersMatch_iff]
      refine ⟨?_, by simp [hamOutDegHandler]⟩
      intro e he
      simp only [hamOutDegHandler, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact (mem_hamModel_ground_buy G start B .u .v σ).mpr huv
      · exact (mem_hamModel_ground_buy G start B .x .y σ).mpr huy
    · rw [ConstraintHandler.verifiersHold_eq_true_iff]
      refine ⟨?_, ?_⟩
      · intro w hw
        simp only [hamOutDegHandler, List.mem_singleton] at hw
        subst hw
        exact (Verifier.eval_eq_iff .x .u σ).mpr rfl
      · intro w hw
        simp only [hamOutDegHandler, List.mem_singleton] at hw
        subst hw
        rw [Bool.eq_false_iff, ne_eq, Verifier.eval_eq_iff]
        exact hne
  · rintro hfun ⟨σ, hvat⟩
    rcases (ConstraintHandler.violatedAt_iff _ _ σ).mp hvat with ⟨hmatch, hv⟩
    rcases (ConstraintHandler.emittersMatch_iff _ _ σ).mp hmatch with ⟨hpos, _⟩
    rw [ConstraintHandler.verifiersHold_eq_true_iff] at hv
    have hxu : σ .x = σ .u :=
      (Verifier.eval_eq_iff .x .u σ).mp (hv.1 (Verifier.eq .x .u) (by simp [hamOutDegHandler]))
    have hvy : σ .v ≠ σ .y := by
      intro heq
      have h1 := (Verifier.eval_eq_iff .v .y σ).mpr heq
      have h2 := hv.2 (Verifier.eq .v .y) (by simp [hamOutDegHandler])
      rw [h1] at h2; cases h2
    have huv : B (σ .u) (σ .v) :=
      (mem_hamModel_ground_buy G start B .u .v σ).mp
        (hpos ⟨.buy, arg2 (.var .u) (.var .v)⟩ (by simp [hamOutDegHandler]))
    have hxy : B (σ .x) (σ .y) :=
      (mem_hamModel_ground_buy G start B .x .y σ).mp
        (hpos ⟨.buy, arg2 (.var .x) (.var .y)⟩ (by simp [hamOutDegHandler]))
    rw [hxu] at hxy
    exact hvy (hfun (σ .u) (σ .v) (σ .y) huv hxy)

private lemma hamInDeg_satisfied_iff {V : Type u} [DecidableEq V]
    (G : Digraph V) (start : V) (B : V → V → Prop) :
    hamInDegHandler.Satisfied (hamModel G start B) ↔
      ∀ u x v, B u v → B x v → u = x := by
  rw [ConstraintHandler.satisfied_iff_not_violated, ConstraintHandler.violated_iff]
  constructor
  · intro hsat u x v huv hxv
    by_contra hne
    apply hsat
    let σ : HamVar → V | .u => u | .v => v | .x => x | .y => v
    refine ⟨σ, (ConstraintHandler.violatedAt_iff _ _ σ).mpr ⟨?_, ?_⟩⟩
    · rw [ConstraintHandler.emittersMatch_iff]
      refine ⟨?_, by simp [hamInDegHandler]⟩
      intro e he
      simp only [hamInDegHandler, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact (mem_hamModel_ground_buy G start B .u .v σ).mpr huv
      · exact (mem_hamModel_ground_buy G start B .x .y σ).mpr hxv
    · rw [ConstraintHandler.verifiersHold_eq_true_iff]
      refine ⟨?_, ?_⟩
      · intro w hw
        simp only [hamInDegHandler, List.mem_singleton] at hw
        subst hw
        exact (Verifier.eval_eq_iff .v .y σ).mpr rfl
      · intro w hw
        simp only [hamInDegHandler, List.mem_singleton] at hw
        subst hw
        rw [Bool.eq_false_iff, ne_eq, Verifier.eval_eq_iff]
        exact fun h ↦ hne h.symm
  · rintro hinj ⟨σ, hvat⟩
    rcases (ConstraintHandler.violatedAt_iff _ _ σ).mp hvat with ⟨hmatch, hv⟩
    rcases (ConstraintHandler.emittersMatch_iff _ _ σ).mp hmatch with ⟨hpos, _⟩
    rw [ConstraintHandler.verifiersHold_eq_true_iff] at hv
    have hvy : σ .v = σ .y :=
      (Verifier.eval_eq_iff .v .y σ).mp (hv.1 (Verifier.eq .v .y) (by simp [hamInDegHandler]))
    have hxu : σ .x ≠ σ .u := by
      intro heq
      have h1 := (Verifier.eval_eq_iff .x .u σ).mpr heq
      have h2 := hv.2 (Verifier.eq .x .u) (by simp [hamInDegHandler])
      rw [h1] at h2; cases h2
    have huv : B (σ .u) (σ .v) :=
      (mem_hamModel_ground_buy G start B .u .v σ).mp
        (hpos ⟨.buy, arg2 (.var .u) (.var .v)⟩ (by simp [hamInDegHandler]))
    have hxy : B (σ .x) (σ .y) :=
      (mem_hamModel_ground_buy G start B .x .y σ).mp
        (hpos ⟨.buy, arg2 (.var .x) (.var .y)⟩ (by simp [hamInDegHandler]))
    rw [← hvy] at hxy
    exact hxu (hinj (σ .u) (σ .x) (σ .v) huv hxy).symm

private lemma hamReach_satisfied_iff {V : Type u} [DecidableEq V]
    (G : Digraph V) (start : V) (B : V → V → Prop) :
    hamReachHandler.Satisfied (hamModel G start B) ↔
      ∀ v : V, Relation.TransGen B start v := by
  rw [ConstraintHandler.satisfied_iff_not_violated, ConstraintHandler.violated_iff]
  constructor
  · intro hsat v
    by_contra hnr
    apply hsat
    let σ : HamVar → V := fun _ ↦ v
    refine ⟨σ, (ConstraintHandler.violatedAt_iff _ _ σ).mpr ⟨?_, ?_⟩⟩
    · rw [ConstraintHandler.emittersMatch_iff]
      refine ⟨?_, ?_⟩
      · intro e he
        simp only [hamReachHandler, List.mem_singleton] at he
        subst he
        trivial
      · intro e he
        simp only [hamReachHandler, List.mem_singleton] at he
        subst he
        exact fun h ↦ hnr ((mem_hamModel_ground_reachable G start B .v σ).mp h)
    · rw [ConstraintHandler.verifiersHold_eq_true_iff]
      refine ⟨?_, by simp [hamReachHandler]⟩
      intro w hw
      simp only [hamReachHandler, List.mem_singleton] at hw
      subst hw
      exact (Verifier.eval_eq_iff .u .v σ).mpr rfl
  · rintro hall ⟨σ, hvat⟩
    rcases (ConstraintHandler.violatedAt_iff _ _ σ).mp hvat with ⟨hmatch, hv⟩
    rcases (ConstraintHandler.emittersMatch_iff _ _ σ).mp hmatch with ⟨_, hneg⟩
    rw [ConstraintHandler.verifiersHold_eq_true_iff] at hv
    have hnr : ¬ Relation.TransGen B start (σ .v) := fun h ↦
      hneg ⟨.reachable, arg1 (.var .v)⟩ (by simp [hamReachHandler])
        ((mem_hamModel_ground_reachable G start B .v σ).mpr h)
    exact hnr (hall (σ .v))

/-- Soundness and completeness of the Section 5.2.1 Hamiltonian Cycle CaVE encoding
(`main.tex:576–586`): for any finite directed graph `G : Digraph V` with starting vertex `start`,
the constrained stable models of `(hamProgram G start, hamGroundedConstraints start)` coincide
with the interpretations `hamModel G start (fun u v ↦ f u = v)` induced by directed Hamiltonian
cycles `f : Equiv.Perm V` of `G`. -/
theorem hamProgram_cave_stableModel_iff {V : Type u} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (start : V)
    (M : Set (GroundAtom HamPred hamArity V)) :
    IsConstrainedStableModel (hamProgram G start) (hamGroundedConstraints start) M ↔
      ∃ f : Equiv.Perm V,
        IsDirectedHamiltonianCycle G start f ∧ M = hamModel G start (fun u v ↦ f u = v) := by
  have hcon_iff :
      (∀ c ∈ hamGroundedConstraints start, c.Satisfied M) ↔
        hamOutDegHandler.Satisfied M ∧
        hamInDegHandler.Satisfied M ∧
        hamReachHandler.Satisfied M := by
    simp only [hamGroundedConstraints, Finset.mem_union]
    rw [grounded_cave_satisfied_univ_iff hamOutDegHandler start M,
      grounded_cave_satisfied_univ_iff hamInDegHandler start M,
      grounded_cave_satisfied_univ_iff hamReachHandler start M]
    constructor
    · intro h
      exact ⟨fun c hc ↦ h c (Or.inl (Or.inl hc)),
        fun c hc ↦ h c (Or.inl (Or.inr hc)),
        fun c hc ↦ h c (Or.inr hc)⟩
    · rintro ⟨h1, h2, h3⟩ c ((hc | hc) | hc)
      · exact h1 c hc
      · exact h2 c hc
      · exact h3 c hc
  rw [isConstrainedStableModel_iff, hcon_iff, hamProgram_isStableModel_iff]
  constructor
  · rintro ⟨⟨B, hBsub, rfl⟩, hout, hin, hreach⟩
    rw [hamOutDeg_satisfied_iff] at hout
    rw [hamInDeg_satisfied_iff] at hin
    rw [hamReach_satisfied_iff] at hreach
    have hex_pred : ∀ v : V, ∃ u : V, B u v := fun v ↦ by
      cases hreach v with
      | single h1 => exact ⟨start, h1⟩
      | tail _ huv => exact ⟨_, huv⟩
    classical
    let pred : V → V := fun v ↦ Classical.choose (hex_pred v)
    have hpred : ∀ v, B (pred v) v := fun v ↦ Classical.choose_spec (hex_pred v)
    have hpred_inj : Function.Injective pred := fun v₁ v₂ heq ↦
      hout (pred v₁) v₁ v₂ (hpred v₁) (heq ▸ hpred v₂)
    have hpred_bij : Function.Bijective pred := Finite.injective_iff_bijective.mp hpred_inj
    let p : Equiv.Perm V := Equiv.ofBijective pred hpred_bij
    let f : Equiv.Perm V := p.symm
    have hB_eq : B = fun u v ↦ f u = v := by
      funext u v
      apply propext
      constructor
      · intro huv
        have hup : u = p v := hin u (pred v) v huv (hpred v)
        rw [hup]
        exact p.symm_apply_apply v
      · intro hfu
        have hup : u = p v := by rw [← hfu]; exact (p.apply_symm_apply u).symm
        rw [hup]
        exact hpred v
    refine ⟨f, ⟨?_, ?_⟩, by rw [hB_eq]⟩
    · intro u
      apply hBsub u (f u)
      rw [hB_eq]
    · intro v
      have htr := hreach v
      rw [hB_eq] at htr
      exact (transGen_graph_iff_iterate f start v).mp htr
  · rintro ⟨f, ⟨hadj, horb⟩, rfl⟩
    refine ⟨⟨fun u v ↦ f u = v, fun u v huv ↦ huv ▸ hadj u, rfl⟩, ?_, ?_, ?_⟩
    · rw [hamOutDeg_satisfied_iff]
      intro u v y huv huy
      exact huv.symm.trans huy
    · rw [hamInDeg_satisfied_iff]
      intro u x v huv hxv
      exact f.injective (huv.trans hxv.symm)
    · rw [hamReach_satisfied_iff]
      intro v
      exact (transGen_graph_iff_iterate f start v).mpr (horb v)

/-! ### Bridge to Mathlib `SimpleGraph.IsHamiltonian` -/

private lemma perm_cycle_order {V : Type u} [Fintype V]
    {f : Equiv.Perm V} {start : V}
    (horb : ∀ v, ∃ k : ℕ, 0 < k ∧ f^[k] start = v) :
    f^[Fintype.card V] start = start ∧
    ∀ i j : ℕ, i < Fintype.card V → j < Fintype.card V →
      f^[i] start = f^[j] start → i = j := by
  classical
  have hex : ∃ k : ℕ, 0 < k ∧ f^[k] start = start := horb start
  let m := Nat.find hex
  have hm_pos : 0 < m := (Nat.find_spec hex).1
  have hm_eq : f^[m] start = start := (Nat.find_spec hex).2
  have hm_min : ∀ k, 0 < k → k < m → f^[k] start ≠ start :=
    fun k hk hlt heq ↦ Nat.find_min hex hlt ⟨hk, heq⟩
  have hmod : ∀ k : ℕ, f^[k] start = f^[k % m] start := by
    intro k
    have hdiv : k = m * (k / m) + k % m := (Nat.div_add_mod k m).symm
    conv_lhs => rw [hdiv, Nat.add_comm, Function.iterate_add_apply]
    have hmul : ∀ q : ℕ, f^[m * q] start = start := by
      intro q
      induction q with
      | zero => rfl
      | succ q ih =>
        rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply, ih, hm_eq]
    rw [hmul]
  have hinj_m : Function.Injective (fun i : Fin m ↦ f^[i.1] start) := by
    intro i j heq
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : f^[j.1 - i.1] start = start := by
        have h1 : f^[i.1] (f^[j.1 - i.1] start) = f^[i.1] start := by
          rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (Nat.le_of_lt hlt)]
          exact heq.symm
        exact (f.bijective.iterate i.1).1 h1
      exact hm_min (j.1 - i.1) (Nat.sub_pos_of_lt hlt) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2)
        hsub
    · have hsub : f^[i.1 - j.1] start = start := by
        have h1 : f^[j.1] (f^[i.1 - j.1] start) = f^[j.1] start := by
          rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (Nat.le_of_lt hgt)]
          exact heq
        exact (f.bijective.iterate j.1).1 h1
      exact hm_min (i.1 - j.1) (Nat.sub_pos_of_lt hgt) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2)
        hsub
  have hsurj_m : Function.Surjective (fun i : Fin m ↦ f^[i.1] start) := by
    intro v
    rcases horb v with ⟨k, _, rfl⟩
    exact ⟨⟨k % m, Nat.mod_lt k hm_pos⟩, (hmod k).symm⟩
  have hcard : m = Fintype.card V := by
    have he := Fintype.card_of_bijective (f := fun i : Fin m ↦ f^[i.1] start) ⟨hinj_m, hsurj_m⟩
    simpa using he
  refine ⟨hcard ▸ hm_eq, fun i j hi hj heq ↦ ?_⟩
  have hi' : i < m := hcard.symm ▸ hi
  have hj' : j < m := hcard.symm ▸ hj
  exact congrArg Fin.val (hinj_m (a₁ := ⟨i, hi'⟩) (a₂ := ⟨j, hj'⟩) heq)

private def orbitWalk {V : Type u} {S : SimpleGraph V}
    (f : Equiv.Perm V) (hadj : ∀ u, S.Adj u (f u)) (u : V) :
    (k : ℕ) → S.Walk u (f^[k] u)
  | 0 => SimpleGraph.Walk.nil
  | k + 1 =>
    SimpleGraph.Walk.cons (hadj u)
      ((orbitWalk f hadj (f u) k).copy rfl (Function.iterate_succ_apply f k u).symm)

private lemma orbitWalk_length {V : Type u} {S : SimpleGraph V}
    (f : Equiv.Perm V) (hadj : ∀ u, S.Adj u (f u)) (u : V) (k : ℕ) :
    (orbitWalk f hadj u k).length = k := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    simp [orbitWalk, ih]

private lemma orbitWalk_support {V : Type u} {S : SimpleGraph V}
    (f : Equiv.Perm V) (hadj : ∀ u, S.Adj u (f u)) (u : V) (k : ℕ) :
    (orbitWalk f hadj u k).support = (List.range (k + 1)).map (fun i ↦ f^[i] u) := by
  induction k generalizing u with
  | zero => simp [orbitWalk]
  | succ k ih =>
    simp only [orbitWalk, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_copy,
      ih (f u), List.range_succ_eq_map, List.map_cons, List.map_map]
    rfl

/-- Bridge to Mathlib's `SimpleGraph.IsHamiltonian`: on any finite `SimpleGraph V` with at least
3 vertices, every directed Hamiltonian cycle produced by the Section 5.2.1 CaVE encoding gives a
`SimpleGraph.IsHamiltonian` witness. -/
theorem isHamiltonian_of_directedHamiltonianCycle {V : Type u} [Fintype V] [DecidableEq V]
    {S : SimpleGraph V} {start : V} {f : Equiv.Perm V}
    (hcard : 3 ≤ Fintype.card V)
    (hcyc : IsDirectedHamiltonianCycle ⟨S.Adj⟩ start f) :
    S.IsHamiltonian := by
  rcases perm_cycle_order hcyc.2 with ⟨hclose, hinj⟩
  let n := Fintype.card V
  let w : S.Walk start start := (orbitWalk f hcyc.1 start n).copy rfl hclose
  have hlen : w.length = n := by
    simpa [w] using orbitWalk_length f hcyc.1 start n
  have hsup : w.support = (List.range (n + 1)).map (fun i ↦ f^[i] start) := by
    simpa [w] using orbitWalk_support f hcyc.1 start n
  have htail : w.support.tail = (List.range n).map (fun i ↦ f^[i + 1] start) := by
    rw [hsup, List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map]
    rfl
  have hnodup_tail : w.support.tail.Nodup := by
    rw [htail, List.nodup_map_iff_inj_on List.nodup_range]
    intro i hi j hj heq
    rw [List.mem_range] at hi hj
    have h1 : f^[i] start = f^[j] start := by
      have hsucc : f (f^[i] start) = f (f^[j] start) := by
        simpa only [Function.iterate_succ_apply'] using heq
      exact f.injective hsucc
    exact hinj i j hi hj h1
  have hne_nil : w ≠ SimpleGraph.Walk.nil := by
    intro hnil
    have h0 : w.length = 0 := by rw [hnil]; rfl
    omega
  have htrail : w.IsTrail := by
    rw [SimpleGraph.Walk.isTrail_def]
    have hget : ∀ i : Fin n,
        w.edges[i.1]'(by rw [SimpleGraph.Walk.length_edges, hlen]; exact i.2) =
          s(f^[i.1] start, f^[i.1 + 1] start) := by
      intro i
      rw [SimpleGraph.Walk.getElem_edges]
      have hle1 : i.1 ≤ w.length := by rw [hlen]; exact Nat.le_of_lt i.2
      have hle2 : i.1 + 1 ≤ w.length := by rw [hlen]; exact i.2
      have hv1 : w.getVert i.1 = f^[i.1] start := by
        rw [SimpleGraph.Walk.getVert_eq_support_getElem w hle1]
        simp [hsup]
      have hv2 : w.getVert (i.1 + 1) = f^[i.1 + 1] start := by
        rw [SimpleGraph.Walk.getVert_eq_support_getElem w hle2]
        simp [hsup]
      rw [hv1, hv2]
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hi : i.1 < n := by simpa [SimpleGraph.Walk.length_edges, hlen] using i.2
    have hj : j.1 < n := by simpa [SimpleGraph.Walk.length_edges, hlen] using j.2
    have heq1 := hget ⟨i.1, hi⟩
    have heq2 := hget ⟨j.1, hj⟩
    dsimp only at hij heq1 heq2
    rw [heq1, heq2, Sym2.eq_iff] at hij
    apply Fin.ext
    rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hinj i.1 j.1 hi hj h1
    · have hstep : f^[2] (f^[j.1] start) = f^[j.1] start := by
        calc
          f^[2] (f^[j.1] start) = f (f (f^[j.1] start)) := rfl
          _ = f (f^[j.1 + 1] start) := by rw [Function.iterate_succ_apply']
          _ = f (f^[i.1] start) := by rw [← h1]
          _ = f^[i.1 + 1] start := (Function.iterate_succ_apply' f i.1 start).symm
          _ = f^[j.1] start := h2
      have h2eq : f^[2] start = start := by
        have hcomm : f^[j.1] (f^[2] start) = f^[j.1] start := by
          rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]
          exact hstep
        exact (f.bijective.iterate j.1).1 hcomm
      have h02 : 2 = 0 := hinj 2 0 (by omega) (by omega) h2eq
      omega
  have hcycle : w.IsCycle :=
    ⟨⟨htrail, hne_nil⟩, hnodup_tail⟩
  have hham : w.IsHamiltonianCycle :=
    (SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq).mpr ⟨hcycle, hlen⟩
  exact hham.isHamiltonian

/-! ### Concrete 6-airport witness (`main.tex:593–612`) -/

/-- The six airports appearing in Section 5.2.1 (`main.tex:594–612`). -/
inductive Airport : Type where
  | DFW | JFK | PHL | SEA | LAX | ORD
  deriving DecidableEq

instance instFintypeAirport : Fintype Airport where
  elems := {.DFW, .JFK, .PHL, .SEA, .LAX, .ORD}
  complete x := by cases x <;> simp

/-- Computable adjacency indicator for the sample 6-airport digraph (`main.tex:593–612`). -/
def sampleAirportAdj : Airport → Airport → Bool
  | .DFW, .JFK => true
  | .JFK, .PHL => true
  | .PHL, .SEA => true
  | .SEA, .LAX => true
  | .LAX, .ORD => true
  | .ORD, .DFW => true
  | .LAX, .DFW => true
  | .DFW, .ORD => true
  | .ORD, .JFK => true
  | .JFK, .ORD => true
  | .DFW, .LAX => true
  | .LAX, .PHL => true
  | .SEA, .JFK => true
  | _, _ => false

/-- A concrete 6-airport digraph containing the three valid directed Hamiltonian cycles exhibited
in `main.tex:597–607` while excluding the infeasible `SEA → DFW` leg rejected at
`main.tex:601–603` and `608–611` (note: `pics/airports.png` is not bundled in the staged
source). -/
@[expose]
def sampleAirportDigraph : Digraph Airport :=
  Digraph.mk' sampleAirportAdj

instance instDecidableRelSampleAirport : DecidableRel sampleAirportDigraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (sampleAirportAdj u v = true))

/-- Witness for the first valid tour `DFW → JFK → PHL → SEA → LAX → ORD → DFW`
(`main.tex:597`). -/
def tour1Perm : Equiv.Perm Airport where
  toFun
    | .DFW => .JFK | .JFK => .PHL | .PHL => .SEA
    | .SEA => .LAX | .LAX => .ORD | .ORD => .DFW
  invFun
    | .JFK => .DFW | .PHL => .JFK | .SEA => .PHL
    | .LAX => .SEA | .ORD => .LAX | .DFW => .ORD
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

/-- Witness for the fourth query tour `JFK → ORD → DFW → LAX → PHL → SEA → JFK`
(`main.tex:607`). -/
def tour4Perm : Equiv.Perm Airport where
  toFun
    | .JFK => .ORD | .ORD => .DFW | .DFW => .LAX
    | .LAX => .PHL | .PHL => .SEA | .SEA => .JFK
  invFun
    | .ORD => .JFK | .DFW => .ORD | .LAX => .DFW
    | .PHL => .LAX | .SEA => .PHL | .JFK => .SEA
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

/-- Non-vacuity and query verification for Section 5.2.1 (`main.tex:597–611`): `tour1Perm` and
`tour4Perm` both induce constrained stable models of `hamProgram sampleAirportDigraph .DFW`,
whereas any tour containing the missing flight `SEA → DFW` is rejected. -/
theorem sampleAirport_tours_witness :
    IsConstrainedStableModel (hamProgram sampleAirportDigraph .DFW)
      (hamGroundedConstraints .DFW)
      (hamModel sampleAirportDigraph .DFW (fun u v ↦ tour1Perm u = v)) ∧
    IsConstrainedStableModel (hamProgram sampleAirportDigraph .DFW)
      (hamGroundedConstraints .DFW)
      (hamModel sampleAirportDigraph .DFW (fun u v ↦ tour4Perm u = v)) ∧
    ¬ ∃ f : Equiv.Perm Airport,
        IsDirectedHamiltonianCycle sampleAirportDigraph .DFW f ∧ f .SEA = .DFW := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hamProgram_cave_stableModel_iff]
    refine ⟨tour1Perm, ⟨fun u ↦ by cases u <;> decide, fun v ↦ ?_⟩, rfl⟩
    cases v with
    | DFW => exact ⟨6, by decide, rfl⟩
    | JFK => exact ⟨1, by decide, rfl⟩
    | PHL => exact ⟨2, by decide, rfl⟩
    | SEA => exact ⟨3, by decide, rfl⟩
    | LAX => exact ⟨4, by decide, rfl⟩
    | ORD => exact ⟨5, by decide, rfl⟩
  · rw [hamProgram_cave_stableModel_iff]
    refine ⟨tour4Perm, ⟨fun u ↦ by cases u <;> decide, fun v ↦ ?_⟩, rfl⟩
    cases v with
    | DFW => exact ⟨6, by decide, rfl⟩
    | LAX => exact ⟨1, by decide, rfl⟩
    | PHL => exact ⟨2, by decide, rfl⟩
    | SEA => exact ⟨3, by decide, rfl⟩
    | JFK => exact ⟨4, by decide, rfl⟩
    | ORD => exact ⟨5, by decide, rfl⟩
  · rintro ⟨f, ⟨hadj, _⟩, hsea⟩
    have h := hadj .SEA
    rw [hsea] at h
    exact (by decide : ¬ sampleAirportDigraph.Adj .SEA .DFW) h

end Papers.arxiv_2607_21207

end
