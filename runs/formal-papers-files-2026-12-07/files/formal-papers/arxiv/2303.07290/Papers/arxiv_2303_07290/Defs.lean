module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark de Berg, Andrés López Martínez, Frits
   Spieksma, "Finding Diverse Minimum s-t Cuts", arXiv:2303.07290,
   https://arxiv.org/abs/2303.07290. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.Basic
public import CslibFrontier.Foundations.Combinatorics.Digraph.Connectivity
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Birkhoff
public import Mathlib.Order.Lattice.Nat
public import TauCeti.Order.Lattice.Submodular
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Diverse Minimum `s`–`t` Cuts

Core mathematical definitions and preliminary results for Mark de Berg, Andrés López Martínez, and
Frits Spieksma, *"Finding Diverse Minimum s-t Cuts"* (`arXiv:2303.07290`), Sections 1–3.

## Main definitions

* `Papers.arxiv_2303_07290.arcSet`: finite directed arc set `E(G)` of a `Digraph V`.
* `Papers.arxiv_2303_07290.unitNetwork`: unit-capacity flow network associated with `G`, `s`, `t`.
* `Papers.arxiv_2303_07290.IsSTCut`, `minCutSize`, `IsMinSTCut`, `MinCut`: `s`–`t` edge cuts,
  minimum cut size `λ(G)`, and the set `Γ_G(s, t)` of minimum `s`–`t` cuts.
* `Papers.arxiv_2303_07290.reachSet`: vertices reachable from `s` in `G \ X`.
* `Papers.arxiv_2303_07290.CutLE`: path predecessor-successor relation `X ≤ Y` on `s`–`t` cuts.
* `Papers.arxiv_2303_07290.leftmostCut`, `rightmostCut`: extremal cuts `S_min(W)` and `S_max(W)`.
* `Papers.arxiv_2303_07290.dSum`, `dCov`, `dMin`, `dMinHat`, `edgeUnion`, `edgeMult`,
  `sharedEdges`, `dSumHat`, `dCovHat`: pairwise-sum, coverage, and bottleneck diversity measures.

## Main results

* `Papers.arxiv_2303_07290.birkhoffRepresentation`: Birkhoff's representation theorem
  (Section 2.1, Theorem 2.1), recalled from `Mathlib.Order.Birkhoff`.
* `Papers.arxiv_2303_07290.sfm_distributive_lattice_reduction`: reduction of submodular function
  minimization on a finite distributive lattice `L` to submodular function minimization on subsets
  of its poset of join-irreducibles `J(L)` (Section 2.2, Theorem 2.2).
-/

public section

namespace Papers.arxiv_2303_07290

open Cslib.Algorithms.Lean.MaxFlow

section Preliminaries

/-! ### Section 2.1: Birkhoff's Representation Theorem -/

/-- **Birkhoff's Representation Theorem** (Section 2.1, `main.tex:271-273`): every finite
distributive lattice `L` with a bottom element is order-isomorphic to the lattice `LowerSet J(L)`
of ideals (lower sets) of its poset of join-irreducible elements `J(L) = {a : L // SupIrred a}`. -/
@[expose] noncomputable def birkhoffRepresentation (L : Type*) [DistribLattice L] [OrderBot L]
    [Fintype L] [DecidablePred (SupIrred : L → Prop)] :
    L ≃o LowerSet {a : L // SupIrred a} :=
  OrderIso.lowerSetSupIrred

/-- **Birkhoff's Representation Theorem (Finset lattice embedding)** (Section 2.1,
`main.tex:271-273`): the join-irreducible representation embeds any finite distributive lattice `L`
as a sublattice of `Finset J(L)` with union and intersection as join and meet. -/
theorem birkhoff_representation_injective (L : Type*) [DistribLattice L] [Fintype L]
    [DecidablePred (SupIrred : L → Prop)] :
    Function.Injective (LatticeHom.birkhoffFinset (α := L)) :=
  LatticeHom.birkhoffFinset_injective

/-! ### Section 2.2: Submodular Function Minimization on Distributive Lattices -/

/-- The largest lower set (ideal) contained in a subset `X` of a finite poset `P`, as a `Finset`. -/
def idealInteriorFinset {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)] (X : Finset P) : Finset P :=
  X.filter fun x => ∀ y : P, y ≤ x → y ∈ X

/-- The largest lower set (ideal) contained in a subset `X` of a finite poset `P`, as a
`LowerSet`. -/
def idealInterior {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)] (X : Finset P) : LowerSet P where
  carrier := (idealInteriorFinset X : Set P)
  lower' := by
    intro a b hba ha
    rw [Finset.mem_coe, idealInteriorFinset, Finset.mem_filter] at ha ⊢
    exact ⟨ha.2 b hba, fun z hzb => ha.2 z (hzb.trans hba)⟩

/-- Membership in `idealInteriorFinset X`. -/
theorem mem_idealInteriorFinset {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)] {X : Finset P} {x : P} :
    x ∈ idealInteriorFinset X ↔ ∀ y : P, y ≤ x → y ∈ X := by
  simp only [idealInteriorFinset, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h x le_rfl, h⟩⟩

/-- Membership in `idealInterior X`. -/
theorem mem_idealInterior {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)] {X : Finset P} {x : P} :
    x ∈ idealInterior X ↔ ∀ y : P, y ≤ x → y ∈ X :=
  mem_idealInteriorFinset

/-- `idealInteriorFinset X` is a subset of `X`. -/
theorem idealInteriorFinset_subset {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)] (X : Finset P) :
    idealInteriorFinset X ⊆ X :=
  Finset.filter_subset _ X

/-- `idealInteriorFinset` is the identity on subsets that are already lower sets. -/
theorem idealInteriorFinset_eq_self_of_isLowerSet {P : Type*} [PartialOrder P] [Fintype P]
    [DecidableEq P] [DecidableRel ((· ≤ ·) : P → P → Prop)] {X : Finset P}
    (hX : IsLowerSet (X : Set P)) :
    idealInteriorFinset X = X := by
  ext x
  rw [mem_idealInteriorFinset]
  exact ⟨fun hx => hx x le_rfl, fun hx y hy => hX hy hx⟩

/-- `idealInterior` preserves intersections. -/
theorem idealInterior_inter {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)] (X Y : Finset P) :
    idealInterior (X ∩ Y) = idealInterior X ⊓ idealInterior Y := by
  ext x
  change x ∈ idealInterior (X ∩ Y) ↔ x ∈ idealInterior X ∧ x ∈ idealInterior Y
  rw [mem_idealInterior, mem_idealInterior, mem_idealInterior]
  exact ⟨fun h => ⟨fun y hy => (Finset.mem_inter.mp (h y hy)).1,
      fun y hy => (Finset.mem_inter.mp (h y hy)).2⟩,
    fun h y hy => Finset.mem_inter.mpr ⟨h.1 y hy, h.2 y hy⟩⟩

/-- `idealInterior` is super-additive with respect to unions. -/
theorem idealInterior_sup_le_union {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)] (X Y : Finset P) :
    idealInterior X ⊔ idealInterior Y ≤ idealInterior (X ∪ Y) := by
  intro x hx
  have hx' : x ∈ idealInterior X ∨ x ∈ idealInterior Y := hx
  rw [SetLike.mem_coe, mem_idealInterior]
  intro y hy
  exact Finset.mem_union.mpr (hx'.imp (fun h => mem_idealInterior.mp h y hy)
    (fun h => mem_idealInterior.mp h y hy))

/-- The penalized set-function extension of `f : L → ℝ` from a finite distributive lattice `L` to
all subsets `Finset J(L)` of its join-irreducibles (Murota Note 10.15 / Schrijver §49.3):
`f̃(X) = f(ϕ⁻¹(idealInterior X)) + M * (|X| - |idealInteriorFinset X|)`. -/
noncomputable def sfmLatticeExtension (L : Type*) [DistribLattice L] [OrderBot L] [Fintype L]
    [DecidableEq L] [DecidablePred (SupIrred : L → Prop)]
    [DecidableRel ((· ≤ ·) : L → L → Prop)]
    (f : L → ℝ) (M : ℝ) (X : Finset {a : L // SupIrred a}) : ℝ :=
  f ((birkhoffRepresentation L).symm (idealInterior X)) +
    M * ((X.card : ℝ) - ((idealInteriorFinset X).card : ℝ))

/-- **SFM on Distributive Lattices via Join-Irreducibles** (Section 2.2, Theorem 2.2,
`main.tex:354-356`, citing Murota 2003 Note 10.15 and Markowsky 2001 Thm. 1): given any submodular
function `f : L → ℝ` on a finite distributive lattice `L` with bottom, for a sufficiently large
penalty `M > 0`, the extension `sfmLatticeExtension L f M : Finset J(L) → ℝ` is submodular on the
full power set `2^{J(L)}`, agrees with `f` on lower sets via Birkhoff's isomorphism, and satisfies
that every minimizer of `sfmLatticeExtension L f M` on `2^{J(L)}` is a lower set corresponding to a
minimizer of `f` on `L`. -/
theorem sfm_distributive_lattice_reduction (L : Type*) [DistribLattice L] [OrderBot L] [Fintype L]
    [DecidableEq L] [DecidablePred (SupIrred : L → Prop)]
    [DecidableRel ((· ≤ ·) : L → L → Prop)]
    {f : L → ℝ} (hf : TauCeti.IsSubmodular f) :
    ∃ M : ℝ, 0 < M ∧
      TauCeti.IsSubmodular (sfmLatticeExtension L f M) ∧
      (∀ a : L, sfmLatticeExtension L f M (LatticeHom.birkhoffFinset a) = f a) ∧
      (∀ X : Finset {a : L // SupIrred a},
        f ((birkhoffRepresentation L).symm (idealInterior X)) ≤ sfmLatticeExtension L f M X) ∧
      (∀ X : Finset {a : L // SupIrred a},
        (∀ Y, sfmLatticeExtension L f M X ≤ sfmLatticeExtension L f M Y) →
        IsLowerSet (X : Set {a : L // SupIrred a}) ∧
          ∀ a : L, f ((birkhoffRepresentation L).symm (idealInterior X)) ≤ f a) := by
  classical
  let P := {a : L // SupIrred a}
  let ϕ := birkhoffRepresentation L
  let M : ℝ := 1 + Finset.univ.sum fun p : L × L => |f p.1 - f p.2|
  have hM_pos : 0 < M := by
    have hnonneg : 0 ≤ Finset.univ.sum fun p : L × L => |f p.1 - f p.2| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hM_ge : ∀ a b : L, f b - f a ≤ M := fun a b => by
    have hmem : (b, a) ∈ (Finset.univ : Finset (L × L)) := Finset.mem_univ _
    have hle : |f b - f a| ≤ Finset.univ.sum fun p : L × L => |f p.1 - f p.2| :=
      Finset.single_le_sum (f := fun p : L × L => |f p.1 - f p.2|)
        (fun _ _ => abs_nonneg _) hmem
    have habs : f b - f a ≤ |f b - f a| := le_abs_self _
    linarith
  let toFin : LowerSet P → Finset P := fun I => Finset.univ.filter (· ∈ I)
  have htoFin_mem : ∀ (I : LowerSet P) (x : P), x ∈ toFin I ↔ x ∈ I := fun I x => by
    simp [toFin]
  have htoFin_int : ∀ X : Finset P, toFin (idealInterior X) = idealInteriorFinset X := fun X => by
    ext x; rw [htoFin_mem, mem_idealInterior, mem_idealInteriorFinset]
  let c : LowerSet P → ℕ := fun I => (toFin I).card
  have hc_sub : ∀ {I J : LowerSet P}, I ≤ J → toFin I ⊆ toFin J := fun hIJ x hx =>
    (htoFin_mem _ _).mpr (hIJ ((htoFin_mem _ _).mp hx))
  have hc_add : ∀ I J : LowerSet P, c (I ⊔ J) + c (I ⊓ J) = c I + c J := fun I J => by
    have hu : toFin (I ⊔ J) = toFin I ∪ toFin J := by
      ext x; simp only [htoFin_mem, Finset.mem_union]; rfl
    have hi : toFin (I ⊓ J) = toFin I ∩ toFin J := by
      ext x; simp only [htoFin_mem, Finset.mem_inter]; rfl
    dsimp only [c]
    rw [hu, hi]
    exact Finset.card_union_add_card_inter _ _
  have hh_anti : ∀ {I J : LowerSet P}, I ≤ J →
      f (ϕ.symm J) - M * (c J : ℝ) ≤ f (ϕ.symm I) - M * (c I : ℝ) := by
    intro I J hIJ
    by_cases heq : I = J
    · subst heq; exact le_rfl
    · have hss : toFin I ⊂ toFin J := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hc_sub hIJ, fun h => heq ?_⟩
        ext x
        simpa [htoFin_mem] using Finset.ext_iff.mp h x
      have hlt : c I + 1 ≤ c J := Finset.card_lt_card hss
      have hdiff : f (ϕ.symm J) - f (ϕ.symm I) ≤ M := hM_ge _ _
      have hcast : (c I : ℝ) + 1 ≤ (c J : ℝ) := by exact_mod_cast hlt
      nlinarith
  have hsub_ext : TauCeti.IsSubmodular (sfmLatticeExtension L f M) := by
    rw [TauCeti.isSubmodular_def]
    intro X Y
    have hcard_xy : ((X ∪ Y).card : ℝ) + ((X ∩ Y).card : ℝ) = (X.card : ℝ) + (Y.card : ℝ) := by
      exact_mod_cast Finset.card_union_add_card_inter X Y
    have hc_real : (c (idealInterior X ⊔ idealInterior Y) : ℝ) +
        (c (idealInterior X ⊓ idealInterior Y) : ℝ) =
        (c (idealInterior X) : ℝ) + (c (idealInterior Y) : ℝ) := by
      exact_mod_cast hc_add (idealInterior X) (idealInterior Y)
    have hM_card : M * ((X ∪ Y).card : ℝ) + M * ((X ∩ Y).card : ℝ) =
        M * (X.card : ℝ) + M * (Y.card : ℝ) := by
      rw [← mul_add, hcard_xy, mul_add]
    have hM_c : M * (c (idealInterior X ⊔ idealInterior Y) : ℝ) +
        M * (c (idealInterior X ⊓ idealInterior Y) : ℝ) =
        M * (c (idealInterior X) : ℝ) + M * (c (idealInterior Y) : ℝ) := by
      rw [← mul_add, hc_real, mul_add]
    have hanti := hh_anti (idealInterior_sup_le_union X Y)
    have hinter := idealInterior_inter X Y
    have hf_sub : f (ϕ.symm (idealInterior X ⊔ idealInterior Y)) +
        f (ϕ.symm (idealInterior X ⊓ idealInterior Y)) ≤
        f (ϕ.symm (idealInterior X)) + f (ϕ.symm (idealInterior Y)) := by
      rw [map_sup, map_inf]
      exact hf.apply (ϕ.symm (idealInterior X)) (ϕ.symm (idealInterior Y))
    have heq_ext : ∀ Z : Finset P, sfmLatticeExtension L f M Z =
        (f (ϕ.symm (idealInterior Z)) - M * (c (idealInterior Z) : ℝ)) + M * (Z.card : ℝ) := by
      intro Z
      simp only [sfmLatticeExtension, c, htoFin_int, ϕ]
      ring
    rw [heq_ext (X ⊔ Y), heq_ext (X ⊓ Y), heq_ext X, heq_ext Y]
    change (f (ϕ.symm (idealInterior (X ∪ Y))) - M * (c (idealInterior (X ∪ Y)) : ℝ)) +
        M * ((X ∪ Y).card : ℝ) +
        ((f (ϕ.symm (idealInterior (X ∩ Y))) - M * (c (idealInterior (X ∩ Y)) : ℝ)) +
        M * ((X ∩ Y).card : ℝ)) ≤ _
    rw [hinter]
    linarith
  have hagree : ∀ a : L, sfmLatticeExtension L f M (LatticeHom.birkhoffFinset a) = f a := by
    intro a
    have hcoe : ((LatticeHom.birkhoffFinset a : Finset P) : Set P) = (ϕ a : Set P) := by
      ext x
      have h1 : (LatticeHom.birkhoffFinset a : Finset P) = OrderEmbedding.birkhoffFinset a := rfl
      rw [h1, OrderEmbedding.coe_birkhoffFinset, OrderEmbedding.birkhoffSet_apply]
      rfl
    have hlow : IsLowerSet ((LatticeHom.birkhoffFinset a : Finset P) : Set P) := by
      rw [hcoe]; exact (ϕ a).lower'
    have hfin_eq : idealInteriorFinset (LatticeHom.birkhoffFinset a) =
        LatticeHom.birkhoffFinset a :=
      idealInteriorFinset_eq_self_of_isLowerSet hlow
    have hint_eq : idealInterior (LatticeHom.birkhoffFinset a) = ϕ a := by
      ext x
      rw [SetLike.mem_coe, SetLike.mem_coe, mem_idealInterior, ← mem_idealInteriorFinset, hfin_eq]
      exact Set.ext_iff.mp hcoe x
    simp only [sfmLatticeExtension, hfin_eq, sub_self, mul_zero, add_zero]
    change f (ϕ.symm (idealInterior (LatticeHom.birkhoffFinset a))) = f a
    rw [hint_eq, OrderIso.symm_apply_apply]
  have hge_int : ∀ X : Finset P,
      f (ϕ.symm (idealInterior X)) ≤ sfmLatticeExtension L f M X := by
    intro X
    simp only [sfmLatticeExtension]
    have hcle : ((idealInteriorFinset X).card : ℝ) ≤ (X.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (idealInteriorFinset_subset X)
    have hmul : 0 ≤ M * ((X.card : ℝ) - ((idealInteriorFinset X).card : ℝ)) :=
      mul_nonneg hM_pos.le (sub_nonneg.mpr hcle)
    linarith
  refine ⟨M, hM_pos, hsub_ext, hagree, hge_int, ?_⟩
  intro X hXmin
  have hXle := hXmin (LatticeHom.birkhoffFinset (ϕ.symm (idealInterior X)))
  rw [hagree] at hXle
  have hsub := idealInteriorFinset_subset X
  have hcard_le : (idealInteriorFinset X).card ≤ X.card := Finset.card_le_card hsub
  have hcard_eq : (idealInteriorFinset X).card = X.card := by
    by_contra hne
    have hlt_real : ((idealInteriorFinset X).card : ℝ) < (X.card : ℝ) := by
      exact_mod_cast lt_of_le_of_ne hcard_le hne
    have hgt : f (ϕ.symm (idealInterior X)) < sfmLatticeExtension L f M X := by
      simp only [sfmLatticeExtension]
      have : 0 < M * ((X.card : ℝ) - ((idealInteriorFinset X).card : ℝ)) :=
        mul_pos hM_pos (sub_pos.mpr hlt_real)
      linarith
    linarith
  have hset_eq : idealInteriorFinset X = X := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hlow_X : IsLowerSet (X : Set P) := by
    rw [← hset_eq]
    exact (idealInterior X).lower'
  refine ⟨hlow_X, fun a => ?_⟩
  have hXa := hXmin (LatticeHom.birkhoffFinset a)
  rw [hagree] at hXa
  exact (hge_int X).trans hXa

end Preliminaries

/-! ### Section 2.3: Directed Graphs, Minimum `s`–`t` Cuts, and Predecessor Order -/

section MinCutsBasic

variable {V : Type*}

/-- Path predecessor-successor relation `X ≤ Y` on `s`–`t` cuts (Section 2.3, `main.tex:370`):
every simple `s`–`t` path in `G` meets an edge of `X` at or before any edge of `Y`. -/
def CutLE (G : Digraph V) (s t : V) (X Y : Finset (V × V)) : Prop :=
  ∀ p, G.IsDipath s t p →
    ∀ i (hi : i < (p.zip p.tail).length),
      (p.zip p.tail)[i] ∈ Y →
      ∃ j ≤ i, ∃ hj : j < (p.zip p.tail).length, (p.zip p.tail)[j] ∈ X

/-- Characterization of `CutLE`. -/
theorem cutLE_iff {G : Digraph V} {s t : V} {X Y : Finset (V × V)} :
    CutLE G s t X Y ↔
      ∀ p, G.IsDipath s t p →
        ∀ i (hi : i < (p.zip p.tail).length),
          (p.zip p.tail)[i] ∈ Y →
          ∃ j ≤ i, ∃ hj : j < (p.zip p.tail).length, (p.zip p.tail)[j] ∈ X :=
  Iff.rfl

/-- The unit-capacity flow network on `G` with source `s` and sink `t`. -/
@[expose] def unitNetwork (G : Digraph V) [DecidableRel G.Adj] (s t : V) : Network V where
  cap u v := if G.Adj u v then 1 else 0
  s := s
  t := t

/-- Source vertex projection of `unitNetwork G s t`. -/
theorem unitNetwork_s (G : Digraph V) [DecidableRel G.Adj] (s t : V) :
    (unitNetwork G s t).s = s := rfl

/-- Sink vertex projection of `unitNetwork G s t`. -/
theorem unitNetwork_t (G : Digraph V) [DecidableRel G.Adj] (s t : V) :
    (unitNetwork G s t).t = t := rfl

/-- Capacity function projection of `unitNetwork G s t`. -/
theorem unitNetwork_cap (G : Digraph V) [DecidableRel G.Adj] (s t u v : V) :
    (unitNetwork G s t).cap u v = if G.Adj u v then 1 else 0 := rfl

end MinCutsBasic

section MinCutsFinite

variable {V : Type*} [Fintype V]

/-- The finite set of directed arcs `E(G)` of a `Digraph V`. -/
def arcSet (G : Digraph V) [DecidableRel G.Adj] : Finset (V × V) :=
  Finset.univ.filter fun e => G.Adj e.1 e.2

/-- Membership in `arcSet G`. -/
@[simp]
theorem mem_arcSet {G : Digraph V} [DecidableRel G.Adj] {e : V × V} :
    e ∈ arcSet G ↔ G.Adj e.1 e.2 := by
  simp [arcSet]

/-- `X ⊆ E(G)` is an `s`–`t` edge cut of `G` if removing `X` destroys every simple directed `s`–`t`
path in `G` (Section 2.3, `main.tex:362`). -/
def IsSTCut (G : Digraph V) [DecidableRel G.Adj] (s t : V) (X : Finset (V × V)) : Prop :=
  X ⊆ arcSet G ∧ G.IsArcCut s t X

/-- Characterization of `IsSTCut`. -/
theorem isSTCut_iff {G : Digraph V} [DecidableRel G.Adj] {s t : V} {X : Finset (V × V)} :
    IsSTCut G s t X ↔ X ⊆ arcSet G ∧ G.IsArcCut s t X :=
  Iff.rfl

/-- Every `s`–`t` cut is a subset of `arcSet G`. -/
theorem IsSTCut.subset_arcSet {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    {X : Finset (V × V)} (h : IsSTCut G s t X) : X ⊆ arcSet G :=
  h.1

/-- Every `s`–`t` cut destroys all simple `s`–`t` dipaths. -/
theorem IsSTCut.isArcCut {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    {X : Finset (V × V)} (h : IsSTCut G s t X) : G.IsArcCut s t X :=
  h.2

/-- The minimum `s`–`t` cut size `λ(G)` (Section 2.3, `main.tex:362`). -/
noncomputable def minCutSize (G : Digraph V) [DecidableRel G.Adj] (s t : V) : ℕ :=
  sInf {k : ℕ | ∃ X : Finset (V × V), IsSTCut G s t X ∧ X.card = k}

/-- `X` is a minimum `s`–`t` edge cut of `G` (i.e. `X ∈ Γ_G(s, t)`, Section 2.3,
`main.tex:362`). -/
def IsMinSTCut (G : Digraph V) [DecidableRel G.Adj] (s t : V) (X : Finset (V × V)) : Prop :=
  IsSTCut G s t X ∧ ∀ Y : Finset (V × V), IsSTCut G s t Y → X.card ≤ Y.card

/-- Characterization of `IsMinSTCut`. -/
theorem isMinSTCut_iff {G : Digraph V} [DecidableRel G.Adj] {s t : V} {X : Finset (V × V)} :
    IsMinSTCut G s t X ↔ IsSTCut G s t X ∧ ∀ Y, IsSTCut G s t Y → X.card ≤ Y.card :=
  Iff.rfl

/-- Every minimum `s`–`t` cut is an `s`–`t` cut. -/
theorem IsMinSTCut.isSTCut {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    {X : Finset (V × V)} (h : IsMinSTCut G s t X) : IsSTCut G s t X :=
  h.1

/-- Every minimum `s`–`t` cut has cardinality at most that of any `s`–`t` cut. -/
theorem IsMinSTCut.card_le {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    {X Y : Finset (V × V)} (hX : IsMinSTCut G s t X) (hY : IsSTCut G s t Y) :
    X.card ≤ Y.card :=
  hX.2 Y hY

/-- Every minimum `s`–`t` cut has cardinality `minCutSize G s t`. -/
theorem IsMinSTCut.card_eq_minCutSize {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    {X : Finset (V × V)} (hX : IsMinSTCut G s t X) :
    X.card = minCutSize G s t := by
  apply le_antisymm
  · exact le_csInf ⟨X.card, X, hX.1, rfl⟩ fun k ⟨Y, hY, hYk⟩ => hYk ▸ hX.2 Y hY
  · exact Nat.sInf_le ⟨X, hX.1, rfl⟩

/-- `minCutSize G s t ≤ X.card` for every `s`–`t` cut `X`. -/
theorem minCutSize_le_card {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    {X : Finset (V × V)} (hX : IsSTCut G s t X) :
    minCutSize G s t ≤ X.card :=
  Nat.sInf_le ⟨X, hX, rfl⟩

/-- `IsMinSTCut` is equivalent to being an `s`–`t` cut of cardinality `minCutSize G s t`. -/
theorem isMinSTCut_iff_card_eq {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    {X : Finset (V × V)} :
    IsMinSTCut G s t X ↔ IsSTCut G s t X ∧ X.card = minCutSize G s t :=
  ⟨fun h => ⟨h.1, h.card_eq_minCutSize⟩,
    fun ⟨h1, h2⟩ => ⟨h1, fun _ hY => h2 ▸ minCutSize_le_card hY⟩⟩

/-- The type `Γ_G(s, t)` of minimum `s`–`t` edge cuts of `G` (Section 2.3, `main.tex:362`). -/
@[ext]
structure MinCut (G : Digraph V) [DecidableRel G.Adj] (s t : V) where
  /-- The underlying set of directed arcs in the cut. -/
  edges : Finset (V × V)
  /-- Proof that `edges` is a minimum `s`–`t` cut. -/
  isMin : IsMinSTCut G s t edges

/-- `MinCut G s t` is finite. -/
instance instFiniteMinCut (G : Digraph V) [DecidableRel G.Adj] (s t : V) :
    Finite (MinCut G s t) :=
  Finite.of_injective MinCut.edges fun _ _ h => MinCut.ext h

/-- The set of vertices reachable from `s` in `G \ X`. -/
noncomputable def reachSet (G : Digraph V) (X : Finset (V × V)) (s : V) : Finset V := by
  classical
  exact Finset.univ.filter fun v =>
    Relation.ReflTransGen (fun a b => G.Adj a b ∧ (a, b) ∉ X) s v

/-- Membership in `reachSet G X s`. -/
theorem mem_reachSet {G : Digraph V} {X : Finset (V × V)} {s v : V} :
    v ∈ reachSet G X s ↔ Relation.ReflTransGen (fun a b => G.Adj a b ∧ (a, b) ∉ X) s v := by
  classical
  simp [reachSet]

/-- The source `s` always belongs to `reachSet G X s`. -/
theorem self_mem_reachSet (G : Digraph V) (X : Finset (V × V)) (s : V) :
    s ∈ reachSet G X s :=
  mem_reachSet.mpr Relation.ReflTransGen.refl

/-- Every cut-edge set `G.outArcs S` is a subset of `arcSet G`. -/
theorem outArcs_subset_arcSet [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] (S : Finset V) :
    G.outArcs S ⊆ arcSet G := by
  intro e he
  rw [Digraph.mem_outArcs] at he
  exact mem_arcSet.mpr he.2.2

/-- Cut capacity in `unitNetwork G s t` equals the cardinality of `G.outArcs S`. -/
theorem cutCapacity_unitNetwork [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] (s t : V)
    (S : Finset V) :
    (unitNetwork G s t).cutCapacity S = (G.outArcs S).card := by
  rw [Digraph.outArcs, Finset.card_filter, Finset.sum_product]
  rfl

/-- Every vertex-partition cut `S` (`s ∈ S`, `t ∉ S`) induces an `s`–`t` edge cut `G.outArcs S`. -/
theorem isSTCut_outArcs [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] {s t : V}
    {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) : IsSTCut G s t (G.outArcs S) :=
  ⟨outArcs_subset_arcSet G S, Digraph.isArcCut_outArcs G hs ht⟩

/-- When `s ≠ t`, there exists at least one minimum `s`–`t` cut. -/
theorem exists_isMinSTCut (G : Digraph V) [DecidableRel G.Adj] {s t : V} (hst : s ≠ t) :
    ∃ X : Finset (V × V), IsMinSTCut G s t X := by
  classical
  have hne : {k : ℕ | ∃ X : Finset (V × V), IsSTCut G s t X ∧ X.card = k}.Nonempty :=
    ⟨(G.outArcs {s}).card, G.outArcs {s},
      isSTCut_outArcs G (Finset.mem_singleton_self s) (by simp [hst.symm]), rfl⟩
  obtain ⟨X, hX, hcard⟩ := Nat.sInf_mem hne
  exact ⟨X, isMinSTCut_iff_card_eq.mpr ⟨hX, hcard⟩⟩

/-- The intersection of reach sets of a nonempty collection `W` of minimum cuts. -/
noncomputable def leftmostVertexCut [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] {s t : V}
    (W : Finset (MinCut G s t)) (hW : W.Nonempty) : Finset V :=
  W.inf' hW fun X => reachSet G X.edges s

/-- The union of reach sets of a collection `W` of minimum cuts. -/
noncomputable def rightmostVertexCut [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] {s t : V}
    (W : Finset (MinCut G s t)) : Finset V :=
  W.biUnion fun X => reachSet G X.edges s

/-- The leftmost `s`–`t` mincut `S_min(W)` of a nonempty set `W ⊆ Γ_G(s, t)` (Section 2.3,
`main.tex:367`). -/
noncomputable def leftmostCut [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] {s t : V}
    (W : Finset (MinCut G s t)) (hW : W.Nonempty) : Finset (V × V) :=
  G.outArcs (leftmostVertexCut G W hW)

/-- The rightmost `s`–`t` mincut `S_max(W)` of a collection `W ⊆ Γ_G(s, t)` (Section 2.3,
`main.tex:367`). -/
noncomputable def rightmostCut [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] {s t : V}
    (W : Finset (MinCut G s t)) : Finset (V × V) :=
  G.outArcs (rightmostVertexCut G W)

/-- Binary leftmost cut `S_min(X ∪ Y)` of two minimum `s`–`t` cuts `X` and `Y`. -/
noncomputable def pairLeftmostCut [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] {s t : V}
    (X Y : MinCut G s t) : Finset (V × V) :=
  G.outArcs (reachSet G X.edges s ∩ reachSet G Y.edges s)

/-- `pairLeftmostCut` as outgoing arcs of the intersected reach sets. -/
theorem pairLeftmostCut_eq_outArcs [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] {s t : V}
    (X Y : MinCut G s t) :
    pairLeftmostCut G X Y = G.outArcs (reachSet G X.edges s ∩ reachSet G Y.edges s) := by
  rfl

/-- Binary rightmost cut `S_max(X ∪ Y)` of two minimum `s`–`t` cuts `X` and `Y`. -/
noncomputable def pairRightmostCut [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] {s t : V}
    (X Y : MinCut G s t) : Finset (V × V) :=
  G.outArcs (reachSet G X.edges s ∪ reachSet G Y.edges s)

/-- `pairRightmostCut` as outgoing arcs of the unioned reach sets. -/
theorem pairRightmostCut_eq_outArcs [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] {s t : V}
    (X Y : MinCut G s t) :
    pairRightmostCut G X Y = G.outArcs (reachSet G X.edges s ∪ reachSet G Y.edges s) := by
  rfl

end MinCutsFinite

/-! ### Section 1 & Section 3: Diversity Measures and Edge Multiplicity -/

section Diversity

variable {α : Type*} [DecidableEq α] {k : ℕ}

/-- Pairwise-sum diversity `d_sum(X_1, …, X_k) = ∑_{1 ≤ i < j ≤ k} |X_i △ X_j|`
(Section 1, Eq. (1), `main.tex:207`). -/
def dSum (C : Fin k → Finset α) : ℕ :=
  ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (i < ·), (symmDiff (C i) (C j)).card

/-- The union of edge sets `E(C) = ⋃_{1 ≤ i ≤ k} X_i` (Section 3, `main.tex:380`). -/
def edgeUnion (C : Fin k → Finset α) : Finset α :=
  Finset.univ.biUnion C

/-- Coverage diversity `d_cov(X_1, …, X_k) = |⋃_{1 ≤ i ≤ k} X_i|`
(Section 1, Eq. (2), `main.tex:208`). -/
def dCov (C : Fin k → Finset α) : ℕ :=
  (edgeUnion C).card

/-- Reformulated bottleneck minimization objective `d̂_min(X_1, …, X_k) = max_{1 ≤ i < j ≤ k}
|X_i ∩ X_j|` (Section 5.3, `main.tex:1132`, over distinct indices `i < j`). -/
def dMinHat (C : Fin k → Finset α) : ℕ :=
  (Finset.univ.filter fun p : Fin k × Fin k => p.1 < p.2).sup fun p => (C p.1 ∩ C p.2).card

/-- Bottleneck diversity `d_min(X_1, …, X_k) = min_{1 ≤ i < j ≤ k} |X_i △ X_j|` for `2 ≤ k`
(Section 1, Eq. (3), `main.tex:209`, over distinct indices `i < j`). -/
noncomputable def dMin (C : Fin k → Finset α) : ℕ :=
  sInf {d : ℕ | ∃ i j : Fin k, i < j ∧ (symmDiff (C i) (C j)).card = d}

/-- Edge multiplicity `μ_e(C) = |{i : e ∈ X_i}|` (Section 3, `main.tex:381`). -/
def edgeMult (C : Fin k → Finset α) (e : α) : ℕ :=
  (Finset.univ.filter fun i : Fin k => e ∈ C i).card

/-- The set of shared edges `E_shr(C) = {e ∈ E(C) : μ_e(C) ≥ 2}` (Section 3, `main.tex:381`). -/
def sharedEdges (C : Fin k → Finset α) : Finset α :=
  (edgeUnion C).filter fun e => 2 ≤ edgeMult C e

/-- Minimization reformulation `d̂_sum(C) = ∑_{e ∈ E_shr(C)} C(μ_e(C), 2)`
(Section 3, Eq. (6), `main.tex:403`). -/
def dSumHat (C : Fin k → Finset α) : ℕ :=
  ∑ e ∈ sharedEdges C, (edgeMult C e).choose 2

/-- Minimization reformulation `d̂_cov(C) = ∑_{e ∈ E_shr(C)} (μ_e(C) - 1)`
(Section 3, Eq. (7), `main.tex:404`). -/
def dCovHat (C : Fin k → Finset α) : ℕ :=
  ∑ e ∈ sharedEdges C, (edgeMult C e - 1)

/-- Characterization of `dMinHat C ≤ ℓ`. -/
theorem dMinHat_le_iff {C : Fin k → Finset α} {ℓ : ℕ} :
    dMinHat C ≤ ℓ ↔ ∀ i j : Fin k, i < j → (C i ∩ C j).card ≤ ℓ := by
  simp only [dMinHat, Finset.sup_le_iff, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.forall]

/-- `dCov C` equals the cardinality of `edgeUnion C`. -/
theorem dCov_eq_card_edgeUnion (C : Fin k → Finset α) :
    dCov C = (edgeUnion C).card := by
  rfl

/-- `edgeMult C e` equals the cardinality of `{i : Fin k | e ∈ C i}`. -/
theorem edgeMult_eq_card_filter (C : Fin k → Finset α) (e : α) :
    edgeMult C e = (Finset.univ.filter fun i : Fin k => e ∈ C i).card := by
  rfl

/-- Membership in `edgeUnion C`. -/
@[simp]
theorem mem_edgeUnion {C : Fin k → Finset α} {e : α} :
    e ∈ edgeUnion C ↔ ∃ i : Fin k, e ∈ C i := by
  simp [edgeUnion]

/-- `e ∈ edgeUnion C` iff `1 ≤ edgeMult C e`. -/
theorem mem_edgeUnion_iff_pos_edgeMult {C : Fin k → Finset α} {e : α} :
    e ∈ edgeUnion C ↔ 1 ≤ edgeMult C e := by
  rw [mem_edgeUnion, edgeMult, Nat.one_le_iff_ne_zero, Finset.card_ne_zero, Finset.Nonempty]
  simp

/-- `e ∉ edgeUnion C` iff `edgeMult C e = 0`. -/
theorem notMem_edgeUnion_iff_edgeMult_eq_zero {C : Fin k → Finset α} {e : α} :
    e ∉ edgeUnion C ↔ edgeMult C e = 0 := by
  rw [mem_edgeUnion_iff_pos_edgeMult]; omega

/-- Membership in `sharedEdges C`. -/
theorem mem_sharedEdges_iff {C : Fin k → Finset α} {e : α} :
    e ∈ sharedEdges C ↔ 2 ≤ edgeMult C e := by
  simp only [sharedEdges, Finset.mem_filter, mem_edgeUnion_iff_pos_edgeMult]
  exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

/-- Every edge not in `sharedEdges C` contributes `0` to `Choose(μ_e(C), 2)`. -/
theorem choose_two_edgeMult_eq_zero_of_notMem_sharedEdges {C : Fin k → Finset α} {e : α}
    (he : e ∉ sharedEdges C) : (edgeMult C e).choose 2 = 0 := by
  rw [mem_sharedEdges_iff] at he
  exact Nat.choose_eq_zero_of_lt (by omega)

/-- Every edge not in `sharedEdges C` satisfies `μ_e(C) - 1 = 0`. -/
theorem edgeMult_sub_one_eq_zero_of_notMem_sharedEdges {C : Fin k → Finset α} {e : α}
    (he : e ∉ sharedEdges C) : edgeMult C e - 1 = 0 := by
  rw [mem_sharedEdges_iff] at he
  omega

/-- `dSumHat C` equals the sum of `Choose(μ_e(C), 2)` over any superset `E ⊇ E(C)`. -/
theorem dSumHat_eq_sum_superset {C : Fin k → Finset α} {E : Finset α}
    (hE : edgeUnion C ⊆ E) :
    dSumHat C = ∑ e ∈ E, (edgeMult C e).choose 2 := by
  rw [dSumHat]
  refine Finset.sum_subset (fun e he => hE (Finset.mem_filter.mp he).1) fun e _ hne => ?_
  exact choose_two_edgeMult_eq_zero_of_notMem_sharedEdges hne

/-- `dCovHat C` equals the sum of `μ_e(C) - 1` over any superset `E ⊇ E(C)`. -/
theorem dCovHat_eq_sum_superset {C : Fin k → Finset α} {E : Finset α}
    (hE : edgeUnion C ⊆ E) :
    dCovHat C = ∑ e ∈ E, (edgeMult C e - 1) := by
  rw [dCovHat]
  refine Finset.sum_subset (fun e he => hE (Finset.mem_filter.mp he).1) fun e _ hne => ?_
  exact edgeMult_sub_one_eq_zero_of_notMem_sharedEdges hne

/-- Sum of pairwise intersection cardinalities equals `dSumHat C`. -/
theorem sum_inter_card_eq_dSumHat (C : Fin k → Finset α) :
    ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (i < ·), (C i ∩ C j).card = dSumHat C := by
  have h1 : ∀ i j : Fin k,
      (C i ∩ C j).card = ∑ e ∈ edgeUnion C, if e ∈ C i ∧ e ∈ C j then 1 else 0 := by
    intro i j
    rw [← Finset.card_filter]
    congr 1
    ext e
    simp only [Finset.mem_inter, Finset.mem_filter, mem_edgeUnion]
    exact ⟨fun ⟨hi, hj⟩ => ⟨⟨i, hi⟩, hi, hj⟩, fun h => h.2⟩
  simp_rw [h1]
  have hcomm : ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (i < ·),
      ∑ e ∈ edgeUnion C, (if e ∈ C i ∧ e ∈ C j then 1 else 0) =
      ∑ e ∈ edgeUnion C, ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (i < ·),
        (if e ∈ C i ∧ e ∈ C j then 1 else 0) := by
    calc ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (i < ·),
            ∑ e ∈ edgeUnion C, (if e ∈ C i ∧ e ∈ C j then 1 else 0)
        = ∑ i : Fin k, ∑ e ∈ edgeUnion C, ∑ j ∈ Finset.univ.filter (i < ·),
            (if e ∈ C i ∧ e ∈ C j then 1 else 0) := by
          congr 1; ext i; exact Finset.sum_comm
      _ = ∑ e ∈ edgeUnion C, ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (i < ·),
            (if e ∈ C i ∧ e ∈ C j then 1 else 0) := Finset.sum_comm
  rw [hcomm, dSumHat_eq_sum_superset (subset_refl _)]
  refine Finset.sum_congr rfl fun e _ => ?_
  let S : Finset (Fin k) := Finset.univ.filter fun i => e ∈ C i
  have hcard : S.card = edgeMult C e := rfl
  rw [← hcard]
  have hpair : ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (i < ·),
      (if e ∈ C i ∧ e ∈ C j then 1 else 0) =
      ((S ×ˢ S).filter fun p : Fin k × Fin k => p.1 < p.2).card := by
    rw [Finset.card_filter, Finset.sum_product]
    have hS : ∀ i : Fin k,
        ∑ j ∈ Finset.univ.filter (i < ·), (if e ∈ C i ∧ e ∈ C j then 1 else 0) =
        if i ∈ S then ∑ j ∈ S, (if i < j then 1 else 0) else 0 := by
      intro i
      by_cases hi : i ∈ S
      · have hei : e ∈ C i := (Finset.mem_filter.mp hi).2
        simp only [hi, ↓reduceIte, hei, true_and]
        rw [← Finset.card_filter, ← Finset.card_filter]
        congr 1
        ext j
        simp [S, and_comm]
      · have hei : e ∉ C i := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [hi, hei]
    simp_rw [hS, ← Finset.sum_filter]
    congr 1
    ext i
    simp [S]
  rw [hpair]
  have hpow : ((S ×ˢ S).filter fun p : Fin k × Fin k => p.1 < p.2).card =
      (S.powersetCard 2).card := by
    refine Finset.card_bij (fun p _ => {p.1, p.2}) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx => ?_, Finset.card_pair hp.2.ne⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> [exact hp.1.1; exact hp.1.2]
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
      have h1mem : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin k)) := heq ▸ Finset.mem_insert_self _ _
      have h2mem : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin k)) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1mem h2mem
      rcases h1mem with h11 | h12 <;> rcases h2mem with h21 | h22
      · exact absurd (h11.trans h21.symm) hp₁.2.ne
      · exact Prod.ext h11 h22
      · exfalso; have := hp₁.2; have := hp₂.2; omega
      · exact absurd (h12.trans h22.symm) hp₁.2.ne
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hT.2
      have ha : a ∈ S := hT.1 (Finset.mem_insert_self _ _)
      have hb : b ∈ S := hT.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), by simp [ha, hb, hlt], rfl⟩
      · exact ⟨(b, a), by simp [ha, hb, hgt], Finset.pair_comm b a⟩
  rw [hpow, Finset.card_powersetCard]

/-- **Equation (4)** (Section 3, `main.tex:389`): when every cut `C i` has cardinality `λ`,
`d_sum(C) + 2 * d̂_sum(C) = 2 * λ * Choose(k, 2)`. -/
theorem dSum_add_two_mul_dSumHat {C : Fin k → Finset α} {lam : ℕ}
    (hcard : ∀ i : Fin k, (C i).card = lam) :
    dSum C + 2 * dSumHat C = 2 * (lam * k.choose 2) := by
  have hsd : ∀ i j : Fin k,
      (symmDiff (C i) (C j)).card + 2 * (C i ∩ C j).card = 2 * lam := by
    intro i j
    have hu := Finset.card_union_add_card_inter (C i) (C j)
    have hsd_eq : symmDiff (C i) (C j) = (C i ∪ C j) \ (C i ∩ C j) := by
      ext x; simp [Finset.mem_symmDiff]; tauto
    have hsub : C i ∩ C j ⊆ C i ∪ C j := Finset.inter_subset_union
    have hcs := Finset.card_sdiff_of_subset hsub
    have hle : (C i ∩ C j).card ≤ (C i ∪ C j).card := Finset.card_le_card hsub
    have hi := hcard i; have hj := hcard j
    rw [hsd_eq, hcs]
    omega
  rw [← sum_inter_card_eq_dSumHat C, dSum, Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib, hsd]
  have hpairs : ∑ i : Fin k, ∑ _j ∈ Finset.univ.filter (i < ·), (2 * lam) =
      2 * (lam * (Finset.univ.filter fun p : Fin k × Fin k => p.1 < p.2).card) := by
    have hcard_pairs :
        (Finset.univ.filter fun p : Fin k × Fin k => p.1 < p.2).card =
        ∑ i : Fin k, (Finset.univ.filter (i < ·)).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      congr 1; ext i; rw [Finset.card_filter]
    rw [hcard_pairs]
    simp only [Finset.sum_const, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum]
    congr 1; ext i; ring
  rw [hpairs]
  have hch : (Finset.univ.filter fun p : Fin k × Fin k => p.1 < p.2).card = k.choose 2 := by
    have hpow : (Finset.univ.filter fun p : Fin k × Fin k => p.1 < p.2).card =
        ((Finset.univ : Finset (Fin k)).powersetCard 2).card := by
      refine Finset.card_bij (fun p _ => {p.1, p.2}) ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter] at hp
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, Finset.card_pair hp.2.ne⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        rw [Finset.mem_filter] at hp₁ hp₂
        have h1mem : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin k)) := heq ▸ Finset.mem_insert_self _ _
        have h2mem : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin k)) :=
          heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1mem h2mem
        rcases h1mem with h11 | h12 <;> rcases h2mem with h21 | h22
        · exact absurd (h11.trans h21.symm) hp₁.2.ne
        · exact Prod.ext h11 h22
        · exfalso; have := hp₁.2; have := hp₂.2; omega
        · exact absurd (h12.trans h22.symm) hp₁.2.ne
      · intro T hT
        rw [Finset.mem_powersetCard] at hT
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hT.2
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact ⟨(a, b), by simp [hlt], rfl⟩
        · exact ⟨(b, a), by simp [hgt], Finset.pair_comm b a⟩
    rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hch]

/-- Sum of multiplicities over `edgeUnion C` equals `∑ i, (C i).card`. -/
theorem sum_edgeMult_eq_sum_card (C : Fin k → Finset α) :
    ∑ e ∈ edgeUnion C, edgeMult C e = ∑ i : Fin k, (C i).card := by
  have h1 : ∀ e : α, edgeMult C e = ∑ i : Fin k, if e ∈ C i then 1 else 0 := fun e => by
    rw [edgeMult, Finset.card_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  congr 1; ext i
  rw [← Finset.card_filter]
  congr 1; ext e
  simp only [Finset.mem_filter, mem_edgeUnion]
  exact ⟨fun h => h.2, fun h => ⟨⟨i, h⟩, h⟩⟩

/-- **Equation (5)** (Section 3, `main.tex:390`): when every cut `C i` has cardinality `λ`,
`d_cov(C) + d̂_cov(C) = k * λ`. -/
theorem dCov_add_dCovHat {C : Fin k → Finset α} {lam : ℕ}
    (hcard : ∀ i : Fin k, (C i).card = lam) :
    dCov C + dCovHat C = k * lam := by
  rw [dCov, dCovHat_eq_sum_superset (subset_refl _)]
  have h1 : (edgeUnion C).card + ∑ e ∈ edgeUnion C, (edgeMult C e - 1) =
      ∑ e ∈ edgeUnion C, edgeMult C e := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e he => ?_
    have hpos := mem_edgeUnion_iff_pos_edgeMult.mp he
    omega
  rw [h1, sum_edgeMult_eq_sum_card]
  simp [hcard]

/-- Duality between `dMin` and `dMinHat` for uniform-size collections of at least two cuts. -/
theorem dMin_add_two_mul_dMinHat {C : Fin k → Finset α} {lam : ℕ} (hk : 2 ≤ k)
    (hcard : ∀ i : Fin k, (C i).card = lam) :
    dMin C + 2 * dMinHat C = 2 * lam := by
  have hsd : ∀ i j : Fin k,
      (symmDiff (C i) (C j)).card + 2 * (C i ∩ C j).card = 2 * lam := by
    intro i j
    have hu := Finset.card_union_add_card_inter (C i) (C j)
    have hsd_eq : symmDiff (C i) (C j) = (C i ∪ C j) \ (C i ∩ C j) := by
      ext x; simp [Finset.mem_symmDiff]; tauto
    have hsub : C i ∩ C j ⊆ C i ∪ C j := Finset.inter_subset_union
    have hcs := Finset.card_sdiff_of_subset hsub
    have hle : (C i ∩ C j).card ≤ (C i ∪ C j).card := Finset.card_le_card hsub
    have hi := hcard i; have hj := hcard j
    rw [hsd_eq, hcs]
    omega
  have hlt01 : (⟨0, by omega⟩ : Fin k) < ⟨1, by omega⟩ := by
    change (0 : ℕ) < 1; omega
  have hne : {d : ℕ | ∃ i j : Fin k, i < j ∧ (symmDiff (C i) (C j)).card = d}.Nonempty :=
    ⟨(symmDiff (C ⟨0, by omega⟩) (C ⟨1, by omega⟩)).card,
      ⟨0, by omega⟩, ⟨1, by omega⟩, hlt01, rfl⟩
  have hmin_mem := Nat.sInf_mem hne
  obtain ⟨i₀, j₀, hij₀, hmin_eq⟩ := hmin_mem
  have hle_all : ∀ i j : Fin k, i < j → dMin C ≤ (symmDiff (C i) (C j)).card :=
    fun i j hij => Nat.sInf_le ⟨i, j, hij, rfl⟩
  have hpair_ne : (Finset.univ.filter fun p : Fin k × Fin k => p.1 < p.2).Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [hlt01]⟩
  obtain ⟨⟨i₁, j₁⟩, hp₁, hmax_eq⟩ :=
    Finset.exists_mem_eq_sup _ hpair_ne fun p => (C p.1 ∩ C p.2).card
  rw [Finset.mem_filter] at hp₁
  have h1 : dMin C + 2 * dMinHat C ≤ 2 * lam := by
    have := hle_all i₁ j₁ hp₁.2
    have := hsd i₁ j₁
    dsimp only [dMinHat] at *
    omega
  have h2 : 2 * lam ≤ dMin C + 2 * dMinHat C := by
    have hle_hat : (C i₀ ∩ C j₀).card ≤ dMinHat C :=
      dMinHat_le_iff.mp le_rfl i₀ j₀ hij₀
    have := hsd i₀ j₀
    dsimp only [dMin] at hmin_eq ⊢
    omega
  omega

end Diversity

end Papers.arxiv_2303_07290
