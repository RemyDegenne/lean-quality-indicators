module

public import PaperLib.Combinatorics.SimpleGraph.DistinguishingColoring.Basic
public import Mathlib.SetTheory.Ordinal.Rank

import PaperLib.Combinatorics.SimpleGraph.RootedTree
import Mathlib.SetTheory.Cardinal.Arithmetic
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Uniqueness of Infinite Regular Trees and Babai's Asymmetric Trees

Graph-theoretic infrastructure under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) establishing the uniqueness up to isomorphism of infinite $\alpha$-cardinal-regular
trees ($\aleph_0 \le \alpha$) via level-by-level parent-preserving bijections, together with
Babai's ordinal chain construction producing $2^\alpha$ pairwise non-isomorphic asymmetric trees of
order $\alpha$ without isolated vertices.

## Main definitions

- `PaperLib.SimpleGraph.cardinalRegularTree`: canonical $\alpha$-cardinal-regular tree on
  finite words over `α.out`.
- `PaperLib.SimpleGraph.BabaiChain`, `PaperLib.SimpleGraph.babaiOrdinalRoot`,
  `PaperLib.SimpleGraph.babaiOrdinalTree`: vertex carrier, root, and graph structure of Babai's
  ordinal chain tree $T_S$.
- `PaperLib.SimpleGraph.BabaiChildRel`, `PaperLib.SimpleGraph.instWellFoundedBabaiChildRel`:
  well-founded downward child relation on `BabaiChain α S`.

## Main results

- **Canonical $\alpha$-regular tree and uniqueness up to isomorphism**:
  `PaperLib.SimpleGraph.cardinalRegularTree_adj_def`,
  `PaperLib.SimpleGraph.cardinalRegularTree_adj`,
  `PaperLib.SimpleGraph.cardinalRegularTree_adj_cons_self`,
  `PaperLib.SimpleGraph.cardinalRegularTree_adj_self_cons`,
  `PaperLib.SimpleGraph.connected_cardinalRegularTree`,
  `PaperLib.SimpleGraph.isAcyclic_cardinalRegularTree`,
  `PaperLib.SimpleGraph.isTree_cardinalRegularTree`,
  `PaperLib.SimpleGraph.isCardinalRegular_cardinalRegularTree`,
  `PaperLib.SimpleGraph.IsTree.mk_eq_of_isCardinalRegular`,
  `PaperLib.SimpleGraph.IsTree.mk_edgeSet_eq_of_isCardinalRegular`,
  `PaperLib.SimpleGraph.IsTree.exists_iso_apply_eq_of_isCardinalRegular`,
  `PaperLib.SimpleGraph.IsTree.nonempty_iso_of_isCardinalRegular`.
- **Babai's ordinal chain trees and $2^\alpha$ asymmetric trees**:
  `PaperLib.SimpleGraph.BabaiChain.ext`, `PaperLib.SimpleGraph.BabaiChain.singleton`,
  `PaperLib.SimpleGraph.BabaiChain.val_singleton`, `PaperLib.SimpleGraph.babaiOrdinalRoot_def`,
  `PaperLib.SimpleGraph.val_babaiOrdinalRoot`, `PaperLib.SimpleGraph.babaiOrdinalTree_adj_def`,
  `PaperLib.SimpleGraph.babaiOrdinalTree_adj`, `PaperLib.SimpleGraph.connected_babaiOrdinalTree`,
  `PaperLib.SimpleGraph.isAcyclic_babaiOrdinalTree`,
  `PaperLib.SimpleGraph.isTree_babaiOrdinalTree`, `PaperLib.SimpleGraph.dist_babaiOrdinalRoot`,
  `PaperLib.SimpleGraph.mk_babaiChain_eq`,
  `PaperLib.SimpleGraph.hasNoIsolatedVertices_babaiOrdinalTree`,
  `PaperLib.SimpleGraph.cardinalDegree_babaiOrdinalRoot`,
  `PaperLib.SimpleGraph.cardinalDegree_babaiOrdinalTree_cons`,
  `PaperLib.SimpleGraph.cardinalDegree_babaiOrdinalTree_lt_of_ne_root`,
  `PaperLib.SimpleGraph.cardinalDegree_babaiOrdinalTree_eq_iff`,
  `PaperLib.SimpleGraph.babaiChildRel_def`, `PaperLib.SimpleGraph.babaiChildRel_iff`,
  `PaperLib.SimpleGraph.rank_babaiChildRel_cons`,
  `PaperLib.SimpleGraph.isAsymmetric_babaiOrdinalTree`,
  `PaperLib.SimpleGraph.nonempty_iso_babaiOrdinalTree_iff`,
  `PaperLib.SimpleGraph.exists_family_isAsymmetric_isTree_of_aleph0_le`.
- **Finite contrast witness**: `PaperLib.SimpleGraph.not_isAsymmetric_of_isTree_fin_two`.

## References

- L. Babai, *Asymmetric trees with two prescribed degrees*, Acta Mathematica Academiae Scientiarum
  Hungaricae **29** (1977), no. 1–2, 193–200, DOI: `10.1007/bf01896481`.
- W. Imrich, S. Klavžar, and V. Trofimov, *Distinguishing Infinite Graphs*, Electronic Journal of
  Combinatorics **14** (2007), no. 1, DOI: `10.37236/954`.
- R. Diestel, *Graph Theory*, 6th ed., Graduate Texts in Mathematics **173**, Springer, 2025,
  DOI: `10.1007/978-3-662-70107-2`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph
open scoped Cardinal

universe u

/-! ### 1. Canonical $\alpha$-Regular Tree and Uniqueness Up to Isomorphism -/

section CardinalRegularTree

/-- Canonical tree model on finite words `List α.out`, in which two words are adjacent iff one is
obtained from the other by prepending a single letter. When `ℵ₀ ≤ α`, the empty word has degree
`#α.out = α` and every nonempty word `x :: rest` has degree `1 + α = α`, realizing the unique
`α`-cardinal-regular tree up to isomorphism. -/
@[expose] def cardinalRegularTree (α : Cardinal.{u}) : SimpleGraph (List α.out) where
  Adj l₁ l₂ := (∃ x, l₁ = x :: l₂) ∨ (∃ x, l₂ = x :: l₁)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun l h ↦ by
    rcases h with ⟨x, hx⟩ | ⟨x, hx⟩ <;>
      exact absurd (congrArg List.length hx) (by simp)⟩

/-- Definitional unfolding of adjacency in `PaperLib.SimpleGraph.cardinalRegularTree`. -/
lemma cardinalRegularTree_adj_def (α : Cardinal.{u}) (l₁ l₂ : List α.out) :
    (cardinalRegularTree α).Adj l₁ l₂ = ((∃ x, l₁ = x :: l₂) ∨ (∃ x, l₂ = x :: l₁)) := rfl

/-- Characterization of adjacency in `PaperLib.SimpleGraph.cardinalRegularTree`. -/
@[grind =]
theorem cardinalRegularTree_adj {α : Cardinal.{u}} {l₁ l₂ : List α.out} :
    (cardinalRegularTree α).Adj l₁ l₂ ↔ (∃ x, l₁ = x :: l₂) ∨ (∃ x, l₂ = x :: l₁) := Iff.rfl

/-- Prepending an element to a list yields an adjacent vertex in `cardinalRegularTree α`. -/
theorem cardinalRegularTree_adj_cons_self (α : Cardinal.{u}) (x : α.out) (l : List α.out) :
    (cardinalRegularTree α).Adj (x :: l) l :=
  Or.inl ⟨x, rfl⟩

/-- Every list is adjacent to any single-element extension in `cardinalRegularTree α`. -/
theorem cardinalRegularTree_adj_self_cons (α : Cardinal.{u}) (x : α.out) (l : List α.out) :
    (cardinalRegularTree α).Adj l (x :: l) :=
  Or.inr ⟨x, rfl⟩

/-- `cardinalRegularTree α` is connected for every cardinal `α`. -/
theorem connected_cardinalRegularTree (α : Cardinal.{u}) : (cardinalRegularTree α).Connected := by
  have hreach : ∀ l : List α.out, (cardinalRegularTree α).Reachable [] l := fun l ↦ by
    induction l with
    | nil => exact Reachable.refl []
    | cons x rest ih => exact ih.trans (cardinalRegularTree_adj_self_cons α x rest).reachable
  have : Nonempty (List α.out) := ⟨[]⟩
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

/-- `cardinalRegularTree α` is acyclic for every cardinal `α`. -/
theorem isAcyclic_cardinalRegularTree (α : Cardinal.{u}) : (cardinalRegularTree α).IsAcyclic := by
  refine isAcyclic_of_forall_adj_le_eq List.length fun v u w hvu hvw hu hw ↦ ?_
  have hvu' : ∃ x, v = x :: u := by
    rcases hvu with h | ⟨x, rfl⟩
    · exact h
    · simp at hu
  have hvw' : ∃ y, v = y :: w := by
    rcases hvw with h | ⟨y, rfl⟩
    · exact h
    · simp at hw
  obtain ⟨x, hx⟩ := hvu'
  obtain ⟨y, hy⟩ := hvw'
  exact (List.cons.inj (hx.symm.trans hy)).2

/-- `cardinalRegularTree α` is a tree for every cardinal `α`. -/
theorem isTree_cardinalRegularTree (α : Cardinal.{u}) : (cardinalRegularTree α).IsTree :=
  ⟨connected_cardinalRegularTree α, isAcyclic_cardinalRegularTree α⟩

private lemma one_add_eq_of_aleph0_le {α κ : Cardinal.{u}} (hα : Cardinal.aleph0 ≤ α)
    (heq : 1 + κ = α) : κ = α := by
  have hκ : Cardinal.aleph0 ≤ κ := by
    by_contra hlt
    have hlt' : κ < Cardinal.aleph0 := lt_of_not_ge hlt
    have hsum : 1 + κ < Cardinal.aleph0 :=
      Cardinal.add_lt_aleph0 Cardinal.one_lt_aleph0 hlt'
    exact (heq ▸ hsum).not_ge hα
  have h1 : 1 + κ = κ := by
    rw [add_comm, Cardinal.add_one_eq hκ]
  exact h1.symm.trans heq

/-- For every infinite cardinal `α` (`ℵ₀ ≤ α`), `cardinalRegularTree α` is `α`-cardinal-regular. -/
theorem isCardinalRegular_cardinalRegularTree {α : Cardinal.{u}} (hα : Cardinal.aleph0 ≤ α) :
    IsCardinalRegular (cardinalRegularTree α) α := by
  intro l
  cases l with
  | nil =>
    let f : α.out → (cardinalRegularTree α).neighborSet [] :=
      fun x ↦ ⟨[x], cardinalRegularTree_adj_self_cons α x []⟩
    have hf : Function.Bijective f := by
      refine ⟨fun x y h ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
      · exact (List.cons.inj (congrArg Subtype.val h)).1
      · rcases hw with ⟨x, hx⟩ | ⟨x, rfl⟩
        · simp at hx
        · exact ⟨x, rfl⟩
    rw [cardinalDegree_def]
    exact (Cardinal.mk_congr (Equiv.ofBijective f hf)).symm.trans (Cardinal.mk_out α)
  | cons x rest =>
    let g : PUnit.{u + 1} ⊕ α.out → (cardinalRegularTree α).neighborSet (x :: rest) :=
      Sum.elim (fun _ ↦ ⟨rest, cardinalRegularTree_adj_cons_self α x rest⟩)
        (fun y ↦ ⟨y :: x :: rest, cardinalRegularTree_adj_self_cons α y (x :: rest)⟩)
    have hg : Function.Bijective g := by
      refine ⟨?_, ?_⟩
      · rintro (⟨⟩ | y₁) (⟨⟩ | y₂) h
        · rfl
        · have hlen := congrArg (fun z : (cardinalRegularTree α).neighborSet _ ↦ z.1.length) h
          simp [g] at hlen; omega
        · have hlen := congrArg (fun z : (cardinalRegularTree α).neighborSet _ ↦ z.1.length) h
          simp [g] at hlen; omega
        · exact congrArg Sum.inr (List.cons.inj (congrArg Subtype.val h)).1
      · rintro ⟨w, ⟨z, hz⟩ | ⟨y, rfl⟩⟩
        · exact ⟨Sum.inl PUnit.unit, Subtype.ext (List.cons.inj hz).2⟩
        · exact ⟨Sum.inr y, rfl⟩
    rw [cardinalDegree_def, ← Cardinal.mk_congr (Equiv.ofBijective g hg)]
    simp only [Cardinal.mk_sum, Cardinal.mk_punit, Cardinal.mk_out, Cardinal.lift_id, add_comm]
    exact Cardinal.add_one_eq hα

/-- Every `α`-cardinal-regular tree of infinite degree (`ℵ₀ ≤ α`) has vertex cardinality `α`. -/
theorem IsTree.mk_eq_of_isCardinalRegular {V : Type u} {T : SimpleGraph V} (hT : T.IsTree)
    {α : Cardinal.{u}} (hα : Cardinal.aleph0 ≤ α) (hreg : IsCardinalRegular T α) :
    #V = α :=
  Connected.mk_eq_of_isCardinalRegular hT.connected hα hreg

/-- Every `α`-cardinal-regular tree of infinite degree (`ℵ₀ ≤ α`) has edge-set cardinality `α`. -/
theorem IsTree.mk_edgeSet_eq_of_isCardinalRegular {V : Type u} {T : SimpleGraph V} (hT : T.IsTree)
    {α : Cardinal.{u}} (hα : Cardinal.aleph0 ≤ α) (hreg : IsCardinalRegular T α) :
    #T.edgeSet = α := by
  obtain ⟨r⟩ := hT.connected.nonempty
  refine le_antisymm ?_ ?_
  · have hsurj : Function.Surjective
        (fun p : Σ u : V, T.neighborSet u ↦ (⟨s(p.1, p.2.1), p.2.2⟩ : T.edgeSet)) := by
      rintro ⟨e, he⟩
      induction e using Sym2.inductionOn with
      | _ u v => exact ⟨⟨u, ⟨v, he⟩⟩, rfl⟩
    have heq_out : ∀ u : V, Nonempty (T.neighborSet u ≃ α.out) := fun u ↦
      Cardinal.eq.mp ((hreg u).trans (Cardinal.mk_out α).symm)
    let e : (Σ u : V, T.neighborSet u) ≃ V × α.out :=
      (Equiv.sigmaCongrRight fun u ↦ Classical.choice (heq_out u)).trans
        (Equiv.sigmaEquivProd V α.out)
    have hV : #V = α := IsTree.mk_eq_of_isCardinalRegular hT hα hreg
    calc
      #T.edgeSet ≤ #(Σ u : V, T.neighborSet u) := Cardinal.mk_le_of_surjective hsurj
      _ = #(V × α.out) := Cardinal.mk_congr e
      _ = α * α := by simp [Cardinal.mk_prod, Cardinal.mk_out, hV]
      _ = α := Cardinal.mul_eq_self hα
  · let emb : T.neighborSet r → T.edgeSet := fun w ↦ ⟨s(r, w.1), w.2⟩
    have hemb : Function.Injective emb := by
      rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ h
      have hsym : s(r, w₁) = s(r, w₂) := congrArg Subtype.val h
      rcases Sym2.eq_iff.mp hsym with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · rfl
      · exact (hw₁.ne rfl).elim
    rw [← hreg r, cardinalDegree_def]
    exact Cardinal.mk_le_of_injective hemb

private lemma IsTree.mk_children_eq_of_isCardinalRegular {V : Type u} {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) {α : Cardinal.{u}} (hα : Cardinal.aleph0 ≤ α)
    (hreg : IsCardinalRegular T α) (u : V) :
    #(hT.children r u) = α := by
  rcases eq_or_ne r u with rfl | hu
  · have hset : hT.children r r = T.neighborSet r := by
      ext v
      simp [_root_.SimpleGraph.IsTree.isChild_def]
    rw [hset, ← cardinalDegree_def]
    exact hreg r
  · let g : PUnit.{u + 1} ⊕ hT.children r u → T.neighborSet u :=
      Sum.elim (fun _ ↦ ⟨hT.treeParent r u, (hT.adj_treeParent hu.symm).symm⟩)
        (fun c ↦ ⟨c.1, c.2.adj⟩)
    have hg : Function.Bijective g := by
      refine ⟨?_, ?_⟩
      · rintro (⟨⟩ | ⟨c₁, hc₁⟩) (⟨⟩ | ⟨c₂, hc₂⟩) h
        · rfl
        · have heq : hT.treeParent r u = c₂ := congrArg Subtype.val h
          have hlen1 := hT.vertexLength_treeParent_add_one hu.symm
          have hlen2 := hc₂.vertexLength_eq
          rw [heq] at hlen1
          omega
        · have heq : c₁ = hT.treeParent r u := congrArg Subtype.val h
          have hlen1 := hT.vertexLength_treeParent_add_one hu.symm
          have hlen2 := hc₁.vertexLength_eq
          rw [← heq] at hlen1
          omega
        · exact congrArg Sum.inr (Subtype.ext (congrArg (fun z : T.neighborSet u ↦ z.1) h))
      · rintro ⟨v, hadj⟩
        rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hadj with hc | hp
        · exact ⟨Sum.inr ⟨v, hc⟩, rfl⟩
        · exact ⟨Sum.inl PUnit.unit, Subtype.ext (hT.isAncestor_treeParent_of_isChild hp)⟩
    have hsum : 1 + #(hT.children r u) = α := by
      calc
        1 + #(hT.children r u)
          = #(PUnit.{u + 1} ⊕ hT.children r u) := by simp [Cardinal.mk_sum]
        _ = #(T.neighborSet u) := Cardinal.mk_congr (Equiv.ofBijective g hg)
        _ = α := hreg u
    exact one_add_eq_of_aleph0_le hα hsum

private abbrev TreeLevel {V : Type u} (T : SimpleGraph V) (r : V) (n : ℕ) : Type u :=
  {v : V // T.vertexLength r v = n}

private noncomputable def treeLevelZeroEquiv {V₁ V₂ : Type u} {T₁ : SimpleGraph V₁}
    {T₂ : SimpleGraph V₂} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (r₁ : V₁) (r₂ : V₂) :
    TreeLevel T₁ r₁ 0 ≃ TreeLevel T₂ r₂ 0 where
  toFun _ := ⟨r₂, T₂.vertexLength_self r₂⟩
  invFun _ := ⟨r₁, T₁.vertexLength_self r₁⟩
  left_inv v := Subtype.ext (hT₁.vertexLength_eq_zero_iff.mp v.2).symm
  right_inv w := Subtype.ext (hT₂.vertexLength_eq_zero_iff.mp w.2).symm

private noncomputable def treeLevelSuccEquiv {V : Type u} {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) (n : ℕ) :
    TreeLevel T r (n + 1) ≃ Σ u : TreeLevel T r n, hT.children r u.1 where
  toFun v :=
    have hv : v.1 ≠ r := by
      intro hvr
      have h0 := v.2
      rw [hvr, T.vertexLength_self r] at h0
      omega
    ⟨⟨hT.treeParent r v.1, by
        have hlen := hT.vertexLength_treeParent_add_one hv
        omega⟩,
      ⟨v.1, hT.isChild_treeParent hv⟩⟩
  invFun p := ⟨p.2.1, p.2.2.vertexLength_eq.trans (by rw [p.1.2])⟩
  left_inv _ := Subtype.ext rfl
  right_inv p := by
    rcases p with ⟨⟨u, hu⟩, ⟨c, hc⟩⟩
    have hpar : hT.treeParent r c = u := hT.isAncestor_treeParent_of_isChild hc
    refine Sigma.ext (Subtype.ext hpar) ?_
    exact (Subtype.heq_iff_coe_eq fun z ↦ by dsimp only; rw [hpar]).mpr rfl

private noncomputable def totalTreeLevelEquiv {V : Type u} (T : SimpleGraph V) (r : V) :
    V ≃ Σ n : ℕ, TreeLevel T r n where
  toFun x := ⟨T.vertexLength r x, ⟨x, rfl⟩⟩
  invFun p := p.2.1
  left_inv _ := rfl
  right_inv := fun ⟨_, _, rfl⟩ ↦ rfl

private lemma IsTree.isChild_iff_ne_and_treeParent_eq {V : Type u} {T : SimpleGraph V}
    (hT : T.IsTree) {o u v : V} :
    hT.IsChild o u v ↔ v ≠ o ∧ hT.treeParent o v = u :=
  ⟨fun h ↦ ⟨h.ne_root, hT.isAncestor_treeParent_of_isChild h⟩,
    fun ⟨hv, hp⟩ ↦ hp ▸ hT.isChild_treeParent hv⟩

/-- Given any two `α`-cardinal-regular trees `T₁` and `T₂` of infinite degree (`ℵ₀ ≤ α`) and any
chosen roots `r₁ : V₁` and `r₂ : V₂`, there exists a graph isomorphism `Φ : T₁ ≃g T₂` sending `r₁`
to `r₂`. -/
theorem IsTree.exists_iso_apply_eq_of_isCardinalRegular {V₁ V₂ : Type u} {T₁ : SimpleGraph V₁}
    {T₂ : SimpleGraph V₂} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) {α : Cardinal.{u}}
    (hα : Cardinal.aleph0 ≤ α) (hreg₁ : IsCardinalRegular T₁ α) (hreg₂ : IsCardinalRegular T₂ α)
    (r₁ : V₁) (r₂ : V₂) :
    ∃ Φ : T₁ ≃g T₂, Φ r₁ = r₂ := by
  have hch : ∀ (u : V₁) (w : V₂), Nonempty (hT₁.children r₁ u ≃ hT₂.children r₂ w) := fun u w ↦
    Cardinal.eq.mp <|
      (IsTree.mk_children_eq_of_isCardinalRegular hT₁ r₁ hα hreg₁ u).trans
        (IsTree.mk_children_eq_of_isCardinalRegular hT₂ r₂ hα hreg₂ w).symm
  let step : ∀ {n : ℕ} (fn : TreeLevel T₁ r₁ n ≃ TreeLevel T₂ r₂ n),
      TreeLevel T₁ r₁ (n + 1) ≃ TreeLevel T₂ r₂ (n + 1) :=
    fun {n} fn ↦
      (treeLevelSuccEquiv hT₁ r₁ n).trans <|
        (Equiv.sigmaCongr fn fun u ↦ Classical.choice (hch u.1 (fn u).1)).trans
          (treeLevelSuccEquiv hT₂ r₂ n).symm
  let f : ∀ n : ℕ, TreeLevel T₁ r₁ n ≃ TreeLevel T₂ r₂ n :=
    Nat.rec (treeLevelZeroEquiv hT₁ hT₂ r₁ r₂) fun _ fn ↦ step fn
  let e : V₁ ≃ V₂ :=
    (totalTreeLevelEquiv T₁ r₁).trans
      ((Equiv.sigmaCongrRight f).trans (totalTreeLevelEquiv T₂ r₂).symm)
  have he_level : ∀ {n : ℕ} (v : TreeLevel T₁ r₁ n), e v.1 = (f n v).1 := by
    rintro _ ⟨x, rfl⟩
    rfl
  have he_root : e r₁ = r₂ := he_level ⟨r₁, T₁.vertexLength_self r₁⟩
  have he_parent : ∀ {y : V₁} (hy : y ≠ r₁),
      hT₂.treeParent r₂ (e y) = e (hT₁.treeParent r₁ y) := by
    intro y hy
    have hpos : 0 < T₁.vertexLength r₁ y := hT₁.vertexLength_pos_of_ne hy
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    let v : TreeLevel T₁ r₁ (n + 1) := ⟨y, hn⟩
    let u : TreeLevel T₁ r₁ n := (treeLevelSuccEquiv hT₁ r₁ n v).1
    have hu_val : u.1 = hT₁.treeParent r₁ y := rfl
    have hchild₂ : hT₂.IsChild r₂ (f n u).1 (f (n + 1) v).1 :=
      (Classical.choice (hch u.1 (f n u).1) (treeLevelSuccEquiv hT₁ r₁ n v).2).2
    have hpar₂ : hT₂.treeParent r₂ (f (n + 1) v).1 = (f n u).1 :=
      hT₂.isAncestor_treeParent_of_isChild hchild₂
    calc
      hT₂.treeParent r₂ (e y) = hT₂.treeParent r₂ (f (n + 1) v).1 := by
        rw [← he_level v]
      _ = (f n u).1 := hpar₂
      _ = e (hT₁.treeParent r₁ y) := by
        rw [← he_level u, hu_val]
  have he_child : ∀ x y : V₁, hT₂.IsChild r₂ (e x) (e y) ↔ hT₁.IsChild r₁ x y := by
    intro x y
    have hne_iff : e y ≠ r₂ ↔ y ≠ r₁ := by rw [← he_root, e.injective.ne_iff]
    rw [IsTree.isChild_iff_ne_and_treeParent_eq hT₂,
      IsTree.isChild_iff_ne_and_treeParent_eq hT₁, hne_iff]
    refine and_congr_right fun hy ↦ ?_
    rw [he_parent hy, e.injective.eq_iff]
  refine ⟨{ toEquiv := e, map_rel_iff' := fun {x y} ↦ ?_ }, he_root⟩
  rw [hT₂.adj_iff_isChild_or_isChild (o := r₂), hT₁.adj_iff_isChild_or_isChild (o := r₁),
    he_child x y, he_child y x]

/-- Any two `α`-cardinal-regular trees of infinite degree (`ℵ₀ ≤ α`) are isomorphic. -/
theorem IsTree.nonempty_iso_of_isCardinalRegular {V₁ V₂ : Type u} {T₁ : SimpleGraph V₁}
    {T₂ : SimpleGraph V₂} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) {α : Cardinal.{u}}
    (hα : Cardinal.aleph0 ≤ α) (hreg₁ : IsCardinalRegular T₁ α) (hreg₂ : IsCardinalRegular T₂ α) :
    Nonempty (T₁ ≃g T₂) := by
  obtain ⟨r₁⟩ := hT₁.connected.nonempty
  obtain ⟨r₂⟩ := hT₂.connected.nonempty
  obtain ⟨Φ, -⟩ := IsTree.exists_iso_apply_eq_of_isCardinalRegular hT₁ hT₂ hα hreg₁ hreg₂ r₁ r₂
  exact ⟨Φ⟩

end CardinalRegularTree

/-! ### 2. Babai's Ordinal Chain Trees and $2^\alpha$ Asymmetric Trees -/

section BabaiOrdinalTree

/-- Vertex carrier of Babai's ordinal chain tree $T_S$: finite strictly increasing chains in the
initial ordinal type `α.ord.ToType` whose last (largest) element, whenever the chain is nonempty,
belongs to `S`. -/
@[expose] def BabaiChain (α : Cardinal.{u}) (S : Set α.ord.ToType) : Type u :=
  { l : List α.ord.ToType // l.IsChain (· < ·) ∧ ∀ h : l ≠ [], l.getLast h ∈ S }

namespace BabaiChain

@[ext]
theorem ext {α : Cardinal.{u}} {S : Set α.ord.ToType} {u v : BabaiChain α S} (h : u.1 = v.1) :
    u = v :=
  Subtype.ext h

/-- Construct a singleton chain `[x]` in `BabaiChain α S` from `hx : x ∈ S`. -/
@[expose] def singleton {α : Cardinal.{u}} {S : Set α.ord.ToType} (x : α.ord.ToType) (hx : x ∈ S) :
    BabaiChain α S :=
  ⟨[x], .singleton x, fun _ ↦ hx⟩

@[simp]
theorem val_singleton {α : Cardinal.{u}} {S : Set α.ord.ToType} (x : α.ord.ToType) (hx : x ∈ S) :
    (singleton x hx).1 = [x] := rfl

private lemma valid_tail {α : Cardinal.{u}} {S : Set α.ord.ToType} {x : α.ord.ToType}
    {rest : List α.ord.ToType}
    (h : (x :: rest).IsChain (· < ·) ∧ ∀ hne : x :: rest ≠ [], (x :: rest).getLast hne ∈ S) :
    rest.IsChain (· < ·) ∧ ∀ hr : rest ≠ [], rest.getLast hr ∈ S :=
  ⟨h.1.tail, fun hr ↦ by
    have hlast := h.2 (List.cons_ne_nil x rest)
    rwa [List.getLast_cons hr] at hlast⟩

private lemma valid_cons {α : Cardinal.{u}} {S : Set α.ord.ToType} {y x : α.ord.ToType}
    {rest : List α.ord.ToType} (hyx : y < x)
    (h : (x :: rest).IsChain (· < ·) ∧ ∀ hne : x :: rest ≠ [], (x :: rest).getLast hne ∈ S) :
    (y :: x :: rest).IsChain (· < ·) ∧
      ∀ hne : y :: x :: rest ≠ [], (y :: x :: rest).getLast hne ∈ S :=
  ⟨.cons_cons hyx h.1, fun _ ↦ by
    rw [List.getLast_cons (List.cons_ne_nil x rest)]
    exact h.2 (List.cons_ne_nil x rest)⟩

end BabaiChain

/-- The empty chain root vertex `⟨[], ...⟩` of `babaiOrdinalTree α S`. -/
@[expose] def babaiOrdinalRoot (α : Cardinal.{u}) (S : Set α.ord.ToType) : BabaiChain α S :=
  ⟨[], .nil, fun h ↦ (h rfl).elim⟩

/-- Definitional unfolding of `PaperLib.SimpleGraph.babaiOrdinalRoot`. -/
lemma babaiOrdinalRoot_def (α : Cardinal.{u}) (S : Set α.ord.ToType) :
    babaiOrdinalRoot α S = ⟨[], .nil, fun h ↦ (h rfl).elim⟩ := rfl

@[simp, grind =]
theorem val_babaiOrdinalRoot (α : Cardinal.{u}) (S : Set α.ord.ToType) :
    (babaiOrdinalRoot α S).1 = [] := rfl

/-- Babai's ordinal chain tree $T_S$ on `BabaiChain α S`, in which two chains are adjacent iff one
is obtained from the other by prepending a single element at the front. -/
@[expose] def babaiOrdinalTree (α : Cardinal.{u}) (S : Set α.ord.ToType) :
    SimpleGraph (BabaiChain α S) where
  Adj u v := (∃ y, u.1 = y :: v.1) ∨ (∃ y, v.1 = y :: u.1)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨y, hy⟩ | ⟨y, hy⟩ <;>
      exact absurd (congrArg List.length hy) (by simp)⟩

/-- Definitional unfolding of adjacency in `PaperLib.SimpleGraph.babaiOrdinalTree`. -/
lemma babaiOrdinalTree_adj_def (α : Cardinal.{u}) (S : Set α.ord.ToType)
    (u v : BabaiChain α S) :
    (babaiOrdinalTree α S).Adj u v = ((∃ y, u.1 = y :: v.1) ∨ (∃ y, v.1 = y :: u.1)) := rfl

/-- Characterization of adjacency in `PaperLib.SimpleGraph.babaiOrdinalTree`. -/
@[grind =]
theorem babaiOrdinalTree_adj {α : Cardinal.{u}} {S : Set α.ord.ToType}
    {u v : BabaiChain α S} :
    (babaiOrdinalTree α S).Adj u v ↔ (∃ y, u.1 = y :: v.1) ∨ (∃ y, v.1 = y :: u.1) := Iff.rfl

/-- `babaiOrdinalTree α S` is connected for every cardinal `α` and subset `S`. -/
theorem connected_babaiOrdinalTree (α : Cardinal.{u}) (S : Set α.ord.ToType) :
    (babaiOrdinalTree α S).Connected := by
  have hreach : ∀ u : BabaiChain α S,
      (babaiOrdinalTree α S).Reachable (babaiOrdinalRoot α S) u := by
    rintro ⟨l, hl⟩
    induction l with
    | nil => exact Reachable.refl _
    | cons x rest ih =>
      let u' : BabaiChain α S := ⟨rest, BabaiChain.valid_tail hl⟩
      have hadj : (babaiOrdinalTree α S).Adj u' ⟨x :: rest, hl⟩ := Or.inr ⟨x, rfl⟩
      exact (ih (BabaiChain.valid_tail hl)).trans hadj.reachable
  have : Nonempty (BabaiChain α S) := ⟨babaiOrdinalRoot α S⟩
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

/-- `babaiOrdinalTree α S` is acyclic for every cardinal `α` and subset `S`. -/
theorem isAcyclic_babaiOrdinalTree (α : Cardinal.{u}) (S : Set α.ord.ToType) :
    (babaiOrdinalTree α S).IsAcyclic := by
  refine isAcyclic_of_forall_adj_le_eq (fun u : BabaiChain α S ↦ u.1.length)
    fun v u w hvu hvw hu hw ↦ ?_
  have hvu' : ∃ x, v.1 = x :: u.1 := by
    rcases hvu with h | ⟨x, hx⟩
    · exact h
    · rw [hx] at hu
      simp at hu
  have hvw' : ∃ y, v.1 = y :: w.1 := by
    rcases hvw with h | ⟨y, hy⟩
    · exact h
    · rw [hy] at hw
      simp at hw
  obtain ⟨x, hx⟩ := hvu'
  obtain ⟨y, hy⟩ := hvw'
  exact BabaiChain.ext (List.cons.inj (hx.symm.trans hy)).2

/-- `babaiOrdinalTree α S` is a tree for every cardinal `α` and subset `S`. -/
theorem isTree_babaiOrdinalTree (α : Cardinal.{u}) (S : Set α.ord.ToType) :
    (babaiOrdinalTree α S).IsTree :=
  ⟨connected_babaiOrdinalTree α S, isAcyclic_babaiOrdinalTree α S⟩

/-- In `babaiOrdinalTree α S`, the graph distance from `babaiOrdinalRoot α S` to `u` equals the
chain length `u.1.length`. -/
theorem dist_babaiOrdinalRoot {α : Cardinal.{u}} {S : Set α.ord.ToType} (u : BabaiChain α S) :
    (babaiOrdinalTree α S).dist (babaiOrdinalRoot α S) u = u.1.length := by
  have hwalk_le : ∀ {a b : BabaiChain α S} (p : (babaiOrdinalTree α S).Walk a b),
      b.1.length ≤ a.1.length + p.length := by
    intro a b p
    induction p with
    | nil => simp
    | @cons x y z hxy q ih =>
      have hstep : y.1.length ≤ x.1.length + 1 := by
        rcases hxy with ⟨w, hw⟩ | ⟨w, hw⟩
        · simp [hw]; omega
        · simp [hw]
      rw [Walk.length_cons]
      omega
  have hlower : u.1.length ≤ (babaiOrdinalTree α S).dist (babaiOrdinalRoot α S) u := by
    obtain ⟨p, hp⟩ :=
      (isTree_babaiOrdinalTree α S).connected.exists_walk_length_eq_dist (babaiOrdinalRoot α S) u
    have hle := hwalk_le p
    simpa [hp] using hle
  have hwalk_build : ∀ (l : List α.ord.ToType)
      (hl : l.IsChain (· < ·) ∧ ∀ h : l ≠ [], l.getLast h ∈ S),
      ∃ p : (babaiOrdinalTree α S).Walk (babaiOrdinalRoot α S) (⟨l, hl⟩ : BabaiChain α S),
        p.length = l.length := by
    intro l
    induction l with
    | nil =>
      intro hl
      exact ⟨.nil, rfl⟩
    | cons x rest ih =>
      intro hl
      obtain ⟨p, hp⟩ := ih (BabaiChain.valid_tail hl)
      let u_prev : BabaiChain α S := ⟨rest, BabaiChain.valid_tail hl⟩
      let u_curr : BabaiChain α S := ⟨x :: rest, hl⟩
      have hadj : (babaiOrdinalTree α S).Adj u_prev u_curr := Or.inr ⟨x, rfl⟩
      exact ⟨p.concat hadj, (Walk.length_concat p hadj).trans (by rw [hp]; rfl)⟩
  obtain ⟨p, hp⟩ := hwalk_build u.1 u.2
  have hupper : (babaiOrdinalTree α S).dist (babaiOrdinalRoot α S) u ≤ u.1.length :=
    (dist_le p).trans_eq hp
  exact le_antisymm hupper hlower

/-- When `ℵ₀ ≤ α` and `#S = α`, the vertex type `BabaiChain α S` has cardinality `α`. -/
theorem mk_babaiChain_eq {α : Cardinal.{u}} {S : Set α.ord.ToType}
    (hα : Cardinal.aleph0 ≤ α) (hS : #S = α) :
    #(BabaiChain α S) = α := by
  refine le_antisymm ?_ ?_
  · have hinf : Infinite α.ord.ToType := by
      rw [Cardinal.infinite_iff, Cardinal.mk_ord_toType]
      exact hα
    calc
      #(BabaiChain α S) ≤ #(List α.ord.ToType) :=
        Cardinal.mk_le_of_injective Subtype.val_injective
      _ = #α.ord.ToType := Cardinal.mk_list_eq_mk α.ord.ToType
      _ = α := Cardinal.mk_ord_toType α
  · let f : S → BabaiChain α S := fun y ↦ BabaiChain.singleton y.1 y.2
    have hf : Function.Injective f := fun y₁ y₂ h ↦
      Subtype.ext (List.cons.inj (congrArg Subtype.val h)).1
    exact hS.symm.trans_le (Cardinal.mk_le_of_injective hf)

/-- When `ℵ₀ ≤ α` and `#S = α`, `babaiOrdinalTree α S` has no isolated vertices. -/
theorem hasNoIsolatedVertices_babaiOrdinalTree {α : Cardinal.{u}} {S : Set α.ord.ToType}
    (hα : Cardinal.aleph0 ≤ α) (hS : #S = α) :
    (babaiOrdinalTree α S).HasNoIsolatedVertices := by
  have hnt : Nontrivial (BabaiChain α S) := by
    rw [← Cardinal.one_lt_iff_nontrivial, mk_babaiChain_eq hα hS]
    exact Cardinal.one_lt_aleph0.trans_le hα
  exact hasNoIsolatedVertices_of_connected_nontrivial (connected_babaiOrdinalTree α S)

/-- The cardinal degree of `babaiOrdinalRoot α S` in `babaiOrdinalTree α S` equals `#S`. -/
theorem cardinalDegree_babaiOrdinalRoot (α : Cardinal.{u}) (S : Set α.ord.ToType) :
    cardinalDegree (babaiOrdinalTree α S) (babaiOrdinalRoot α S) = #S := by
  let f : S → (babaiOrdinalTree α S).neighborSet (babaiOrdinalRoot α S) :=
    fun y ↦ ⟨BabaiChain.singleton y.1 y.2, Or.inr ⟨y.1, rfl⟩⟩
  have hf : Function.Bijective f := by
    refine ⟨fun y₁ y₂ h ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
    · exact Subtype.ext (List.cons.inj (congrArg (fun z ↦ z.1.1) h)).1
    · rcases hv with ⟨z, hz⟩ | ⟨z, hz⟩
      · simp at hz
      · simp only [val_babaiOrdinalRoot] at hz
        have hne : v.1 ≠ [] := by simp [hz]
        have hz_mem : z ∈ S := by
          have hlast := v.2.2 hne
          simpa [hz] using hlast
        exact ⟨⟨z, hz_mem⟩, Subtype.ext (BabaiChain.ext hz.symm)⟩
  rw [cardinalDegree_def]
  exact (Cardinal.mk_congr (Equiv.ofBijective f hf)).symm

/-- Every nonempty chain `⟨x :: rest, hu⟩` in `babaiOrdinalTree α S` has cardinal degree
`1 + #(Set.Iio x)` (`1` parent plus `#(Set.Iio x)` downward extensions). -/
theorem cardinalDegree_babaiOrdinalTree_cons {α : Cardinal.{u}} {S : Set α.ord.ToType}
    (x : α.ord.ToType) (rest : List α.ord.ToType)
    (hu : (x :: rest).IsChain (· < ·) ∧ ∀ h : x :: rest ≠ [], (x :: rest).getLast h ∈ S) :
    cardinalDegree (babaiOrdinalTree α S) ⟨x :: rest, hu⟩ = 1 + #(Set.Iio x) := by
  let u : BabaiChain α S := ⟨x :: rest, hu⟩
  change cardinalDegree (babaiOrdinalTree α S) u = 1 + #(Set.Iio x)
  let u_tail : BabaiChain α S := ⟨rest, BabaiChain.valid_tail hu⟩
  let g : PUnit.{u + 1} ⊕ Set.Iio x → (babaiOrdinalTree α S).neighborSet u :=
    Sum.elim (fun _ ↦ ⟨u_tail, Or.inl ⟨x, rfl⟩⟩)
      (fun y ↦ ⟨⟨y.1 :: x :: rest, BabaiChain.valid_cons y.2 hu⟩, Or.inr ⟨y.1, rfl⟩⟩)
  have hg : Function.Bijective g := by
    refine ⟨?_, ?_⟩
    · rintro (⟨⟩ | y₁) (⟨⟩ | y₂) h
      · rfl
      · have hlen := congrArg (fun z : (babaiOrdinalTree α S).neighborSet u ↦ z.1.1.length) h
        simp [g, u_tail] at hlen; omega
      · have hlen := congrArg (fun z : (babaiOrdinalTree α S).neighborSet u ↦ z.1.1.length) h
        simp [g, u_tail] at hlen; omega
      · exact congrArg Sum.inr (Subtype.ext (List.cons.inj (congrArg (fun z ↦ z.1.1) h)).1)
    · rintro ⟨v, ⟨z, hz⟩ | ⟨y, hy⟩⟩
      · have hv : v = u_tail := BabaiChain.ext (List.cons.inj hz).2.symm
        exact ⟨Sum.inl PUnit.unit, Subtype.ext hv.symm⟩
      · have hchain : (y :: x :: rest).IsChain (· < ·) := hy ▸ v.2.1
        have hyx : y < x := (List.isChain_cons_cons.mp hchain).1
        exact ⟨Sum.inr ⟨y, hyx⟩, Subtype.ext (BabaiChain.ext hy.symm)⟩
  rw [cardinalDegree_def, ← Cardinal.mk_congr (Equiv.ofBijective g hg)]
  simp only [Cardinal.mk_sum, Cardinal.mk_punit, Cardinal.lift_id]

/-- For `ℵ₀ ≤ α`, every non-root vertex of `babaiOrdinalTree α S` has cardinal degree strictly
less than `α`. -/
theorem cardinalDegree_babaiOrdinalTree_lt_of_ne_root {α : Cardinal.{u}} {S : Set α.ord.ToType}
    (hα : Cardinal.aleph0 ≤ α) {u : BabaiChain α S} (hu : u ≠ babaiOrdinalRoot α S) :
    cardinalDegree (babaiOrdinalTree α S) u < α := by
  rcases u with ⟨l, hl⟩
  cases l with
  | nil => exact absurd (BabaiChain.ext rfl) hu
  | cons x rest =>
    rw [cardinalDegree_babaiOrdinalTree_cons x rest hl]
    have h1 : (1 : Cardinal.{u}) < α := Cardinal.one_lt_aleph0.trans_le hα
    have hIio : #(Set.Iio x) < α := by
      simpa [Cardinal.mk_ord_toType] using
        Cardinal.mk_Iio_lt x (by simp [Ordinal.type_toType])
    exact Cardinal.add_lt_of_lt hα h1 hIio

/-- When `ℵ₀ ≤ α` and `#S = α`, `babaiOrdinalRoot α S` is the unique vertex of
`babaiOrdinalTree α S` having cardinal degree `α`. -/
theorem cardinalDegree_babaiOrdinalTree_eq_iff {α : Cardinal.{u}} {S : Set α.ord.ToType}
    (hα : Cardinal.aleph0 ≤ α) (hS : #S = α) {u : BabaiChain α S} :
    cardinalDegree (babaiOrdinalTree α S) u = α ↔ u = babaiOrdinalRoot α S := by
  refine ⟨fun hdeg ↦ by_contra fun hne ↦ ?_, fun h ↦ ?_⟩
  · exact (cardinalDegree_babaiOrdinalTree_lt_of_ne_root hα hne).ne hdeg
  · rw [h, cardinalDegree_babaiOrdinalRoot, hS]

/-- The downward child relation on `BabaiChain α S`: `BabaiChildRel w v` holds iff `w` extends `v`
by prepending one element at the front. -/
@[expose] def BabaiChildRel {α : Cardinal.{u}} {S : Set α.ord.ToType} (w v : BabaiChain α S) :
    Prop :=
  ∃ y, w.1 = y :: v.1

/-- Definitional unfolding of `PaperLib.SimpleGraph.BabaiChildRel`. -/
lemma babaiChildRel_def {α : Cardinal.{u}} {S : Set α.ord.ToType} (w v : BabaiChain α S) :
    BabaiChildRel w v = (∃ y, w.1 = y :: v.1) := rfl

/-- Logical characterization of `PaperLib.SimpleGraph.BabaiChildRel`. -/
@[grind =]
theorem babaiChildRel_iff {α : Cardinal.{u}} {S : Set α.ord.ToType} {w v : BabaiChain α S} :
    BabaiChildRel w v ↔ ∃ y, w.1 = y :: v.1 := Iff.rfl

private lemma babaiChildRel_iff_adj_and_length {α : Cardinal.{u}} {S : Set α.ord.ToType}
    {w v : BabaiChain α S} :
    BabaiChildRel w v ↔ (babaiOrdinalTree α S).Adj v w ∧ w.1.length = v.1.length + 1 := by
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨Or.inr ⟨y, hy⟩, by simp [hy]⟩, fun ⟨hadj, hlen⟩ ↦ ?_⟩
  rcases hadj with ⟨y, hy⟩ | h
  · rw [hy] at hlen
    simp at hlen
    omega
  · exact h

private lemma acc_babaiChildRel_cons {α : Cardinal.{u}} {S : Set α.ord.ToType} :
    ∀ (x : α.ord.ToType) (rest : List α.ord.ToType)
      (hu : (x :: rest).IsChain (· < ·) ∧ ∀ h : x :: rest ≠ [], (x :: rest).getLast h ∈ S),
      Acc (@BabaiChildRel α S) ⟨x :: rest, hu⟩ := by
  intro x
  refine WellFounded.induction (inferInstance : WellFounded (α := α.ord.ToType) (· < ·)) x
    (C := fun z ↦ ∀ (rest : List α.ord.ToType)
      (hu : (z :: rest).IsChain (· < ·) ∧ ∀ h : z :: rest ≠ [], (z :: rest).getLast h ∈ S),
      Acc (@BabaiChildRel α S) ⟨z :: rest, hu⟩)
    fun x ih rest hu ↦ ?_
  refine Acc.intro (⟨x :: rest, hu⟩ : BabaiChain α S) fun w hw ↦ ?_
  obtain ⟨y, hy⟩ := hw
  have hw_eq : w = (⟨y :: x :: rest, hy ▸ w.2⟩ : BabaiChain α S) := BabaiChain.ext hy
  have hyx : y < x := (List.isChain_cons_cons.mp (hy ▸ w.2.1)).1
  exact hw_eq ▸ ih y hyx (x :: rest) (hy ▸ w.2)

/-- The child relation `BabaiChildRel` on `BabaiChain α S` is well-founded because prepending
strictly decreases the bottom ordinal entry in the well-ordered type `α.ord.ToType`. -/
@[expose] instance instWellFoundedBabaiChildRel (α : Cardinal.{u}) (S : Set α.ord.ToType) :
    WellFounded (@BabaiChildRel α S) :=
  WellFounded.intro fun v ↦ Acc.intro v fun w hw ↦ by
    obtain ⟨y, hy⟩ := hw
    have hw_eq : w = (⟨y :: v.1, hy ▸ w.2⟩ : BabaiChain α S) := BabaiChain.ext hy
    exact hw_eq ▸ acc_babaiChildRel_cons y v.1 (hy ▸ w.2)

private lemma iSup_ordinal_equiv {ι₁ ι₂ : Type u} (e : ι₁ ≃ ι₂) {f : ι₁ → Ordinal.{u}}
    {g : ι₂ → Ordinal.{u}} (hfg : ∀ i, f i = g (e i)) :
    (⨆ i, f i) = ⨆ j, g j :=
  le_antisymm
    (Ordinal.iSup_le fun i ↦ (hfg i).trans_le (Ordinal.le_iSup g (e i)))
    (Ordinal.iSup_le fun j ↦
      (congrArg g (e.apply_symm_apply j)).symm.trans_le
        ((hfg (e.symm j)).symm.trans_le (Ordinal.le_iSup f (e.symm j))))

/-- For every non-root chain `⟨x :: rest, hu⟩` in `BabaiChain α S`, its `WellFounded.rank` under
`BabaiChildRel` equals `Ordinal.typein (· < ·) x`, recovering the bottom ordinal entry `x`
purely from the rooted child relation. -/
theorem rank_babaiChildRel_cons {α : Cardinal.{u}} {S : Set α.ord.ToType} (x : α.ord.ToType) :
    ∀ (rest : List α.ord.ToType)
      (hu : (x :: rest).IsChain (· < ·) ∧ ∀ h : x :: rest ≠ [], (x :: rest).getLast h ∈ S),
      WellFounded.rank (@BabaiChildRel α S) ⟨x :: rest, hu⟩ =
        Ordinal.typein (α := α.ord.ToType) (· < ·) x := by
  refine WellFounded.induction (inferInstance : WellFounded (α := α.ord.ToType) (· < ·)) x
    (C := fun z ↦ ∀ (rest : List α.ord.ToType)
      (hu : (z :: rest).IsChain (· < ·) ∧ ∀ h : z :: rest ≠ [], (z :: rest).getLast h ∈ S),
      WellFounded.rank (@BabaiChildRel α S) ⟨z :: rest, hu⟩ =
        Ordinal.typein (α := α.ord.ToType) (· < ·) z)
    fun x ih rest hu ↦ ?_
  let u : BabaiChain α S := ⟨x :: rest, hu⟩
  let toChild : { y : α.ord.ToType // y < x } → { w : BabaiChain α S // BabaiChildRel w u } :=
    fun y ↦ ⟨⟨y.1 :: x :: rest, BabaiChain.valid_cons y.2 hu⟩, ⟨y.1, rfl⟩⟩
  have hbij : Function.Bijective toChild := by
    refine ⟨fun y₁ y₂ h ↦ ?_, fun ⟨w, ⟨y, hw⟩⟩ ↦ ?_⟩
    · exact Subtype.ext (List.cons.inj (congrArg (fun z ↦ z.1.1) h)).1
    · have hyx : y < x := (List.isChain_cons_cons.mp (hw ▸ w.2.1)).1
      exact ⟨⟨y, hyx⟩, Subtype.ext (BabaiChain.ext hw.symm)⟩
  let e := Equiv.ofBijective toChild hbij
  have htypein : Ordinal.typein (α := α.ord.ToType) (· < ·) x =
      ⨆ y : { y : α.ord.ToType // y < x },
        Order.succ (Ordinal.typein (α := α.ord.ToType) (· < ·) y.1) := by
    have hrk := WellFounded.rank_eq (α := α.ord.ToType) (· < ·) x
    simpa only [WellFounded.rank_eq_typein] using hrk
  rw [WellFounded.rank_eq (@BabaiChildRel α S) u, htypein]
  refine (iSup_ordinal_equiv e fun y ↦ ?_).symm
  exact congrArg Order.succ (ih y.1 y.2 (x :: rest) (BabaiChain.valid_cons y.2 hu)).symm

private lemma iso_babaiOrdinalRoot_eq {α : Cardinal.{u}} {S S' : Set α.ord.ToType}
    (hα : Cardinal.aleph0 ≤ α) (hS : #S = α) (hS' : #S' = α)
    (φ : babaiOrdinalTree α S ≃g babaiOrdinalTree α S') :
    φ (babaiOrdinalRoot α S) = babaiOrdinalRoot α S' := by
  refine (cardinalDegree_babaiOrdinalTree_eq_iff hα hS').mp ?_
  rw [← Iso.cardinalDegree_eq φ, cardinalDegree_babaiOrdinalRoot, hS]

private lemma iso_length_eq {α : Cardinal.{u}} {S S' : Set α.ord.ToType}
    (hα : Cardinal.aleph0 ≤ α) (hS : #S = α) (hS' : #S' = α)
    (φ : babaiOrdinalTree α S ≃g babaiOrdinalTree α S') (u : BabaiChain α S) :
    (φ u).1.length = u.1.length := by
  rw [← dist_babaiOrdinalRoot (φ u), ← iso_babaiOrdinalRoot_eq hα hS hS' φ, φ.dist_eq,
    dist_babaiOrdinalRoot]

private lemma iso_babaiChildRel_iff {α : Cardinal.{u}} {S S' : Set α.ord.ToType}
    (hα : Cardinal.aleph0 ≤ α) (hS : #S = α) (hS' : #S' = α)
    (φ : babaiOrdinalTree α S ≃g babaiOrdinalTree α S') (w v : BabaiChain α S) :
    BabaiChildRel (φ w) (φ v) ↔ BabaiChildRel w v := by
  rw [babaiChildRel_iff_adj_and_length, babaiChildRel_iff_adj_and_length, φ.map_adj_iff,
    iso_length_eq hα hS hS' φ w, iso_length_eq hα hS hS' φ v]

private lemma iso_rank_babaiChildRel_eq {α : Cardinal.{u}} {S S' : Set α.ord.ToType}
    (hα : Cardinal.aleph0 ≤ α) (hS : #S = α) (hS' : #S' = α)
    (φ : babaiOrdinalTree α S ≃g babaiOrdinalTree α S') (v : BabaiChain α S) :
    WellFounded.rank (@BabaiChildRel α S') (φ v) =
      WellFounded.rank (@BabaiChildRel α S) v := by
  refine WellFounded.induction (instWellFoundedBabaiChildRel α S) v
    (C := fun z ↦ WellFounded.rank (@BabaiChildRel α S') (φ z) =
      WellFounded.rank (@BabaiChildRel α S) z)
    fun v ih ↦ ?_
  let e : { w : BabaiChain α S // BabaiChildRel w v } ≃
      { w' : BabaiChain α S' // BabaiChildRel w' (φ v) } :=
    { toFun := fun w ↦ ⟨φ w.1, (iso_babaiChildRel_iff hα hS hS' φ w.1 v).mpr w.2⟩
      invFun := fun w' ↦
        ⟨φ.symm w'.1, (iso_babaiChildRel_iff hα hS hS' φ (φ.symm w'.1) v).mp
          (by simpa using w'.2)⟩
      left_inv := fun w ↦ Subtype.ext (φ.symm_apply_apply w.1)
      right_inv := fun w' ↦ Subtype.ext (φ.apply_symm_apply w'.1) }
  rw [WellFounded.rank_eq (@BabaiChildRel α S') (φ v), WellFounded.rank_eq (@BabaiChildRel α S) v]
  refine (iSup_ordinal_equiv e fun w ↦ ?_).symm
  exact congrArg Order.succ (ih w.1 w.2).symm

/-- When `ℵ₀ ≤ α` and `#S = α`, Babai's ordinal chain tree `babaiOrdinalTree α S` is asymmetric. -/
theorem isAsymmetric_babaiOrdinalTree {α : Cardinal.{u}} {S : Set α.ord.ToType}
    (hα : Cardinal.aleph0 ≤ α) (hS : #S = α) :
    IsAsymmetric (babaiOrdinalTree α S) := by
  rw [isAsymmetric_iff_forall_eq_one]
  intro φ
  have hind : ∀ (n : ℕ) (u : BabaiChain α S), u.1.length = n → φ u = u := by
    intro n
    induction n with
    | zero =>
      intro u hu
      have hroot : u = babaiOrdinalRoot α S := BabaiChain.ext (List.length_eq_zero_iff.mp hu)
      rw [hroot]
      exact iso_babaiOrdinalRoot_eq hα hS hS φ
    | succ n ih =>
      rintro ⟨l, hl⟩ hu
      cases l with
      | nil => simp at hu
      | cons x rest =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hu
        let u : BabaiChain α S := ⟨x :: rest, hl⟩
        let u_tail : BabaiChain α S := ⟨rest, BabaiChain.valid_tail hl⟩
        have hchild : BabaiChildRel u u_tail := ⟨x, rfl⟩
        have hφchild : BabaiChildRel (φ u) (φ u_tail) :=
          (iso_babaiChildRel_iff hα hS hS φ u u_tail).mpr hchild
        rw [ih u_tail hu] at hφchild
        obtain ⟨y, hy⟩ := hφchild
        have hφu_eq : φ u = ⟨y :: rest, hy ▸ (φ u).2⟩ := BabaiChain.ext hy
        have hrk : Ordinal.typein (α := α.ord.ToType) (· < ·) y =
            Ordinal.typein (α := α.ord.ToType) (· < ·) x := by
          calc
            Ordinal.typein (α := α.ord.ToType) (· < ·) y
              = WellFounded.rank (@BabaiChildRel α S) ⟨y :: rest, hy ▸ (φ u).2⟩ :=
                (rank_babaiChildRel_cons y rest (hy ▸ (φ u).2)).symm
            _ = WellFounded.rank (@BabaiChildRel α S) (φ u) := by rw [← hφu_eq]
            _ = WellFounded.rank (@BabaiChildRel α S) u :=
                iso_rank_babaiChildRel_eq hα hS hS φ u
            _ = Ordinal.typein (α := α.ord.ToType) (· < ·) x :=
                rank_babaiChildRel_cons x rest hl
        have hyx : y = x := (Ordinal.typein_inj (· < ·)).mp hrk
        exact BabaiChain.ext (hy.trans (by rw [hyx]))
  exact RelIso.ext fun u ↦ hind u.1.length u rfl

private lemma subset_of_iso_babaiOrdinalTree {α : Cardinal.{u}} {S S' : Set α.ord.ToType}
    (hα : Cardinal.aleph0 ≤ α) (hS : #S = α) (hS' : #S' = α)
    (φ : babaiOrdinalTree α S ≃g babaiOrdinalTree α S') :
    S ⊆ S' := by
  intro x hx
  let u : BabaiChain α S := BabaiChain.singleton x hx
  have hlen : (φ u).1.length = 1 := by
    rw [iso_length_eq hα hS hS' φ u]
    rfl
  obtain ⟨y, hy⟩ := List.length_eq_one_iff.mp hlen
  have hy_mem : y ∈ S' := by
    have hne : (φ u).1 ≠ [] := by simp [hy]
    have hlast := (φ u).2.2 hne
    simpa [hy] using hlast
  have hφu_eq : φ u = ⟨[y], hy ▸ (φ u).2⟩ := BabaiChain.ext hy
  have hrk : Ordinal.typein (α := α.ord.ToType) (· < ·) y =
      Ordinal.typein (α := α.ord.ToType) (· < ·) x := by
    calc
      Ordinal.typein (α := α.ord.ToType) (· < ·) y
        = WellFounded.rank (@BabaiChildRel α S') ⟨[y], hy ▸ (φ u).2⟩ :=
          (rank_babaiChildRel_cons y [] (hy ▸ (φ u).2)).symm
      _ = WellFounded.rank (@BabaiChildRel α S') (φ u) := by rw [← hφu_eq]
      _ = WellFounded.rank (@BabaiChildRel α S) u :=
          iso_rank_babaiChildRel_eq hα hS hS' φ u
      _ = Ordinal.typein (α := α.ord.ToType) (· < ·) x :=
          rank_babaiChildRel_cons x [] u.2
  have hyx : y = x := (Ordinal.typein_inj (· < ·)).mp hrk
  exact hyx ▸ hy_mem

/-- For `ℵ₀ ≤ α` and subsets `S, S' : Set α.ord.ToType` of cardinality `α`, the trees
`babaiOrdinalTree α S` and `babaiOrdinalTree α S'` are isomorphic if and only if `S = S'`. -/
theorem nonempty_iso_babaiOrdinalTree_iff {α : Cardinal.{u}} {S S' : Set α.ord.ToType}
    (hα : Cardinal.aleph0 ≤ α) (hS : #S = α) (hS' : #S' = α) :
    Nonempty (babaiOrdinalTree α S ≃g babaiOrdinalTree α S') ↔ S = S' := by
  refine ⟨fun ⟨φ⟩ ↦ Set.Subset.antisymm
    (subset_of_iso_babaiOrdinalTree hα hS hS' φ)
    (subset_of_iso_babaiOrdinalTree hα hS' hS φ.symm), ?_⟩
  rintro rfl
  exact ⟨_root_.SimpleGraph.Iso.refl⟩

/-- **Babai's Theorem on Asymmetric Infinite Trees**: for every infinite cardinal `α` (`ℵ₀ ≤ α`),
there exists a `2 ^ α`-sized family of pairwise non-isomorphic asymmetric trees of vertex
cardinality `α` having no isolated vertices. -/
theorem exists_family_isAsymmetric_isTree_of_aleph0_le {α : Cardinal.{u}}
    (hα : Cardinal.aleph0 ≤ α) :
    ∃ (ι : Type u) (W : ι → Type u) (A : ∀ i : ι, SimpleGraph (W i)),
      #ι = 2 ^ α ∧
      (∀ i : ι, (A i).IsTree) ∧
      (∀ i : ι, #(W i) = α) ∧
      (∀ i : ι, IsAsymmetric (A i)) ∧
      (∀ i : ι, (A i).HasNoIsolatedVertices) ∧
      Pairwise fun i j : ι ↦ IsEmpty (A i ≃g A j) := by
  let M : Type u := α.ord.ToType
  let ι : Type u := { S : Set M // #S = α }
  have hsum : #(M ⊕ M) = #M := by
    simp only [M, Cardinal.mk_sum, Cardinal.mk_ord_toType, Cardinal.lift_id]
    exact Cardinal.add_eq_self hα
  let e : M ⊕ M ≃ M := Classical.choice (Cardinal.eq.mp hsum)
  let mkSet : Set M → Set M := fun X ↦ (e ∘ Sum.inl) '' Set.univ ∪ (e ∘ Sum.inr) '' X
  have hmkSet_card : ∀ X : Set M, #(mkSet X) = α := fun X ↦ by
    refine le_antisymm ?_ ?_
    · exact (Cardinal.mk_set_le (mkSet X)).trans_eq (Cardinal.mk_ord_toType α)
    · let inlEmb : M → mkSet X := fun m ↦ ⟨e (Sum.inl m), Or.inl ⟨m, trivial, rfl⟩⟩
      have hinl : Function.Injective inlEmb := fun m₁ m₂ h ↦
        Sum.inl_injective (e.injective (congrArg Subtype.val h))
      rw [← Cardinal.mk_ord_toType α]
      exact Cardinal.mk_le_of_injective hinl
  let emb : Set M → ι := fun X ↦ ⟨mkSet X, hmkSet_card X⟩
  have hemb_inj : Function.Injective emb := by
    intro X Y hXY
    have hset : mkSet X = mkSet Y := congrArg Subtype.val hXY
    have hmem : ∀ (Z : Set M) (m : M), e (Sum.inr m) ∈ mkSet Z ↔ m ∈ Z := fun Z m ↦ by
      refine ⟨?_, fun hm ↦ Or.inr ⟨m, hm, rfl⟩⟩
      rintro (⟨a, -, ha⟩ | ⟨b, hb, hb_eq⟩)
      · exact absurd (e.injective ha) (by simp)
      · exact Sum.inr_injective (e.injective hb_eq) ▸ hb
    ext m
    rw [← hmem X m, hset, hmem Y m]
  have hcard_ι : #ι = 2 ^ α := by
    refine le_antisymm ?_ ?_
    · calc
        #ι ≤ #(Set M) := Cardinal.mk_le_of_injective Subtype.val_injective
        _ = 2 ^ #M := Cardinal.mk_set
        _ = 2 ^ α := by rw [Cardinal.mk_ord_toType]
    · calc
        2 ^ α = 2 ^ #M := by rw [Cardinal.mk_ord_toType]
        _ = #(Set M) := Cardinal.mk_set.symm
        _ ≤ #ι := Cardinal.mk_le_of_injective hemb_inj
  refine ⟨ι, fun i ↦ BabaiChain α i.1, fun i ↦ babaiOrdinalTree α i.1, hcard_ι,
    fun i ↦ isTree_babaiOrdinalTree α i.1,
    fun i ↦ mk_babaiChain_eq hα i.2,
    fun i ↦ isAsymmetric_babaiOrdinalTree hα i.2,
    fun i ↦ hasNoIsolatedVertices_babaiOrdinalTree hα i.2,
    fun i j hij ↦ ⟨fun φ ↦ hij (Subtype.ext <|
      (nonempty_iso_babaiOrdinalTree_iff hα i.2 j.2).mp ⟨φ⟩)⟩⟩

end BabaiOrdinalTree

/-! ### 3. Finite Contrast Witness -/

section FiniteContrast

/-- Finite contrast to Babai's theorem: on `Fin 2`, no tree is asymmetric (every 2-vertex tree is
isomorphic to $K_2$ and admits the nontrivial vertex-swapping automorphism). -/
theorem not_isAsymmetric_of_isTree_fin_two (T : SimpleGraph (Fin 2)) (hT : T.IsTree) :
    ¬IsAsymmetric T := by
  intro hasym
  obtain ⟨p⟩ := hT.connected.preconnected 0 1
  have hadj01 : T.Adj 0 1 := by
    match p with
    | @Walk.cons _ _ _ w _ hadj _ =>
      fin_cases w
      · exact absurd rfl hadj.ne
      · exact hadj
  have hadj_iff : ∀ x y : Fin 2, T.Adj x y ↔ x ≠ y := by
    intro x y
    fin_cases x <;> fin_cases y
    · simp
    · simpa using hadj01
    · simpa using hadj01.symm
    · simp
  let φ : T ≃g T :=
    { toEquiv := Equiv.swap 0 1
      map_rel_iff' := fun {x y} ↦ by
        rw [hadj_iff, hadj_iff, (Equiv.swap (0 : Fin 2) 1).injective.ne_iff] }
  have hφ : φ = 1 := isAsymmetric_iff_forall_eq_one.mp hasym φ
  have h01 : (1 : Fin 2) = 0 := DFunLike.congr_fun hφ 0
  exact absurd h01 (by decide)

end FiniteContrast

end PaperLib.SimpleGraph
