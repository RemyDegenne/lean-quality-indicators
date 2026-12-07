module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pingshan Li, "On the K\H{o}nig-Egerv\'{a}ry
   theorem for $k$-trees", arXiv:2611.11207 (v1), https://arxiv.org/abs/2611.11207. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_11207.Defs
public import Papers.arxiv_2611_11207.ForestAndTio
public import Papers.arxiv_2611_11207.CycleAndEar
public import Papers.arxiv_2611_11207.StructureClass

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.Linarith

/-!
# Block Reductions for the Induction in $\mathcal{H}_k$

This file formalizes the three block-reduction steps of the induction in Section 3 (lines
353–365) of `K-E-theorem_for_trees.tex`:

- graphs with no nontrivial blocks are trees;
- case (i): removing an endblock of order $k$ reduces both $\nu_k$ and $\tau_k$ by $1$;
- case (ii): replacing a small block satisfying the small-region condition by a spanning tree
  reduces the edge count while preserving connectivity, $\nu_k$, $\tau_k$, and membership in
  $\mathcal{H}_k$;
- case (iii): applying the $k$-tree insertion lemma to a $k$-subdivision block
  $B = \mathrm{Sub}_k(H)$ containing all cut-vertices of $G$ in $B$.

## Main declarations

- `Papers.«arxiv-2611.11207».isTree_of_connected_forall_not_isNontrivialBlock`
- `Papers.«arxiv-2611.11207».endblock_order_k_reduction`
- `Papers.«arxiv-2611.11207».small_region_spanning_tree_reduction`
- `Papers.«arxiv-2611.11207».subdivision_block_reduction`

## Source correspondence

- `K-E-theorem_for_trees.tex`, Section 3 (lines 353–366),
  `arXiv:2611.11207v1`.
-/

namespace Papers.arxiv_2611_11207

open SimpleGraph
open scoped Graph

public section

/-! ### Private subgraph and connectivity helpers -/

private def pullSubgraph {V : Type*} {G : SimpleGraph V} (U : Set V) (S : G.Subgraph) :
    (G.induce U).Subgraph where
  verts := {w : U | w.1 ∈ S.verts}
  Adj := fun a b ↦ S.Adj a.1 b.1
  adj_sub := fun h ↦ S.adj_sub h
  edge_vert := fun h ↦ S.edge_vert h
  symm := ⟨fun _ _ h ↦ S.adj_symm h⟩

private lemma isKTreeSubgraph_pullSubgraph {V : Type*} {G : SimpleGraph V} {U : Set V} {k : ℕ}
    {S : G.Subgraph} (hS : IsKTreeSubgraph G k S) (hsub : S.verts ⊆ U) :
    IsKTreeSubgraph (G.induce U) k (pullSubgraph U S) := by
  have hIso : S.coe ≃g (pullSubgraph U S).coe :=
    { toFun := fun w ↦ ⟨⟨w.1, hsub w.2⟩, w.2⟩
      invFun := fun w ↦ ⟨w.1.1, w.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hcard : (pullSubgraph U S).verts.ncard = k := by
    have himg : Subtype.val '' (pullSubgraph U S).verts = S.verts := by
      ext x
      simp only [Set.mem_image, Subtype.exists, Set.mem_ofPred_eq, exists_and_right,
        exists_eq_right, pullSubgraph]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hsub h, h⟩⟩
    have hScard := hS.ncard_eq
    rw [← himg, Set.ncard_image_of_injective _ Subtype.coe_injective] at hScard
    exact hScard
  exact (isKTreeSubgraph_def _ k _).mpr
    ⟨hS.finite.preimage Subtype.coe_injective.injOn, hcard,
      hIso.symm.isTree_iff.mpr hS.isTree⟩

private lemma mem_cutVerticesIn_of_adj_notMem {V : Type*} [Finite V] {G : SimpleGraph V}
    {B : Set V} (hB : G.IsBlock B) {u v : V} (huB : u ∈ B) (hvB : v ∉ B)
    (hadj : G.Adj u v) : u ∈ cutVerticesIn G B := by
  obtain ⟨C, hC, huvC⟩ := hadj.exists_isBlock_superset_pair
  have huC : u ∈ C := huvC (Set.mem_insert u {v})
  have hvC : v ∈ C := huvC (Set.mem_insert_of_mem u (Set.mem_singleton v))
  have hCB : C ≠ B := fun h ↦ hvB (h ▸ hvC)
  exact (mem_cutVerticesIn).mpr ⟨huB, hB.isCutVertex_of_ne hC hCB.symm huB huC⟩

private lemma subsingleton_ncard_le_one {α : Type*} {s : Set α} (hs : s.Subsingleton) :
    s.ncard ≤ 1 := by
  rcases hs.eq_empty_or_singleton with rfl | ⟨a, rfl⟩
  · simp
  · simp

/-! ### Base case: graphs with no nontrivial blocks are trees -/

/-- A finite connected graph with no nontrivial blocks is a tree. -/
theorem isTree_of_connected_forall_not_isNontrivialBlock {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.Connected)
    (hno : ∀ B : Set V, ¬ IsNontrivialBlock G B) : G.IsTree := by
  refine ⟨hG, ?_⟩
  intro u c hc
  have hvc : (G.induce c.toSubgraph.verts).IsVertexConnected 2 :=
    (isVertexConnected_two_induce_verts hc.isVertexConnected_two_toSubgraph).1
  obtain ⟨_, hconn, hnocut⟩ := isVertexConnected_two_iff.mp hvc
  obtain ⟨B, hB, hsub⟩ := exists_isBlock_superset hconn hnocut
  have hcard_c : 3 ≤ c.toSubgraph.verts.ncard := by
    obtain ⟨φ⟩ := isCycle_nonempty_iso_cycleGraph hc
    rw [← Nat.card_coe_set_eq, Nat.card_congr φ.toEquiv, Nat.card_fin]
    exact hc.three_le_length
  have hcard_B : 3 ≤ B.ncard :=
    hcard_c.trans (Set.ncard_le_ncard hsub (Set.toFinite B))
  exact hno B ((isNontrivialBlock_def G B).mpr ⟨hB, hcard_B⟩)

/-! ### Case (i): endblock of order `k` -/

private lemma mem_of_isKTreeSubgraph_inter_nonempty {V : Type*} [Finite V] {G : SimpleGraph V}
    {U : Set V} {r : V} {k : ℕ} (hrU : r ∈ U) (hUcard : U.ncard ≤ k)
    (hUiso : ∀ u ∈ U \ {r}, ∀ v ∉ U, ¬ G.Adj u v)
    {S : G.Subgraph} (hS : IsKTreeSubgraph G k S) (hne : (S.verts ∩ U).Nonempty) :
    r ∈ S.verts := by
  by_contra hrS
  obtain ⟨w, hwS, hwU⟩ := hne
  have hsub : S.verts ⊆ U \ {r} := by
    intro z hzS
    obtain ⟨p⟩ := hS.isTree.connected ⟨w, hwS⟩ ⟨z, hzS⟩
    suffices h : ∀ {a b : S.verts}, S.coe.Walk a b → a.1 ∈ U \ {r} → b.1 ∈ U \ {r} from
      h p ⟨hwU, fun h ↦ hrS (h ▸ hwS)⟩
    intro a b walk ha
    induction walk with
    | nil => exact ha
    | @cons x y _ hxy _ ih =>
      apply ih
      have hy_ne : y.1 ≠ r := fun h ↦ hrS (h ▸ y.2)
      have hyU : y.1 ∈ U := by
        by_contra hy_not
        exact hUiso x.1 ha y.1 hy_not (S.adj_sub hxy)
      exact ⟨hyU, hy_ne⟩
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  have hsdiff := Set.ncard_sdiff_singleton_add_one hrU (Set.toFinite U)
  have hScard := hS.ncard_eq
  omega

/-- **Case (i) reduction**: Removing an endblock `B` of order `k ≥ 3` from a finite connected
graph `G` decreases both $\nu_k(G)$ and $\tau_k(G)$ by `1`. -/
theorem endblock_order_k_reduction {V : Type*} [Finite V] {G : SimpleGraph V} {B : Set V}
    {k : ℕ} (hk : 3 ≤ k) (_hG : G.Connected) (hB : IsNontrivialBlock G B)
    (hend : IsEndblock G B) (hcard : B.ncard = k) :
    genKMatchingNum G k = genKMatchingNum (G.induce Bᶜ) k + 1 ∧
    genKVertexCoverNum G k = genKVertexCoverNum (G.induce Bᶜ) k + 1 := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨r, hrB, hcut_sub⟩ : ∃ r ∈ B, cutVerticesIn G B ⊆ {r} := by
    by_cases hne : (cutVerticesIn G B).Nonempty
    · obtain ⟨r, hr⟩ := hne
      have hcard1 : (cutVerticesIn G B).ncard = 1 := le_antisymm
        hend.ncard_cutVerticesIn_le_one ((Set.ncard_pos (Set.toFinite _)).mpr ⟨r, hr⟩)
      obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hcard1
      rw [ha, Set.mem_singleton_iff] at hr
      subst hr
      exact ⟨r, (mem_cutVerticesIn.mp (ha ▸ Set.mem_singleton r)).1, ha ▸ Set.Subset.rfl⟩
    · obtain ⟨r, hrB⟩ := hB.isBlock.nonempty
      exact ⟨r, hrB, by simp [Set.not_nonempty_iff_eq_empty.mp hne]⟩
  have hBiso : ∀ u ∈ B \ {r}, ∀ v ∉ B, ¬ G.Adj u v := fun u ⟨huB, hur⟩ v hvB hadj ↦
    hur (Set.mem_singleton_iff.mp (hcut_sub (mem_cutVerticesIn_of_adj_notMem hB.isBlock huB
      hvB hadj)))
  have hhit_r : ∀ {S : G.Subgraph}, IsKTreeSubgraph G k S → (S.verts ∩ B).Nonempty →
      r ∈ S.verts := fun hS hne ↦
    mem_of_isKTreeSubgraph_inter_nonempty hrB (le_of_eq hcard) hBiso hS hne
  obtain ⟨S_B₀, hS_B₀⟩ := exists_isKTreeSubgraph_of_connected (G.induce B)
    hB.isBlock.connected hk1 (by rw [Nat.card_coe_set_eq, hcard])
  let inclB : G.induce B →g G := (Embedding.induce B).toHom
  let S_B : G.Subgraph := S_B₀.map inclB
  have hS_B : IsKTreeSubgraph G k S_B := hS_B₀.map inclB Subtype.coe_injective
  have hS_B_sub : S_B.verts ⊆ B := by rintro x ⟨y, _, rfl⟩; exact y.2
  have hnu : genKMatchingNum G k = genKMatchingNum (G.induce Bᶜ) k + 1 := by
    apply le_antisymm
    · obtain ⟨M, hMfin, hM, hMcard⟩ := exists_isGenKMatching_ncard_eq G hk1
      let M₁ : Set G.Subgraph := {S ∈ M | (S.verts ∩ B).Nonempty}
      let M₂ : Set G.Subgraph := {S ∈ M | Disjoint S.verts B}
      have hM1fin : M₁.Finite := hMfin.subset fun _ h ↦ h.1
      have hM2fin : M₂.Finite := hMfin.subset fun _ h ↦ h.1
      have hunion : M₁ ∪ M₂ = M := by
        ext S; simp only [Set.mem_union, Set.mem_sep_iff, M₁, M₂]
        refine ⟨fun h ↦ h.elim And.left And.left, fun h ↦ ?_⟩
        by_cases hne : (S.verts ∩ B).Nonempty
        · exact Or.inl ⟨h, hne⟩
        · rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hne
          exact Or.inr ⟨h, hne⟩
      have hdisjM : Disjoint M₁ M₂ := Set.disjoint_left.mpr fun S h₁ h₂ ↦ by
        obtain ⟨x, hxS, hxB⟩ := h₁.2; exact h₂.2.le_bot ⟨hxS, hxB⟩
      have hM1_sub : M₁.Subsingleton := fun S₁ h₁ S₂ h₂ ↦ by
        by_contra hne
        exact (((isGenKMatching_def G k M).mp hM).2 h₁.1 h₂.1 hne).le_bot
          ⟨hhit_r (((isGenKMatching_def G k M).mp hM).1 S₁ h₁.1) h₁.2,
           hhit_r (((isGenKMatching_def G k M).mp hM).1 S₂ h₂.1) h₂.2⟩
      have hM2_le : M₂.ncard ≤ genKMatchingNum (G.induce Bᶜ) k := by
        let toC : G.Subgraph → (G.induce Bᶜ).Subgraph := pullSubgraph Bᶜ
        let M₂' : Set (G.induce Bᶜ).Subgraph := toC '' M₂
        have hinj : Set.InjOn toC M₂ := fun S₁ h₁ S₂ h₂ heq ↦ by
          by_contra hne
          have hv : (toC S₁).verts = (toC S₂).verts := congrArg Subgraph.verts heq
          obtain ⟨x, hx1⟩ := (((isGenKMatching_def G k M).mp hM).1 S₁ h₁.1).nonempty
          have hx2 : (⟨x, Set.disjoint_left.mp h₁.2 hx1⟩ : ↥Bᶜ) ∈ (toC S₂).verts :=
            hv ▸ hx1
          exact (((isGenKMatching_def G k M).mp hM).2 h₁.1 h₂.1 hne).le_bot ⟨hx1, hx2⟩
        have hM₂' : IsGenKMatching (G.induce Bᶜ) k M₂' := by
          rw [isGenKMatching_def]
          refine ⟨?_, ?_⟩
          · rintro _ ⟨S, hS, rfl⟩
            exact isKTreeSubgraph_pullSubgraph (((isGenKMatching_def G k M).mp hM).1 S hS.1)
              fun x hx hxB ↦ hS.2.le_bot ⟨hx, hxB⟩
          · rintro _ ⟨S₁, h₁, rfl⟩ _ ⟨S₂, h₂, rfl⟩ hne
            exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
              (((isGenKMatching_def G k M).mp hM).2 h₁.1 h₂.1
                (fun h ↦ hne (congrArg toC h))).le_bot ⟨hx₁, hx₂⟩
        calc M₂.ncard = M₂'.ncard := hinj.ncard_image.symm
          _ ≤ genKMatchingNum (G.induce Bᶜ) k :=
            hM₂'.ncard_le_genKMatchingNum hk1 (hM2fin.image _)
      calc genKMatchingNum G k = (M₁ ∪ M₂).ncard := by rw [← hMcard, hunion]
        _ = M₁.ncard + M₂.ncard := Set.ncard_union_eq hdisjM hM1fin hM2fin
        _ ≤ genKMatchingNum (G.induce Bᶜ) k + 1 := by
          have := subsingleton_ncard_le_one hM1_sub; omega
    · obtain ⟨M', hM'fin, hM', hM'card⟩ := exists_isGenKMatching_ncard_eq (G.induce Bᶜ) hk1
      let inclC : G.induce Bᶜ →g G := (Embedding.induce Bᶜ).toHom
      let M_lift : Set G.Subgraph := Subgraph.map inclC '' M'
      let M : Set G.Subgraph := insert S_B M_lift
      have hMlift_sub : ∀ S ∈ M_lift, S.verts ⊆ Bᶜ := by
        rintro _ ⟨S, _, rfl⟩ x ⟨y, _, rfl⟩; exact y.2
      have hSB_not_mem : S_B ∉ M_lift := fun hmem ↦ by
        obtain ⟨x, hx⟩ := hS_B.nonempty; exact hMlift_sub S_B hmem hx (hS_B_sub hx)
      have hinj : Set.InjOn (Subgraph.map inclC) M' := fun S₁ h₁ S₂ h₂ heq ↦ by
        by_contra hne
        have hv : (S₁.map inclC).verts = (S₂.map inclC).verts := congrArg Subgraph.verts heq
        obtain ⟨x, hx1⟩ := (((isGenKMatching_def _ k M').mp hM').1 S₁ h₁).nonempty
        have hx1' : x.1 ∈ (S₁.map inclC).verts := ⟨x, hx1, rfl⟩
        rw [hv] at hx1'
        obtain ⟨y, hy2, hyx⟩ := hx1'
        exact (((isGenKMatching_def _ k M').mp hM').2 h₁ h₂ hne).le_bot
          ⟨hx1, Subtype.ext hyx.symm ▸ hy2⟩
      have hM : IsGenKMatching G k M := by
        rw [isGenKMatching_def]
        refine ⟨fun S hS ↦ ?_, fun S₁ h₁ S₂ h₂ hne ↦ ?_⟩
        · rcases Set.mem_insert_iff.mp hS with rfl | ⟨S', hS', rfl⟩
          · exact hS_B
          · exact (((isGenKMatching_def _ k M').mp hM').1 S' hS').map inclC Subtype.coe_injective
        · rcases Set.mem_insert_iff.mp h₁ with rfl | ⟨S₁', h₁', rfl⟩ <;>
            rcases Set.mem_insert_iff.mp h₂ with rfl | ⟨S₂', h₂', rfl⟩
          · exact (hne rfl).elim
          · exact Set.disjoint_left.mpr fun x hx1 hx2 ↦
              hMlift_sub (S₂'.map inclC) ⟨S₂', h₂', rfl⟩ hx2 (hS_B_sub hx1)
          · exact Set.disjoint_left.mpr fun x hx1 hx2 ↦
              hMlift_sub (S₁'.map inclC) ⟨S₁', h₁', rfl⟩ hx1 (hS_B_sub hx2)
          · rw [Set.disjoint_left]
            rintro x ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, heqy⟩
            exact (((isGenKMatching_def _ k M').mp hM').2 h₁' h₂'
              (fun h ↦ hne (congrArg (Subgraph.map inclC) h))).le_bot
              ⟨hy₁, Subtype.ext heqy.symm ▸ hy₂⟩
      have hMcard : M.ncard = M'.ncard + 1 := by
        rw [Set.ncard_insert_of_notMem hSB_not_mem (hM'fin.image _), hinj.ncard_image]
      calc genKMatchingNum (G.induce Bᶜ) k + 1 = M.ncard := by rw [← hM'card, hMcard]
        _ ≤ genKMatchingNum G k := hM.ncard_le_genKMatchingNum hk1 ((hM'fin.image _).insert S_B)
  have htau : genKVertexCoverNum G k = genKVertexCoverNum (G.induce Bᶜ) k + 1 := by
    apply le_antisymm
    · obtain ⟨X', hX'fin, hX', hX'card⟩ :=
        exists_isGenKVertexCover_ncard_eq (G.induce Bᶜ) k
      let X : Set V := insert r (Subtype.val '' X')
      have hX : IsGenKVertexCover G k X := by
        rw [isGenKVertexCover_def]
        intro S hS
        by_cases hhit : (S.verts ∩ B).Nonempty
        · exact ⟨r, Set.mem_insert r _, hhit_r hS hhit⟩
        · rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hhit
          have hsub : S.verts ⊆ Bᶜ := fun x hx hxB ↦ hhit.le_bot ⟨hx, hxB⟩
          have hS' := isKTreeSubgraph_pullSubgraph hS hsub
          obtain ⟨w, hwX', hwS'⟩ := (isGenKVertexCover_def _ k X').mp hX' _ hS'
          exact ⟨w.1, Set.mem_insert_of_mem r ⟨w, hwX', rfl⟩, hwS'⟩
      have hXcard : X.ncard ≤ X'.ncard + 1 := by
        have h1 := Set.ncard_insert_le r (Subtype.val '' X')
        rwa [Set.ncard_image_of_injective X' Subtype.coe_injective] at h1
      calc genKVertexCoverNum G k ≤ X.ncard :=
            genKVertexCoverNum_le_ncard ((hX'fin.image _).insert r) hX
        _ ≤ genKVertexCoverNum (G.induce Bᶜ) k + 1 := by omega
    · obtain ⟨X, hXfin, hX, hXcard⟩ := exists_isGenKVertexCover_ncard_eq G k
      let XB : Set V := X ∩ B
      let Xout : Set V := X \ B
      have hXB_ge : 1 ≤ XB.ncard := (Set.ncard_pos (hXfin.inter_of_left B)).mpr (by
        obtain ⟨x, hxX, hxS⟩ := (isGenKVertexCover_def G k X).mp hX S_B hS_B
        exact ⟨x, hxX, hS_B_sub hxS⟩)
      let X' : Set ↥Bᶜ := {w : ↥Bᶜ | w.1 ∈ Xout}
      have hX'cov : IsGenKVertexCover (G.induce Bᶜ) k X' := by
        rw [isGenKVertexCover_def]
        intro S' hS'
        let incl : G.induce Bᶜ →g G := (Embedding.induce Bᶜ).toHom
        obtain ⟨z, hzX, w, hwS', rfl⟩ :=
          (isGenKVertexCover_def G k X).mp hX (S'.map incl) (hS'.map incl Subtype.coe_injective)
        exact ⟨w, ⟨hzX, w.2⟩, hwS'⟩
      have hX'_le : genKVertexCoverNum (G.induce Bᶜ) k ≤ Xout.ncard := by
        have himg : Subtype.val '' X' ⊆ Xout := by rintro x ⟨w, hw, rfl⟩; exact hw
        have hle := Set.ncard_le_ncard himg (hXfin.subset Set.sdiff_subset)
        rw [Set.ncard_image_of_injective X' Subtype.coe_injective] at hle
        exact (genKVertexCoverNum_le_ncard (Set.toFinite _) hX'cov).trans hle
      have hX_eq : XB.ncard + Xout.ncard = X.ncard := by
        rw [← Set.ncard_union_eq (Set.disjoint_left.mpr fun _ (h1 : _ ∈ X ∩ B)
          (h2 : _ ∈ X \ B) ↦ h2.2 h1.2) (hXfin.inter_of_left B)
          (hXfin.subset Set.sdiff_subset), Set.inter_union_sdiff]
      omega
  exact ⟨hnu, htau⟩

/-! ### Case (ii): small-region spanning-tree replacement -/

private lemma exists_isKTreeSubgraph_mem_of_connected {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : G.Connected) (r : V) {j : ℕ} (hj1 : 1 ≤ j)
    (hjV : j ≤ Nat.card V) :
    ∃ S : G.Subgraph, IsKTreeSubgraph G j S ∧ r ∈ S.verts := by
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  suffices h : ∀ (W : Type _) [Finite W] (T₀ : SimpleGraph W) (r₀ : W),
      T₀.IsTree → j ≤ Nat.card W →
      ∃ S : T₀.Subgraph, IsKTreeSubgraph T₀ j S ∧ r₀ ∈ S.verts by
    obtain ⟨S, hS, hrS⟩ := h V T r hT hjV
    exact ⟨S.map (Hom.ofLE hTG),
      hS.map (Hom.ofLE hTG) Function.injective_id, ⟨r, hrS, rfl⟩⟩
  intro W _ T₀ r₀ hT₀ hjW
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hjW
  induction m generalizing W with
  | zero =>
    rw [add_zero] at hm
    refine ⟨⊤, (isKTreeSubgraph_def _ j _).mpr ⟨Set.toFinite _, ?_, ?_⟩, trivial⟩
    · rw [Subgraph.verts_top, Set.ncard_univ, hm]
    · exact (Subgraph.topIso (G := T₀)).isTree_iff.mpr hT₀
  | succ m ih =>
    classical
    have := Fintype.ofFinite W
    have hcard : 2 ≤ Fintype.card W := by rw [← Nat.card_eq_fintype_card]; omega
    have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u₁, u₂, hu12, hdu1, hdu2⟩ := hT₀.exists_ne_and_degree_eq_one
    obtain ⟨u, hur, hdu⟩ : ∃ u : W, u ≠ r₀ ∧ T₀.degree u = 1 :=
      if h1 : u₁ = r₀ then ⟨u₂, fun h2 ↦ hu12 (h1.trans h2.symm), hdu2⟩
      else ⟨u₁, h1, hdu1⟩
    have hT' : (T₀.induce ({u}ᶜ : Set W)).IsTree :=
      ⟨hT₀.connected.induce_compl_singleton_of_degree_eq_one hdu, hT₀.isAcyclic.induce _⟩
    have hcard' : Nat.card ({u}ᶜ : Set W) + 1 = Nat.card W := by
      rw [Nat.card_coe_set_eq,
        show ({u}ᶜ : Set W) = Set.univ \ {u} from Set.compl_eq_univ_sdiff _,
        Set.ncard_sdiff_singleton_add_one (Set.mem_univ u) Set.finite_univ, Set.ncard_univ]
    have hr'_mem : r₀ ∈ ({u}ᶜ : Set W) := fun h ↦ hur (Set.mem_singleton_iff.mp h).symm
    obtain ⟨S', hS', hrS'⟩ :=
      ih ({u}ᶜ : Set W) (T₀.induce _) ⟨r₀, hr'_mem⟩ hT' (by omega) (by omega)
    let incl : T₀.induce ({u}ᶜ : Set W) →g T₀ := (Embedding.induce ({u}ᶜ : Set W)).toHom
    exact ⟨S'.map incl,
      hS'.map incl Subtype.coe_injective, ⟨⟨r₀, hr'_mem⟩, hrS', rfl⟩⟩

private lemma isTree_sdiff_small_of_isKTreeSubgraph {V : Type*}
    {G₁ G₂ : SimpleGraph V} {B U : Set V} {r : V} {k : ℕ}
    (hBU : B ⊆ U) (hrU : r ∈ U)
    (hAdj : ∀ u ∉ B, ∀ v, G₁.Adj u v ↔ G₂.Adj u v)
    (hUiso : ∀ u ∈ U \ {r}, ∀ v ∉ U, ¬ G₁.Adj u v)
    {S₀ : G₁.Subgraph} (hS₀ : IsKTreeSubgraph G₁ k S₀) (hrS₀ : r ∈ S₀.verts) :
    ∃ S_out : G₂.Subgraph,
      S_out.verts = S₀.verts \ (U \ {r}) ∧ S_out.coe.IsTree := by
  classical
  let A : Set V := S₀.verts \ (U \ {r})
  have hA_sub : A ⊆ S₀.verts := Set.sdiff_subset
  have hA_out : ∀ x ∈ A, x ≠ r → x ∉ B := by
    intro x ⟨_, hx⟩ hxr hxB
    exact hx ⟨hBU hxB, hxr⟩
  have hAdj_A : ∀ u ∈ A, ∀ v ∈ A, S₀.Adj u v → G₂.Adj u v := by
    intro u huA v hvA huv
    have hne : u ≠ v := G₁.ne_of_adj (S₀.adj_sub huv)
    by_cases hur : u = r
    · subst hur
      exact ((hAdj v (hA_out v hvA hne.symm) u).mp (S₀.adj_sub huv.symm)).symm
    · exact (hAdj u (hA_out u huA hur) v).mp (S₀.adj_sub huv)
  let S_out : G₂.Subgraph :=
    { verts := A
      Adj := fun u v ↦ u ∈ A ∧ v ∈ A ∧ S₀.Adj u v
      adj_sub := fun {u v} h ↦ hAdj_A u h.1 v h.2.1 h.2.2
      edge_vert := fun h ↦ h.1
      symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, S₀.adj_symm h.2.2⟩⟩ }
  have hrA : r ∈ A := ⟨hrS₀, fun h ↦ h.2 rfl⟩
  have hreach : ∀ v (hv : v ∈ A), S_out.coe.Reachable ⟨r, hrA⟩ ⟨v, hv⟩ := by
    intro v hv
    obtain ⟨p, hp, _⟩ := hS₀.isTree.existsUnique_path ⟨r, hrS₀⟩ ⟨v, hA_sub hv⟩
    have hp_sub : ∀ z ∈ p.support, z.1 ∈ A := by
      intro z hz
      by_contra hz_not
      have hzU : z.1 ∈ U \ {r} := by
        by_contra hnot
        exact hz_not ⟨z.2, hnot⟩
      have hzr : z.1 ≠ r := hzU.2
      have hq_not_r : ∀ w ∈ (p.dropUntil z hz).support, w.1 ≠ r := by
        intro w hw hwr
        have hw_eq : w = ⟨r, hrS₀⟩ := Subtype.ext hwr
        have hspec := p.take_spec hz
        have hdup := hp.support_nodup
        rw [← hspec, Walk.support_append] at hdup
        have hr_take : (⟨r, hrS₀⟩ : S₀.verts) ∈ (p.takeUntil z hz).support :=
          Walk.start_mem_support _
        have hr_not_tail : (⟨r, hrS₀⟩ : S₀.verts) ∉ (p.dropUntil z hz).support.tail :=
          List.disjoint_of_nodup_append hdup hr_take
        have hmem : (⟨r, hrS₀⟩ : S₀.verts) ∈ (p.dropUntil z hz).support := hw_eq ▸ hw
        revert hmem
        cases hq : p.dropUntil z hz with
        | nil =>
          intro hmem
          rw [Walk.support_nil, List.mem_singleton] at hmem
          exact hzr (congrArg Subtype.val hmem.symm)
        | cons _ q' =>
          intro hmem
          rw [Walk.support_cons, List.mem_cons] at hmem
          rcases hmem with hreq | hqt
          · exact hzr (congrArg Subtype.val hreq.symm)
          · apply hr_not_tail
            rw [hq, Walk.support_cons, List.tail_cons]
            exact hqt
      have hq_in : ∀ {a b : S₀.verts} (walk : S₀.coe.Walk a b),
          a.1 ∈ U \ {r} → (∀ w ∈ walk.support, w.1 ≠ r) → b.1 ∈ U \ {r} := by
        intro a b walk ha hnr
        induction walk with
        | nil => exact ha
        | @cons x y _ hxy _ ih =>
          have hy_ne : y.1 ≠ r := hnr y (by simp)
          have hy_U : y.1 ∈ U := by
            by_contra hy_not
            exact hUiso x.1 ha y.1 hy_not (S₀.adj_sub hxy)
          exact ih ⟨hy_U, hy_ne⟩ (fun w hw ↦ hnr w (List.mem_cons_of_mem _ hw))
      have hv_in : v ∈ U \ {r} := hq_in (p.dropUntil z hz) hzU hq_not_r
      exact hv.2 hv_in
    let f : S₀.coe.induce {x : S₀.verts | x.1 ∈ A} →g S_out.coe :=
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        map_rel' := fun {a b} hab ↦ ⟨a.2, b.2, hab⟩ }
    exact ⟨(p.induce {x : S₀.verts | x.1 ∈ A} (fun z hz ↦ hp_sub z hz)).map f⟩
  have hconn : S_out.coe.Connected :=
    { preconnected := fun x y ↦ (hreach x.1 x.2).symm.trans (hreach y.1 y.2)
      nonempty := ⟨⟨r, hrA⟩⟩ }
  have hIso : S_out.coe ≃g S₀.coe.induce {x : S₀.verts | x.1 ∈ A} :=
    { toFun := fun x ↦ ⟨⟨x.1, hA_sub x.2⟩, x.2⟩
      invFun := fun x ↦ ⟨x.1.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {a b} ↦
        ⟨fun h ↦ ⟨a.2, b.2, h⟩, fun h ↦ h.2.2⟩ }
  have hacyc : S_out.coe.IsAcyclic :=
    (hIso.isAcyclic_iff).mpr (hS₀.isTree.isAcyclic.induce _)
  exact ⟨S_out, rfl, ⟨hconn, hacyc⟩⟩

private lemma sym2_map_coe_injective {V : Type*} (S : Set V) :
    Function.Injective (Sym2.map (Subtype.val : S → V)) := by
  rintro e₁ e₂ heq
  induction e₁ with | h a₁ b₁ =>
  induction e₂ with | h a₂ b₂ =>
  change s(a₁.1, b₁.1) = s(a₂.1, b₂.1) at heq
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [Subtype.ext h1, Subtype.ext h2]
  · simp [Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap]

private lemma subgraph_coe_edgeSet_ncard {V : Type*} {G : SimpleGraph V}
    (S : G.Subgraph) : Nat.card S.coe.edgeSet = S.edgeSet.ncard := by
  have hmap : Sym2.map (Subtype.val : S.verts → V) '' S.coe.edgeSet = S.edgeSet := by
    ext e
    induction e with | h u v =>
    simp only [Set.mem_image, Subgraph.mem_edgeSet]
    constructor
    · rintro ⟨e', he', heq⟩
      induction e' with | h u' v' =>
      change s(u'.1, v'.1) = s(u, v) at heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact he'
      · exact S.adj_symm he'
    · intro huv
      exact ⟨s(⟨u, S.edge_vert huv⟩, ⟨v, S.edge_vert (S.adj_symm huv)⟩), huv, rfl⟩
  rw [← hmap, Set.ncard_image_of_injective _ (sym2_map_coe_injective S.verts),
    Nat.card_coe_set_eq]

private lemma isKTreeSubgraph_union_of_inter_singleton {V : Type*} [Finite V]
    {G : SimpleGraph V} {k : ℕ} {r : V} {S₁ S₂ : G.Subgraph}
    (hT₁ : S₁.coe.IsTree) (hT₂ : S₂.coe.IsTree)
    (hinter : S₁.verts ∩ S₂.verts = {r})
    (hcard : S₁.verts.ncard + S₂.verts.ncard - 1 = k) :
    ∃ S : G.Subgraph, IsKTreeSubgraph G k S ∧ S.verts = S₁.verts ∪ S₂.verts := by
  let S : G.Subgraph :=
    { verts := S₁.verts ∪ S₂.verts
      Adj := fun u v ↦ S₁.Adj u v ∨ S₂.Adj u v
      adj_sub := fun h ↦ h.elim (fun h1 ↦ S₁.adj_sub h1) (fun h2 ↦ S₂.adj_sub h2)
      edge_vert := fun h ↦ h.elim (fun h1 ↦ Or.inl (S₁.edge_vert h1))
        (fun h2 ↦ Or.inr (S₂.edge_vert h2))
      symm := ⟨fun _ _ h ↦ h.elim (fun h1 ↦ Or.inl (S₁.adj_symm h1))
        (fun h2 ↦ Or.inr (S₂.adj_symm h2))⟩ }
  have hr1 : r ∈ S₁.verts := (hinter ▸ Set.mem_singleton r).1
  have hr2 : r ∈ S₂.verts := (hinter ▸ Set.mem_singleton r).2
  have hrS : r ∈ S.verts := Or.inl hr1
  have hreach : ∀ v (hv : v ∈ S.verts), S.coe.Reachable ⟨r, hrS⟩ ⟨v, hv⟩ := by
    intro v hv
    rcases hv with hv1 | hv2
    · let f₁ : S₁.coe →g S.coe := ⟨fun x ↦ ⟨x.1, Or.inl x.2⟩, fun h ↦ Or.inl h⟩
      exact (hT₁.connected ⟨r, hr1⟩ ⟨v, hv1⟩).map f₁
    · let f₂ : S₂.coe →g S.coe := ⟨fun x ↦ ⟨x.1, Or.inr x.2⟩, fun h ↦ Or.inr h⟩
      exact (hT₂.connected ⟨r, hr2⟩ ⟨v, hv2⟩).map f₂
  have hconn : S.coe.Connected :=
    { preconnected := fun x y ↦ (hreach x.1 x.2).symm.trans (hreach y.1 y.2)
      nonempty := ⟨⟨r, hrS⟩⟩ }
  have hE₁ : S₁.edgeSet.ncard + 1 = S₁.verts.ncard := by
    have he := (isTree_iff_connected_and_card.mp hT₁).2
    rwa [subgraph_coe_edgeSet_ncard S₁, Nat.card_coe_set_eq] at he
  have hE₂ : S₂.edgeSet.ncard + 1 = S₂.verts.ncard := by
    have he := (isTree_iff_connected_and_card.mp hT₂).2
    rwa [subgraph_coe_edgeSet_ncard S₂, Nat.card_coe_set_eq] at he
  have hE_eq : S.edgeSet = S₁.edgeSet ∪ S₂.edgeSet := by
    ext e; induction e with | h u v => rfl
  have hE_disj : Disjoint S₁.edgeSet S₂.edgeSet := by
    rw [Set.disjoint_left]
    intro e he₁ he₂
    induction e with | h u v =>
    have hu : u ∈ S₁.verts ∩ S₂.verts := ⟨S₁.edge_vert he₁, S₂.edge_vert he₂⟩
    have hv : v ∈ S₁.verts ∩ S₂.verts :=
      ⟨S₁.edge_vert (S₁.adj_symm he₁), S₂.edge_vert (S₂.adj_symm he₂)⟩
    rw [hinter] at hu hv
    exact G.ne_of_adj (S₁.adj_sub he₁) (hu.trans hv.symm)
  have hE_S : S.edgeSet.ncard = S₁.edgeSet.ncard + S₂.edgeSet.ncard := by
    rw [hE_eq, Set.ncard_union_eq hE_disj (Set.toFinite _) (Set.toFinite _)]
  have h1 : 1 ≤ S₁.verts.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨r, hr1⟩
  have h2 : 1 ≤ S₂.verts.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨r, hr2⟩
  have hV_card : S.verts.ncard = k := by
    have hu := Set.ncard_union_add_ncard_inter S₁.verts S₂.verts
      (Set.toFinite _) (Set.toFinite _)
    rw [hinter, Set.ncard_singleton] at hu
    change (S₁.verts ∪ S₂.verts).ncard = k
    omega
  have hT : S.coe.IsTree := by
    rw [isTree_iff_connected_and_card]
    refine ⟨hconn, ?_⟩
    rw [subgraph_coe_edgeSet_ncard S, hE_S, Nat.card_coe_set_eq]
    omega
  exact ⟨S, (isKTreeSubgraph_def G k S).mpr ⟨Set.toFinite _, hV_card, hT⟩, rfl⟩

private lemma transfer_isKTreeSubgraph_disjoint {V : Type*} {G₁ G₂ : SimpleGraph V}
    {B U : Set V} {k : ℕ} (hBU : B ⊆ U)
    (hAdj : ∀ u ∉ B, ∀ v, G₁.Adj u v ↔ G₂.Adj u v)
    (S : G₁.Subgraph) (hS : IsKTreeSubgraph G₁ k S) (hdisj : Disjoint S.verts U) :
    ∃ S' : G₂.Subgraph, IsKTreeSubgraph G₂ k S' ∧ S'.verts = S.verts := by
  let S' : G₂.Subgraph :=
    { verts := S.verts
      Adj := S.Adj
      adj_sub := fun {u _} h ↦
        (hAdj u (fun huB ↦ hdisj.le_bot ⟨S.edge_vert h, hBU huB⟩) _).mp (S.adj_sub h)
      edge_vert := fun h ↦ S.edge_vert h
      symm := ⟨fun _ _ h ↦ S.adj_symm h⟩ }
  have hIso : S.coe ≃g S'.coe :=
    { toFun := fun v ↦ ⟨v.1, v.2⟩, invFun := fun v ↦ ⟨v.1, v.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  exact ⟨S', (isKTreeSubgraph_def _ k _).mpr
    ⟨hS.finite, hS.ncard_eq, hIso.symm.isTree_iff.mpr hS.isTree⟩, rfl⟩

private lemma genKMatchingNum_le_of_small_region {V : Type*} [Finite V]
    {G₁ G₂ : SimpleGraph V} {B U : Set V} {r : V} {k : ℕ}
    (hk : 1 ≤ k) (hBU : B ⊆ U) (hrU : r ∈ U) (hUcard : U.ncard ≤ k)
    (hUconn₂ : (G₂.induce U).Connected)
    (hAdj : ∀ u ∉ B, ∀ v, G₁.Adj u v ↔ G₂.Adj u v)
    (hUiso : ∀ u ∈ U \ {r}, ∀ v ∉ U, ¬ G₁.Adj u v) :
    genKMatchingNum G₁ k ≤ genKMatchingNum G₂ k := by
  classical
  obtain ⟨M, hMfin, hM, hMcard⟩ := exists_isGenKMatching_ncard_eq G₁ hk
  let M₁ : Set G₁.Subgraph := {S ∈ M | (S.verts ∩ U).Nonempty}
  let M₂ : Set G₁.Subgraph := {S ∈ M | Disjoint S.verts U}
  have hM1fin : M₁.Finite := hMfin.subset fun _ h ↦ h.1
  have hM2fin : M₂.Finite := hMfin.subset fun _ h ↦ h.1
  have hunion : M₁ ∪ M₂ = M := by
    ext S; simp only [Set.mem_union, Set.mem_sep_iff, M₁, M₂]
    refine ⟨fun h ↦ h.elim And.left And.left, fun h ↦ ?_⟩
    by_cases hne : (S.verts ∩ U).Nonempty
    · exact Or.inl ⟨h, hne⟩
    · rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hne
      exact Or.inr ⟨h, hne⟩
  have hdisjM : Disjoint M₁ M₂ := Set.disjoint_left.mpr fun S h₁ h₂ ↦ by
    obtain ⟨x, hxS, hxU⟩ := h₁.2; exact h₂.2.le_bot ⟨hxS, hxU⟩
  have hhit_r : ∀ S ∈ M₁, r ∈ S.verts := fun S hS ↦
    mem_of_isKTreeSubgraph_inter_nonempty hrU hUcard hUiso
      (((isGenKMatching_def G₁ k M).mp hM).1 S hS.1) hS.2
  have hM1_sub : M₁.Subsingleton := fun S₁ h₁ S₂ h₂ ↦ by
    by_contra hne
    exact (((isGenKMatching_def G₁ k M).mp hM).2 h₁.1 h₂.1 hne).le_bot
      ⟨hhit_r S₁ h₁, hhit_r S₂ h₂⟩
  choose f_tr hf_tr_kt hf_tr_verts using fun S : M₂ ↦
    transfer_isKTreeSubgraph_disjoint hBU hAdj S.1
      (((isGenKMatching_def G₁ k M).mp hM).1 S.1 S.2.1) S.2.2
  let M₂' : Set G₂.Subgraph := Set.range f_tr
  have hM2'fin : M₂'.Finite := Set.finite_range _
  have hinj_tr : Function.Injective f_tr := fun S₁ S₂ heq ↦ by
    by_contra hne
    obtain ⟨v, hv⟩ := (((isGenKMatching_def G₁ k M).mp hM).1 S₁.1 S₁.2.1).nonempty
    have hv2 : v ∈ S₂.1.verts :=
      (hf_tr_verts S₂) ▸ ((congrArg Subgraph.verts heq) ▸ ((hf_tr_verts S₁).symm ▸ hv))
    exact (((isGenKMatching_def G₁ k M).mp hM).2 S₁.2.1 S₂.2.1
      (fun h ↦ hne (Subtype.ext h))).le_bot ⟨hv, hv2⟩
  have hM2'_card : M₂'.ncard = M₂.ncard := by
    rw [Set.ncard_range_of_injective hinj_tr, Nat.card_coe_set_eq]
  have hM2'_kt : ∀ S' ∈ M₂', IsKTreeSubgraph G₂ k S' := by
    rintro _ ⟨S, rfl⟩; exact hf_tr_kt S
  have hM2'_pw : M₂'.Pairwise fun S₁ S₂ ↦ Disjoint S₁.verts S₂.verts := by
    rintro _ ⟨S₁, rfl⟩ _ ⟨S₂, rfl⟩ hne
    rw [hf_tr_verts S₁, hf_tr_verts S₂]
    exact ((isGenKMatching_def G₁ k M).mp hM).2 S₁.2.1 S₂.2.1
      (fun h ↦ hne (congrArg f_tr (Subtype.ext h)))
  by_cases hM1_ne : M₁.Nonempty
  · obtain ⟨S₀, hS₀M1⟩ := hM1_ne
    have hM1_eq : M₁ = {S₀} := hM1_sub.eq_singleton_of_mem hS₀M1
    have hS₀_kt : IsKTreeSubgraph G₁ k S₀ :=
      ((isGenKMatching_def G₁ k M).mp hM).1 S₀ hS₀M1.1
    have hrS₀ : r ∈ S₀.verts := hhit_r S₀ hS₀M1
    obtain ⟨S_out, hSout_verts, hSout_tree⟩ :=
      isTree_sdiff_small_of_isKTreeSubgraph hBU hrU hAdj hUiso hS₀_kt hrS₀
    let m := (S₀.verts ∩ (U \ {r})).ncard
    have hcard_S₀ : (S₀.verts \ (U \ {r})).ncard + m = k := by
      rw [← Set.ncard_union_eq (Set.disjoint_left.mpr fun _ (h1 : _ ∈ S₀.verts \ (U \ {r}))
        (h2 : _ ∈ S₀.verts ∩ (U \ {r})) ↦ h1.2 h2.2)
        (Set.toFinite _) (Set.toFinite _), Set.sdiff_union_inter, hS₀_kt.ncard_eq]
    have hm_le : m + 1 ≤ Nat.card ↥U := by
      have hm1 : m ≤ (U \ {r}).ncard :=
        Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)
      have hsdiff := Set.ncard_sdiff_singleton_add_one hrU (Set.toFinite U)
      rw [Nat.card_coe_set_eq]; omega
    obtain ⟨S_in₀, hSin₀_kt, hrSin₀⟩ := exists_isKTreeSubgraph_mem_of_connected
      (G₂.induce U) hUconn₂ ⟨r, hrU⟩ (by omega) hm_le
    let inclU : G₂.induce U →g G₂ := (Embedding.induce U).toHom
    let S_in : G₂.Subgraph := S_in₀.map inclU
    have hSin_kt : IsKTreeSubgraph G₂ (m + 1) S_in := hSin₀_kt.map inclU Subtype.coe_injective
    have hrSin : r ∈ S_in.verts := ⟨⟨r, hrU⟩, hrSin₀, rfl⟩
    have hSin_sub : S_in.verts ⊆ U := by rintro x ⟨y, _, rfl⟩; exact y.2
    have hinter_eq : S_out.verts ∩ S_in.verts = {r} := by
      ext x; rw [hSout_verts, Set.mem_inter_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨⟨_, hxU⟩, hxSin⟩ ↦ by
          by_contra hxr; exact hxU ⟨hSin_sub hxSin, hxr⟩,
        fun h ↦ by subst h; exact ⟨⟨hrS₀, fun h' ↦ h'.2 rfl⟩, hrSin⟩⟩
    have hsum_card : S_out.verts.ncard + S_in.verts.ncard - 1 = k := by
      rw [hSout_verts, hSin_kt.ncard_eq]; omega
    obtain ⟨S₀', hS₀'_kt, hS₀'_verts⟩ :=
      isKTreeSubgraph_union_of_inter_singleton hSout_tree hSin_kt.isTree hinter_eq hsum_card
    have hS₀'_sub : S₀'.verts ⊆ S₀.verts ∪ U := by
      rw [hS₀'_verts, hSout_verts]
      rintro x (hx | hx) <;> [exact Or.inl hx.1; exact Or.inr (hSin_sub hx)]
    have hS₀'_disj_M₂' : ∀ S' ∈ M₂', Disjoint S₀'.verts S'.verts := by
      rintro _ ⟨S, rfl⟩
      rw [hf_tr_verts S, Set.disjoint_left]
      intro x hx0 hxS
      rcases hS₀'_sub hx0 with hxS₀ | hxU
      · exact (((isGenKMatching_def G₁ k M).mp hM).2 hS₀M1.1 S.2.1
          (fun h ↦ hdisjM.le_bot ⟨hS₀M1, h ▸ S.2⟩)).le_bot ⟨hxS₀, hxS⟩
      · exact S.2.2.le_bot ⟨hxS, hxU⟩
    have hS₀'_not_mem : S₀' ∉ M₂' := fun hmem ↦ by
      obtain ⟨x, hx⟩ := hS₀'_kt.nonempty
      exact (hS₀'_disj_M₂' S₀' hmem).le_bot ⟨hx, hx⟩
    let M' : Set G₂.Subgraph := insert S₀' M₂'
    have hM' : IsGenKMatching G₂ k M' := by
      rw [isGenKMatching_def]
      refine ⟨fun S hS ↦ (Set.mem_insert_iff.mp hS).elim
        (fun h ↦ h ▸ hS₀'_kt) (hM2'_kt S), ?_⟩
      intro S₁ h₁ S₂ h₂ hne
      rcases Set.mem_insert_iff.mp h₁ with rfl | h₁' <;>
        rcases Set.mem_insert_iff.mp h₂ with rfl | h₂'
      · exact (hne rfl).elim
      · exact hS₀'_disj_M₂' S₂ h₂'
      · exact (hS₀'_disj_M₂' S₁ h₁').symm
      · exact hM2'_pw h₁' h₂' hne
    have hM'_card : M'.ncard = M₂'.ncard + 1 :=
      Set.ncard_insert_of_notMem hS₀'_not_mem hM2'fin
    have hM_card : M.ncard = M₂.ncard + 1 := by
      rw [← hunion, Set.ncard_union_eq hdisjM hM1fin hM2fin, hM1_eq, Set.ncard_singleton,
        Nat.add_comm]
    calc genKMatchingNum G₁ k = M'.ncard := by rw [← hMcard, hM_card, ← hM2'_card, hM'_card]
      _ ≤ genKMatchingNum G₂ k := hM'.ncard_le_genKMatchingNum hk (hM2'fin.insert S₀')
  · rw [Set.not_nonempty_iff_eq_empty] at hM1_ne
    have hM_eq : M = M₂ := by rw [← hunion, hM1_ne, Set.empty_union]
    have hM2' : IsGenKMatching G₂ k M₂' :=
      (isGenKMatching_def _ _ _).mpr ⟨hM2'_kt, hM2'_pw⟩
    calc genKMatchingNum G₁ k = M₂'.ncard := by rw [← hMcard, hM_eq, hM2'_card]
      _ ≤ genKMatchingNum G₂ k := hM2'.ncard_le_genKMatchingNum hk hM2'fin

private lemma genKVertexCoverNum_le_of_small_region {V : Type*} [Finite V]
    {G₁ G₂ : SimpleGraph V} {B U : Set V} {r : V} {k : ℕ}
    (hk : 1 ≤ k) (hBU : B ⊆ U) (hrU : r ∈ U) (hUcard : U.ncard ≤ k)
    (hUconn₁ : (G₁.induce U).Connected) (hUconn₂ : (G₂.induce U).Connected)
    (hAdj : ∀ u ∉ B, ∀ v, G₁.Adj u v ↔ G₂.Adj u v)
    (hUiso : ∀ u ∈ U \ {r}, ∀ v ∉ U, ¬ G₁.Adj u v) :
    genKVertexCoverNum G₁ k ≤ genKVertexCoverNum G₂ k := by
  obtain ⟨X, hXfin, hX, hXcard⟩ := exists_isGenKVertexCover_ncard_eq G₂ k
  by_cases hhit : (X ∩ U).Nonempty
  · let X' : Set V := insert r (X \ U)
    have hX'cov : IsGenKVertexCover G₁ k X' := by
      rw [isGenKVertexCover_def]
      intro S hS
      by_cases hSU : (S.verts ∩ U).Nonempty
      · exact ⟨r, Set.mem_insert r _,
          mem_of_isKTreeSubgraph_inter_nonempty hrU hUcard hUiso hS hSU⟩
      · rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hSU
        obtain ⟨S', hS', hS'verts⟩ := transfer_isKTreeSubgraph_disjoint hBU hAdj S hS hSU
        obtain ⟨x, hxX, hxS'⟩ := (isGenKVertexCover_def G₂ k X).mp hX S' hS'
        have hxS : x ∈ S.verts := hS'verts ▸ hxS'
        exact ⟨x, Set.mem_insert_of_mem r
          ⟨hxX, fun hxU ↦ hSU.le_bot ⟨hxS, hxU⟩⟩, hxS⟩
    have hsum : (X ∩ U).ncard + (X \ U).ncard = X.ncard := by
      rw [← Set.ncard_union_eq (Set.disjoint_left.mpr fun _ (h1 : _ ∈ X ∩ U)
        (h2 : _ ∈ X \ U) ↦ h2.2 h1.2) (hXfin.inter_of_left _)
        (hXfin.subset Set.sdiff_subset), Set.inter_union_sdiff]
    have h1 : 1 ≤ (X ∩ U).ncard := (Set.ncard_pos (hXfin.inter_of_left _)).mpr hhit
    have hX'card : X'.ncard ≤ X.ncard := by
      have hi : X'.ncard ≤ (X \ U).ncard + 1 := Set.ncard_insert_le r (X \ U)
      omega
    calc genKVertexCoverNum G₁ k ≤ X'.ncard :=
          genKVertexCoverNum_le_ncard ((hXfin.subset Set.sdiff_subset).insert r) hX'cov
      _ ≤ genKVertexCoverNum G₂ k := by omega
  · rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hhit
    have hUX : U ⊆ Xᶜ := fun u hu huX ↦ hhit.le_bot ⟨huX, hu⟩
    have hreach_iff : ∀ a b : ↥Xᶜ,
        (G₁.induce Xᶜ).Reachable a b ↔ (G₂.induce Xᶜ).Reachable a b := by
      have hfwd : ∀ (Ga Gb : SimpleGraph V),
          (Gb.induce U).Connected → (∀ u ∉ B, ∀ v, Ga.Adj u v ↔ Gb.Adj u v) →
          ∀ a b : ↥Xᶜ, (Ga.induce Xᶜ).Reachable a b →
            (Gb.induce Xᶜ).Reachable a b := by
        intro Ga Gb hUb hA a b ⟨p⟩
        induction p with
        | nil => exact Reachable.refl _
        | @cons x y z hxy _ ih =>
          refine Reachable.trans ?_ ih
          by_cases hxB : x.1 ∈ B
          · by_cases hyB : y.1 ∈ B
            · obtain ⟨q⟩ := hUb.preconnected ⟨x.1, hBU hxB⟩ ⟨y.1, hBU hyB⟩
              let f : Gb.induce U →g Gb.induce Xᶜ :=
                { toFun := fun w ↦ ⟨w.1, hUX w.2⟩, map_rel' := fun h ↦ h }
              exact ⟨q.map f⟩
            · exact Reachable.symm (Adj.reachable (G := Gb.induce Xᶜ)
                ((hA y.1 hyB x.1).mp hxy.symm))
          · exact Adj.reachable (G := Gb.induce Xᶜ) ((hA x.1 hxB y.1).mp hxy)
      exact fun a b ↦ ⟨hfwd G₁ G₂ hUconn₂ hAdj a b,
        hfwd G₂ G₁ hUconn₁ (fun u hu v ↦ (hAdj u hu v).symm) a b⟩
    have hcov₁ : IsGenKVertexCover G₁ k X := by
      rw [isGenKVertexCover_iff_forall_component_ncard_lt G₁ hk]
      intro C₁
      obtain ⟨v₀, hv₀⟩ := C₁.nonempty_supp
      let C₂ := (G₂.induce Xᶜ).connectedComponentMk v₀
      have hsupp : C₁.supp = C₂.supp := by
        ext w
        rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.mem_supp_iff,
          ← (C₁.mem_supp_iff v₀).mp hv₀, ConnectedComponent.eq,
          ConnectedComponent.eq, hreach_iff]
      rw [hsupp]
      exact (isGenKVertexCover_iff_forall_component_ncard_lt G₂ hk X).mp hX C₂
    calc genKVertexCoverNum G₁ k ≤ X.ncard := genKVertexCoverNum_le_ncard hXfin hcov₁
      _ = genKVertexCoverNum G₂ k := hXcard

private lemma walk_isPath_subset_block {V : Type*} [Finite V] {G : SimpleGraph V}
    {B : Set V} (hB : G.IsBlock B) {u v : V} (p : G.Walk u v) (hp : p.IsPath)
    (huB : u ∈ B) (hvB : v ∈ B) : ∀ w ∈ p.support, w ∈ B := by
  induction p with
  | nil =>
    intro w hw
    rw [Walk.support_nil, List.mem_singleton] at hw
    exact hw ▸ huB
  | @cons a b c hab q ih =>
    intro w hw
    rw [Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hwq
    · exact huB
    · have hq : q.IsPath := hp.of_cons
      by_cases hbB : b ∈ B
      · exact ih hq hbB hvB w hwq
      · exfalso
        have hsub_att : b ∈ attachmentSet G B a := by
          rw [mem_attachmentSet_iff]
          refine ⟨(mem_componentOfBlock_iff).mpr ⟨a, huB, hab.reachable⟩, hab.ne',
            fun b' hb' _ r ↦ ?_⟩
          obtain ⟨C, hC, habC⟩ := hab.exists_isBlock_superset_pair
          have haC : a ∈ C := habC (Set.mem_insert a {b})
          have hbC : b ∈ C := habC (Set.mem_insert_of_mem a (Set.mem_singleton b))
          have hCB : C ≠ B := fun h ↦ hbB (h ▸ hbC)
          exact hB.mem_support_of_ne hC hCB.symm huB haC hb' hbC r
        have ha_mem : a ∈ q.reverse.support :=
          (mem_attachmentSet_iff.mp hsub_att).2.2 c hvB (fun h ↦ by
            have hc_supp : c ∈ q.support := Walk.end_mem_support q
            have hdup := hp.support_nodup
            rw [Walk.support_cons, List.nodup_cons] at hdup
            exact hdup.1 (h ▸ hc_supp)) q.reverse
        rw [Walk.support_reverse, List.mem_reverse] at ha_mem
        have hdup := hp.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hdup
        exact hdup.1 ha_mem

private lemma exists_adj_not_spanning_tree {V : Type*} [Finite V] {G : SimpleGraph V}
    {B : Set V} (hB : IsNontrivialBlock G B) {T_B : SimpleGraph B}
    (hTB_le : T_B ≤ G.induce B) (hTB_tree : T_B.IsTree) :
    ∃ u v : B, (G.induce B).Adj u v ∧ ¬ T_B.Adj u v := by
  by_contra hnot
  push Not at hnot
  have heq : T_B = G.induce B := le_antisymm hTB_le fun u v huv ↦ hnot u v huv
  classical
  have := hB.finite.fintype
  have hcard2 : 2 ≤ Fintype.card B := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    have := hB.three_le_ncard
    omega
  have : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v, _, _, hdv, _⟩ := hTB_tree.exists_ne_and_degree_eq_one
  have hv_pos : (T_B.neighborFinset v).card = 1 := by rwa [T_B.card_neighborFinset_eq_degree]
  obtain ⟨u, hu_mem⟩ := Finset.card_eq_one.mp hv_pos
  have hconn := hB.connected_compl_singleton u
  have hcard_sdiff : 2 ≤ (B \ {u.1}).ncard := by
    have := Set.ncard_sdiff_singleton_add_one u.2 hB.finite
    have := hB.three_le_ncard; omega
  have hv_in : v.1 ∈ B \ {u.1} := ⟨v.2, fun hvu ↦ T_B.ne_of_adj
    ((T_B.mem_neighborFinset v u).mp (hu_mem ▸ Finset.mem_singleton_self u))
    (Subtype.ext hvu)⟩
  have hex_w : ∃ w ∈ B \ {u.1}, w ≠ v.1 := by
    by_contra hw; push Not at hw
    have hle := Set.ncard_le_ncard (fun w hwB ↦ Set.mem_singleton_iff.mpr (hw w hwB))
      (Set.toFinite _)
    rw [Set.ncard_singleton] at hle; omega
  obtain ⟨w, hw_in, hwv⟩ := hex_w
  obtain ⟨p⟩ := hconn.preconnected ⟨v.1, hv_in⟩ ⟨w, hw_in⟩
  cases p with
  | nil => exact hwv rfl
  | @cons _ z _ hvz _ =>
    have hz_mem : ⟨z.1, z.2.1⟩ ∈ T_B.neighborFinset v :=
      (T_B.mem_neighborFinset _ _).mpr (heq ▸ hvz)
    rw [hu_mem, Finset.mem_singleton] at hz_mem
    exact z.2.2 (congrArg Subtype.val hz_mem)

private lemma lift_walk_notMem {V : Type*} {G G' : SimpleGraph V} {B : Set V}
    (hAdj : ∀ u ∉ B, ∀ v, G'.Adj u v ↔ G.Adj u v)
    {a b : V} (p : G.Walk a b) (hp : ∀ z ∈ p.support, z ∉ B) :
    ∃ p' : G'.Walk a b, p'.support = p.support := by
  induction p with
  | nil => exact ⟨.nil, rfl⟩
  | @cons x y z hxy q ih =>
    have hxB : x ∉ B := hp x (by simp)
    obtain ⟨q', hq'⟩ := ih (fun w hw ↦ hp w (by simp [hw]))
    exact ⟨.cons ((hAdj x hxB y).mpr hxy) q', by simp [hq']⟩

private lemma exists_walk_avoid_outside {V : Type*} {G G' : SimpleGraph V} {B : Set V}
    {T_B : SimpleGraph B} (hTB_tree : T_B.IsTree)
    (hTB_map : ∀ u v : B, T_B.Adj u v → G'.Adj u.1 v.1)
    (hAdj : ∀ u ∉ B, ∀ v, G'.Adj u v ↔ G.Adj u v)
    {x : V} (hxB : x ∉ B) {a b : V} (p : G.Walk a b) (hxp : x ∉ p.support) :
    ∃ p' : G'.Walk a b, x ∉ p'.support := by
  induction p with
  | nil => exact ⟨.nil, by simpa using hxp⟩
  | @cons u y z huy q ih =>
    obtain ⟨q', hq'⟩ := ih (fun hx ↦ hxp (by simp [hx]))
    have hxu : x ≠ u := fun h ↦ hxp (by simp [h])
    by_cases huB : u ∈ B
    · by_cases hyB : y ∈ B
      · obtain ⟨r_w⟩ := hTB_tree.connected ⟨u, huB⟩ ⟨y, hyB⟩
        let r' : G'.Walk u y := r_w.map ⟨Subtype.val, fun {a b} h ↦ hTB_map a b h⟩
        have hxr : x ∉ r'.support := fun hmem ↦ by
          rw [Walk.support_map, List.mem_map] at hmem
          obtain ⟨w, _, rfl⟩ := hmem; exact hxB w.2
        exact ⟨r'.append q', fun hmem ↦ by
          rw [Walk.mem_support_append_iff] at hmem; exact hmem.elim hxr hq'⟩
      · exact ⟨.cons ((hAdj y hyB u).mpr huy.symm).symm q', by simp [hxu, hq']⟩
    · exact ⟨.cons ((hAdj u huB y).mpr huy) q', by simp [hxu, hq']⟩

/-- **Case (ii) reduction**: Replacing a nontrivial block `B` of order `< k` satisfying the
small-region condition in a connected graph `G ∈ \mathcal{H}_k` by a spanning tree `T_B` yields
a connected graph `G'` with strictly fewer edges, the same $\nu_k$ and $\tau_k$, and
`InClassH G' k`. -/
theorem small_region_spanning_tree_reduction {V : Type*} [Finite V] {G : SimpleGraph V}
    {B : Set V} {k : ℕ} (hk : 3 ≤ k) (hG : G.Connected) (hB : IsNontrivialBlock G B)
    (_hBk : B.ncard < k) (hH : InClassH G k) {r : V} (hrB : r ∈ B)
    (hU_card : (B ∪ ⋃ x ∈ cutVerticesIn G B \ {r}, attachmentSet G B x).ncard ≤ k)
    (hU_conn :
      (G.induce (B ∪ ⋃ x ∈ cutVerticesIn G B \ {r}, attachmentSet G B x)).Connected)
    (hU_iso : ∀ u ∈ (B ∪ ⋃ x ∈ cutVerticesIn G B \ {r}, attachmentSet G B x) \ {r},
      ∀ v ∉ (B ∪ ⋃ x ∈ cutVerticesIn G B \ {r}, attachmentSet G B x), ¬ G.Adj u v) :
    ∃ G' : SimpleGraph V, G'.Connected ∧ G'.edgeSet.ncard < G.edgeSet.ncard ∧
      genKMatchingNum G' k = genKMatchingNum G k ∧
      genKVertexCoverNum G' k = genKVertexCoverNum G k ∧
      InClassH G' k := by
  classical
  have hk1 : 1 ≤ k := by omega
  obtain ⟨T_B, hTB_le, hTB_tree⟩ := hB.isBlock.connected.exists_isTree_le
  let G' : SimpleGraph V :=
    { Adj := fun u v ↦
        if hu : u ∈ B then if hv : v ∈ B then T_B.Adj ⟨u, hu⟩ ⟨v, hv⟩ else G.Adj u v
        else G.Adj u v
      symm := ⟨fun u v h ↦ by
        split_ifs at h ⊢ with hu hv hv <;> [exact T_B.adj_symm h; exact G.adj_symm h;
          exact G.adj_symm h; exact G.adj_symm h]⟩
      loopless := ⟨fun u h ↦ by
        split_ifs at h with hu <;>
          [exact T_B.loopless.irrefl ⟨u, hu⟩ h; exact G.loopless.irrefl u h]⟩ }
  have hG'_le : G' ≤ G := fun u v h ↦ by
    dsimp only [G'] at h; split_ifs at h <;> [exact hTB_le h; exact h; exact h]
  have hTB_map : ∀ u v : B, T_B.Adj u v → G'.Adj u.1 v.1 := fun u v h ↦ by
    dsimp only [G']; split_ifs with h1 h2 <;> [exact h; exact (h2 v.2).elim; exact (h1 u.2).elim]
  have hAdj_out : ∀ u ∉ B, ∀ v, G'.Adj u v ↔ G.Adj u v := fun u hu v ↦ by
    dsimp only [G']; split_ifs; rfl
  have hAdj_out' : ∀ u ∉ B, ∀ v, G.Adj u v ↔ G'.Adj u v :=
    fun u hu v ↦ (hAdj_out u hu v).symm
  let U : Set V := B ∪ ⋃ x ∈ cutVerticesIn G B \ {r}, attachmentSet G B x
  have hBU : B ⊆ U := Set.subset_union_left
  have hrU : r ∈ U := hBU hrB
  have hU_conn' : (G'.induce U).Connected := by
    rw [connected_iff]
    refine ⟨?_, ⟨⟨r, hrU⟩⟩⟩
    suffices hstep : ∀ a b : U, (G.induce U).Adj a b → (G'.induce U).Reachable a b by
      intro a b; obtain ⟨p⟩ := hU_conn.preconnected a b
      induction p with | nil => exact Reachable.refl _ | @cons x y _ hxy _ ih =>
        exact (hstep x y hxy).trans ih
    intro a b hab
    by_cases haB : a.1 ∈ B
    · by_cases hbB : b.1 ∈ B
      · obtain ⟨q⟩ := hTB_tree.connected ⟨a.1, haB⟩ ⟨b.1, hbB⟩
        let f : T_B →g G'.induce U :=
          ⟨fun x ↦ ⟨x.1, hBU x.2⟩, fun {x y} hxy ↦ hTB_map x y hxy⟩
        exact ⟨(q.map f).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩
      · exact Reachable.symm (Adj.reachable (G := G'.induce U)
          ((hAdj_out b.1 hbB a.1).mpr hab.symm))
    · exact Adj.reachable (G := G'.induce U) ((hAdj_out a.1 haB b.1).mpr hab)
  have hUiso' : ∀ u ∈ U \ {r}, ∀ v ∉ U, ¬ G'.Adj u v :=
    fun u hu v hv hadj ↦ hU_iso u hu v hv (hG'_le hadj)
  have hG'_conn : G'.Connected := by
    rw [connected_iff]
    refine ⟨?_, hG.nonempty⟩
    suffices hstep : ∀ a b : V, G.Adj a b → G'.Reachable a b by
      intro a b; obtain ⟨p⟩ := hG.preconnected a b
      induction p with | nil => exact Reachable.refl _ | @cons x y _ hxy _ ih =>
        exact (hstep x y hxy).trans ih
    intro a b hab
    by_cases haB : a ∈ B
    · by_cases hbB : b ∈ B
      · obtain ⟨q⟩ := hTB_tree.connected ⟨a, haB⟩ ⟨b, hbB⟩
        exact ⟨q.map ⟨Subtype.val, fun {x y} hxy ↦ hTB_map x y hxy⟩⟩
      · exact ((hAdj_out b hbB a).mpr hab.symm).symm.reachable
    · exact ((hAdj_out a haB b).mpr hab).reachable
  have hG'_edge_lt : G'.edgeSet.ncard < G.edgeSet.ncard := by
    obtain ⟨u, v, huvG, huvTB⟩ := exists_adj_not_spanning_tree hB hTB_le hTB_tree
    have hnotG' : s(u.1, v.1) ∉ G'.edgeSet := fun h ↦ by
      change G'.Adj u.1 v.1 at h; dsimp only [G'] at h
      split_ifs at h with h1 h2 <;> [exact huvTB h; exact h2 v.2; exact h1 u.2]
    exact Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr
      ⟨edgeSet_mono hG'_le, fun h ↦ hnotG' (h ▸ huvG)⟩) (Set.toFinite _)
  have hnu_eq : genKMatchingNum G' k = genKMatchingNum G k := le_antisymm
    (genKMatchingNum_le_of_small_region hk1 hBU hrU hU_card hU_conn hAdj_out hUiso')
    (genKMatchingNum_le_of_small_region hk1 hBU hrU hU_card hU_conn' hAdj_out' hU_iso)
  have htau_eq : genKVertexCoverNum G' k = genKVertexCoverNum G k := le_antisymm
    (genKVertexCoverNum_le_of_small_region hk1 hBU hrU hU_card hU_conn' hU_conn hAdj_out hUiso')
    (genKVertexCoverNum_le_of_small_region hk1 hBU hrU hU_card hU_conn hU_conn' hAdj_out' hU_iso)
  have hTB_bridge : ∀ {x y : V} (hx : x ∈ B) (hy : y ∈ B),
      T_B.Adj ⟨x, hx⟩ ⟨y, hy⟩ → G'.IsBridge s(x, y) := by
    intro x y hx hy hxy
    rw [SimpleGraph.isBridge_iff]
    intro hreach
    obtain ⟨p, hp⟩ := hreach.exists_isPath
    let inclDel : G'.deleteEdges {s(x, y)} →g G := Hom.ofLE (fun _ _ h ↦ hG'_le h.1)
    have hpG : (p.map inclDel).IsPath := hp.map (fun _ _ h ↦ h)
    have hp_sub : ∀ w ∈ p.support, w ∈ B := fun w hw ↦
      walk_isPath_subset_block hB.isBlock _ hpG hx hy w
        (by rw [Walk.support_map, List.mem_map]; exact ⟨w, hw, rfl⟩)
    let f : (G'.deleteEdges {s(x, y)}).induce B →g
        T_B.deleteEdges {s(⟨x, hx⟩, ⟨y, hy⟩)} :=
      { toFun := fun w ↦ ⟨w.1, w.2⟩
        map_rel' := by
          rintro a b ⟨hab, hne⟩
          refine ⟨?_, ?_⟩
          · dsimp only [G'] at hab
            split_ifs at hab with h1 h2
            · exact hab
            · exact (h2 b.2).elim
            · exact (h1 a.2).elim
          · intro hfrom
            apply hne
            rw [SimpleGraph.fromEdgeSet_adj] at hfrom ⊢
            refine ⟨?_, fun h ↦ hfrom.2 (Subtype.ext h)⟩
            have h1 := congrArg (Sym2.map Subtype.val) hfrom.1
            simpa using h1 }
    have hp_ind : ((G'.deleteEdges {s(x, y)}).induce B).Reachable ⟨x, hx⟩ ⟨y, hy⟩ :=
      ⟨p.induce B hp_sub⟩
    obtain ⟨q, hq_path⟩ := (hp_ind.map f).exists_isPath
    let inclTB : T_B.deleteEdges {s(⟨x, hx⟩, ⟨y, hy⟩)} →g T_B :=
      Hom.ofLE (fun _ _ h ↦ h.1)
    have hq_TB : (q.map inclTB).IsPath := hq_path.map (fun _ _ h ↦ h)
    have h1_path : ((Walk.cons hxy (Walk.nil : T_B.Walk ⟨y, hy⟩ ⟨y, hy⟩)).copy
        (rfl : (⟨x, hx⟩ : B) = inclTB (f ⟨x, hx⟩))
        (rfl : (⟨y, hy⟩ : B) = inclTB (f ⟨y, hy⟩))).IsPath := by
      rw [Walk.isPath_copy]
      simp [Walk.isPath_def, T_B.ne_of_adj hxy]
    have huniq := (hTB_tree.existsUnique_path _ _).unique hq_TB h1_path
    have hmem_edge : s(⟨x, hx⟩, ⟨y, hy⟩) ∈ (q.map inclTB).edges := by
      rw [huniq, Walk.edges_copy]
      simp
    rw [Walk.edges_map, List.mem_map] at hmem_edge
    obtain ⟨e, he, heq⟩ := hmem_edge
    induction e with | h u v =>
    have huv := Walk.adj_of_mem_edges _ he
    change s(u, v) = s(⟨x, hx⟩, ⟨y, hy⟩) at heq
    exact huv.2 (by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨heq, T_B.ne_of_adj huv.1⟩)
  have hD_inter : ∀ D : Set V, IsNontrivialBlock G' D → (D ∩ B).Subsingleton := by
    intro D hD u hu v hv
    by_contra huv
    obtain ⟨p₀⟩ := hD.isBlock.connected.preconnected ⟨u, hu.1⟩ ⟨v, hv.1⟩
    let q₀ := p₀.bypass
    have hq₀ : q₀.IsPath := p₀.bypass_isPath
    let inclD : G'.induce D →g G := (Hom.ofLE hG'_le).comp (Embedding.induce D).toHom
    have hq_path : (q₀.map inclD).IsPath := hq₀.map Subtype.coe_injective
    have hq_mem : ∀ w ∈ q₀.support, w.1 ∈ B := fun w hw ↦
      walk_isPath_subset_block hB.isBlock _ hq_path hu.2 hv.2 w.1
        (by rw [Walk.support_map, List.mem_map]; exact ⟨w, hw, rfl⟩)
    revert hq_mem
    cases q₀ with
    | nil => exact fun _ ↦ huv rfl
    | @cons _ w _ hdw q₁ =>
      intro hq_mem
      have hwB : w.1 ∈ B := hq_mem w (List.mem_cons_of_mem _ q₁.start_mem_support)
      have hadj_uw : G'.Adj u w.1 := hdw
      have hadj_TB : T_B.Adj ⟨u, hu.2⟩ ⟨w.1, hwB⟩ := by
        dsimp only [G'] at hadj_uw
        split_ifs at hadj_uw with h1
        · exact hadj_uw
        · exact (h1 hu.2).elim
      have hbr : G'.IsBridge s(u, w.1) := hTB_bridge hu.2 hwB hadj_TB
      have hpair : G'.IsBlock ({u, w.1} : Set V) := hbr.isBlock_pair hadj_uw
      have hDeq : D = {u, w.1} :=
        hD.isBlock.eq_of_adj_mem hpair hadj_uw hu.1 w.2
          (Set.mem_insert u {w.1}) (Set.mem_insert_of_mem u (Set.mem_singleton w.1))
      have hDle2 : D.ncard ≤ 2 := by
        rw [hDeq]
        exact (Set.ncard_insert_le u {w.1}).trans (by simp)
      have h3 := hD.three_le_ncard
      omega
  have hD_induce : ∀ {S : Set V}, (S ∩ B).Subsingleton →
      ∀ u ∈ S, ∀ v ∈ S, G'.Adj u v ↔ G.Adj u v := by
    intro S hS u hu v hv
    by_cases huv : u = v
    · subst huv
      simp
    · by_cases huB : u ∈ B
      · have hvB : v ∉ B := fun hvB ↦ huv (hS ⟨hu, huB⟩ ⟨hv, hvB⟩)
        rw [G'.adj_comm, G.adj_comm]
        exact hAdj_out v hvB u
      · exact hAdj_out u huB v
  have hnocut_iso : ∀ {S : Set V} (eS : G'.induce S ≃g G.induce S),
      (∀ v, ¬ (G'.induce S).IsCutVertex v) ↔ (∀ v, ¬ (G.induce S).IsCutVertex v) := by
    intro S eS
    have hfwd : ∀ {G₁ G₂ : SimpleGraph ↥S} (e : G₁ ≃g G₂),
        (∀ v, ¬ G₁.IsCutVertex v) → (∀ v, ¬ G₂.IsCutVertex v) := by
      intro G₁ G₂ e hno v hv
      apply hno (e.symm v)
      rw [isCutVertex_iff_exists_forall_walk_mem_support] at hv ⊢
      obtain ⟨a, b, ha, hb, ⟨p⟩, hall⟩ := hv
      refine ⟨e.symm a, e.symm b, fun h ↦ ha (e.symm.injective h),
        fun h ↦ hb (e.symm.injective h), ⟨p.map e.symm.toHom⟩, fun q ↦ ?_⟩
      have hq := hall ((q.map e.toHom).copy (e.apply_symm_apply a) (e.apply_symm_apply b))
      rw [Walk.support_copy, Walk.support_map, List.mem_map] at hq
      obtain ⟨z, hz, hze⟩ := hq
      exact (e.symm_apply_eq.mpr hze.symm) ▸ hz
    exact ⟨hfwd eS, hfwd eS.symm⟩
  have hInClassH' : InClassH G' k := by
    rw [inClassH_def]
    intro D hD
    have hDB_sub : (D ∩ B).Subsingleton := hD_inter D hD
    let eD : G'.induce D ≃g G.induce D :=
      { toEquiv := Equiv.refl D
        map_rel_iff' := fun {a b} ↦ (hD_induce hDB_sub a.1 a.2 b.1 b.2).symm }
    have hD_conn_G : (G.induce D).Connected := eD.connected_iff.mp hD.isBlock.connected
    have hD_nocut_G : ∀ v, ¬ (G.induce D).IsCutVertex v :=
      (hnocut_iso eD).mp hD.isBlock.not_isCutVertex
    obtain ⟨C, hC, hDC⟩ := exists_isBlock_superset hD_conn_G hD_nocut_G
    have hCB : C ≠ B := by
      intro hCB
      rw [hCB] at hDC
      have hsub : D ⊆ D ∩ B := fun x hx ↦ ⟨hx, hDC hx⟩
      have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
        (subsingleton_ncard_le_one hDB_sub)
      have h3 := hD.three_le_ncard
      omega
    have hCB_sub : (C ∩ B).Subsingleton := hC.inter_subsingleton hB.isBlock hCB
    let eC : G'.induce C ≃g G.induce C :=
      { toEquiv := Equiv.refl C
        map_rel_iff' := fun {a b} ↦ (hD_induce hCB_sub a.1 a.2 b.1 b.2).symm }
    have hC_conn_G' : (G'.induce C).Connected := eC.connected_iff.mpr hC.connected
    have hC_nocut_G' : ∀ v, ¬ (G'.induce C).IsCutVertex v :=
      (hnocut_iso eC).mpr hC.not_isCutVertex
    have hDeqC : D = C := hD.isBlock.eq_of_subset hC_conn_G' hC_nocut_G' hDC
    have hDG : IsNontrivialBlock G D :=
      (isNontrivialBlock_def G D).mpr ⟨hDeqC ▸ hC, hD.three_le_ncard⟩
    have hDB_ne : D ≠ B := hDeqC ▸ hCB
    have hcut_eq : cutVerticesIn G' D = cutVerticesIn G D := by
      ext v
      simp only [mem_cutVerticesIn]
      refine and_congr_right fun hvD ↦ ?_
      constructor
      · intro hv_cut
        obtain ⟨C₁, C₂, hC₁, hC₂, h12, hvC₁, hvC₂⟩ :=
          isCutVertex_iff_exists_isBlock_ne.mp hv_cut
        obtain ⟨K, hK, hKD, hvK⟩ : ∃ K, G'.IsBlock K ∧ K ≠ D ∧ v ∈ K := by
          by_cases h1 : C₁ = D
          · exact ⟨C₂, hC₂, h1 ▸ h12.symm, hvC₂⟩
          · exact ⟨C₁, hC₁, h1, hvC₁⟩
        obtain ⟨w, hwK, hadj_vw⟩ := hK.exists_adj_of_ne hD.isBlock hKD hvK hvD
        have hwD : w ∉ D := fun hwD ↦
          hadj_vw.ne (hD.isBlock.inter_subsingleton hK hKD.symm ⟨hvD, hvK⟩ ⟨hwD, hwK⟩)
        exact (mem_cutVerticesIn.mp (mem_cutVerticesIn_of_adj_notMem hDG.isBlock hvD hwD
          (hG'_le hadj_vw))).2
      · intro hv_cut
        rw [isCutVertex_iff_exists_forall_walk_mem_support] at hv_cut ⊢
        obtain ⟨a, b, ha, hb, _, hall⟩ := hv_cut
        exact ⟨a, b, ha, hb, hG'_conn.preconnected a b,
          fun q ↦ by
            have hq := hall (q.map (Hom.ofLE hG'_le))
            simpa [Walk.support_map] using hq⟩
    have hatt_eq : ∀ x ∈ cutVerticesIn G D, attachmentSet G' D x = attachmentSet G D x := by
      intro x hx
      have hxD : x ∈ D := (mem_cutVerticesIn.mp hx).1
      ext v
      rw [mem_attachmentSet_iff, mem_attachmentSet_iff]
      have hvCD : v ∈ componentOfBlock G D := by
        rw [mem_componentOfBlock_iff]
        exact ⟨x, hxD, hG.preconnected x v⟩
      have hvCD' : v ∈ componentOfBlock G' D := by
        rw [mem_componentOfBlock_iff]
        exact ⟨x, hxD, hG'_conn.preconnected x v⟩
      simp only [hvCD, hvCD', true_and]
      refine and_congr_right fun _ ↦ ?_
      constructor
      · intro hall b hbD hbx p
        by_contra hxp
        by_cases hxB : x ∈ B
        · have hp_out : ∀ z ∈ p.support, z ∉ B := by
            intro z hz hzB
            have hx_take := hDG.isBlock.mem_support_of_ne hB.isBlock hDB_ne hxD hxB hbD hzB
              (p.takeUntil z hz)
            exact hxp (Walk.support_takeUntil_subset_support _ _ hx_take)
          obtain ⟨p', hp'⟩ := lift_walk_notMem hAdj_out p hp_out
          exact hxp (hp' ▸ hall b hbD hbx p')
        · obtain ⟨p', hp'⟩ := exists_walk_avoid_outside hTB_tree hTB_map hAdj_out hxB p hxp
          exact hp' (hall b hbD hbx p')
      · intro hall b hbD hbx p
        have hq := hall b hbD hbx (p.map (Hom.ofLE hG'_le))
        simpa [Walk.support_map] using hq
    rcases (inClassH_def G k).mp hH D hDG with
      ⟨hEnd, hDk⟩ | ⟨hDk, hcm, hsmall⟩ | ⟨K, hsubK, hKcut⟩
    · left
      refine ⟨(isEndblock_def G' D).mpr ⟨hD.isBlock, ?_⟩, hDk⟩
      rw [hcut_eq]
      exact hEnd.ncard_cutVerticesIn_le_one
    · right; left
      refine ⟨hDk, hcut_eq ▸ hcm, fun hm2 ↦ ?_⟩
      rw [hcut_eq] at hm2
      obtain ⟨j, hj, hlt⟩ := hsmall hm2
      refine ⟨j, hcut_eq ▸ hj, ?_⟩
      have hunion : (⋃ x ∈ cutVerticesIn G' D \ {j}, attachmentSet G' D x) =
          ⋃ x ∈ cutVerticesIn G D \ {j}, attachmentSet G D x := by
        rw [hcut_eq]
        ext w
        simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_singleton_iff, exists_prop]
        constructor
        · rintro ⟨x, ⟨hx, hxj⟩, hw⟩
          exact ⟨x, ⟨hx, hxj⟩, (hatt_eq x hx) ▸ hw⟩
        · rintro ⟨x, ⟨hx, hxj⟩, hw⟩
          exact ⟨x, ⟨hx, hxj⟩, (hatt_eq x hx).symm ▸ hw⟩
      rwa [hunion]
    · right; right
      rcases (isSub_def G D k K).mp hsubK with
        ⟨hk3, hVD, pieces, ep, att, hpsub, hpcard, hppath, hpdisj, hpunion, hplink, hpadj,
          hpnoV, hpnoP⟩
      refine ⟨K, (isSub_def G' D k K).mpr
        ⟨hk3, hVD, pieces, ep, att, hpsub, hpcard, ?_, hpdisj, hpunion, hplink, ?_, ?_, ?_⟩,
        hcut_eq ▸ hKcut⟩
      · intro e
        obtain ⟨φ, h1, h2, h0, hk2⟩ := hppath e
        let eP : G'.induce (pieces e) ≃g G.induce (pieces e) :=
          { toEquiv := Equiv.refl _
            map_rel_iff' := fun {a b} ↦
              (hD_induce hDB_sub a.1 (hpsub e a.2).1 b.1 (hpsub e b.2).1).symm }
        exact ⟨eP.trans φ, h1, h2, h0, hk2⟩
      · intro e w hw z hz
        rw [hD_induce hDB_sub w (hVD hw) z (hpsub e hz).1]
        exact hpadj e w hw z hz
      · intro u hu v hv
        rw [hD_induce hDB_sub u (hVD hu) v (hVD hv)]
        exact hpnoV u hu v hv
      · intro e₁ e₂ hne z₁ hz₁ z₂ hz₂
        rw [hD_induce hDB_sub z₁ (hpsub e₁ hz₁).1 z₂ (hpsub e₂ hz₂).1]
        exact hpnoP e₁ e₂ hne z₁ hz₁ z₂ hz₂
  exact ⟨G', hG'_conn, hG'_edge_lt, hnu_eq, htau_eq, hInClassH'⟩

/-! ### Case (iii): $k$-subdivision block -/

private lemma isSub_connected {V : Type*} {G : SimpleGraph V} {B : Set V}
    {k : ℕ} {H : Graph V V} (hB : IsNontrivialBlock G B) (hsub : IsSub G B k H) :
    H.Connected := by
  classical
  rcases (isSub_def G B k H).mp hsub with
    ⟨_, hVB, pieces, ep, _, hpsub, _, _, hpdisj, hpunion, hplink, hpadj, hpnoV, hpnoP⟩
  have hVne : V(H).Nonempty := by
    by_contra hVempty
    rw [Set.not_nonempty_iff_eq_empty] at hVempty
    have hEempty : IsEmpty E(H) := ⟨fun e ↦ by
      have hl := (hplink e).left_mem; rw [hVempty] at hl; exact hl⟩
    have hB_empty : B = ∅ := by
      have heq : B \ V(H) = ∅ := by rw [← hpunion]; exact Set.iUnion_of_empty _
      rwa [hVempty, Set.sdiff_empty] at heq
    have h3 := hB.three_le_ncard
    rw [hB_empty, Set.ncard_empty] at h3
    omega
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨hVne, ?_⟩
  let φ : B → V := fun w ↦
    if hw : w.1 ∈ V(H) then w.1
    else (ep (Set.mem_iUnion.mp (by rw [hpunion]; exact ⟨w.2, hw⟩)).choose).1
  have hφ_VH : ∀ w (hw : w ∈ V(H)), φ ⟨w, hVB hw⟩ = w := fun w hw ↦ by
    dsimp only [φ]; split_ifs; rfl
  have hφ_piece : ∀ (e : E(H)) (w : V) (hw : w ∈ pieces e),
      φ ⟨w, (hpsub e hw).1⟩ = (ep e).1 := by
    intro e w hw
    have hw_not : w ∉ V(H) := (hpsub e hw).2
    dsimp only [φ]
    split_ifs
    have hmem : w ∈ ⋃ e', pieces e' := by rw [hpunion]; exact ⟨(hpsub e hw).1, hw_not⟩
    have hw' : w ∈ pieces (Set.mem_iUnion.mp hmem).choose :=
      (Set.mem_iUnion.mp hmem).choose_spec
    have hee' : (Set.mem_iUnion.mp hmem).choose = e := by
      by_contra hne
      exact (hpdisj hne).le_bot ⟨hw', hw⟩
    rw [hee']
  have hstep : ∀ a b : B, (G.induce B).Adj a b → H.Reachable (φ a) (φ b) := by
    intro a b habG
    by_cases ha : a.1 ∈ V(H) <;> by_cases hb : b.1 ∈ V(H)
    · exact (hpnoV a.1 ha b.1 hb habG).elim
    · obtain ⟨e, hbe⟩ := Set.mem_iUnion.mp (by rw [hpunion]; exact ⟨b.2, hb⟩)
      rw [hφ_VH a.1 ha, hφ_piece e b.1 hbe]
      rcases (hpadj e a.1 ha b.1 hbe).mp habG with ⟨ha_eq, _⟩ | ⟨ha_eq, _⟩
      · rw [ha_eq]; exact Graph.Reachable.refl (hplink e).left_mem
      · rw [ha_eq]; exact (hplink e).symm.reachable
    · obtain ⟨e, hae⟩ := Set.mem_iUnion.mp (by rw [hpunion]; exact ⟨a.2, ha⟩)
      rw [hφ_piece e a.1 hae, hφ_VH b.1 hb]
      rcases (hpadj e b.1 hb a.1 hae).mp habG.symm with ⟨hb_eq, _⟩ | ⟨hb_eq, _⟩
      · rw [hb_eq]; exact Graph.Reachable.refl (hplink e).left_mem
      · rw [hb_eq]; exact (hplink e).reachable
    · obtain ⟨ea, hae⟩ := Set.mem_iUnion.mp (by rw [hpunion]; exact ⟨a.2, ha⟩)
      obtain ⟨eb, hbe⟩ := Set.mem_iUnion.mp (by rw [hpunion]; exact ⟨b.2, hb⟩)
      have heab : ea = eb := by by_contra hne; exact hpnoP ea eb hne a.1 hae b.1 hbe habG
      rw [hφ_piece ea a.1 hae, hφ_piece eb b.1 hbe, heab]
      exact Graph.Reachable.refl (hplink eb).left_mem
  have hφ_mem : ∀ a : B, φ a ∈ V(H) := fun a ↦ by
    dsimp only [φ]
    split_ifs with h
    · exact h
    · exact (hplink _).left_mem
  have hwalk : ∀ a b : B, (G.induce B).Walk a b → H.Reachable (φ a) (φ b) := by
    intro a b p
    induction p with
    | @nil z => exact Graph.Reachable.refl (hφ_mem z)
    | @cons x y _ hxy _ ih => exact (hstep x y hxy).trans ih
  intro u v hu hv
  obtain ⟨p⟩ := hB.isBlock.connected.preconnected ⟨u, hVB hu⟩ ⟨v, hVB hv⟩
  have hr := hwalk ⟨u, hVB hu⟩ ⟨v, hVB hv⟩ p
  rwa [hφ_VH u hu, hφ_VH v hv] at hr

private lemma isSub_not_isForest {V : Type*} [Finite V] {G : SimpleGraph V} {B : Set V}
    {k : ℕ} {H : Graph V V} (hB : IsNontrivialBlock G B) (hsub : IsSub G B k H)
    (hHconn : H.Connected) : ¬ H.IsForest := by
  classical
  intro hHfor
  have hHtree : H.IsTree := (Graph.isTree_def H).mpr ⟨hHconn, hHfor⟩
  rcases (isSub_def G B k H).mp hsub with
    ⟨_, hVB, pieces, ep, att, hpsub, _, hppath, hpdisj, hpunion, hplink, hpadj, hpnoV, hpnoP⟩
  by_cases hV1 : V(H).ncard ≤ 1
  · have hE_isEmpty : IsEmpty E(H) := ⟨fun e ↦ by
      have hl := hplink e
      have heq : (ep e).1 = (ep e).2 :=
        (Set.ncard_le_one_iff_subsingleton.mp hV1) hl.left_mem hl.right_mem
      have hloop := hHtree.loopless
      exact @Graph.not_isLoopAt _ _ H hloop e.1 (ep e).2 (heq ▸ hl)⟩
    have hB_eq : B = V(H) := by
      have heq : B \ V(H) = ∅ := by rw [← hpunion]; exact Set.iUnion_of_empty _
      exact Set.Subset.antisymm (Set.sdiff_eq_empty.mp heq) hVB
    have h3 := hB.three_le_ncard
    rw [hB_eq] at h3
    omega
  · have hV2 : 2 ≤ V(H).ncard := by omega
    have hfinV : Finite V(H) := Set.toFinite _
    have hcard_eq := hHtree.ncard_vertexSet_eq_ncard_edgeSet_add_one
    have hE_pos : 0 < E(H).ncard := by omega
    obtain ⟨e₀_val, he₀_mem⟩ := (Set.ncard_pos (Set.toFinite _)).mp hE_pos
    let e₀ : E(H) := ⟨e₀_val, he₀_mem⟩
    obtain ⟨_, h1_att, _, _, _⟩ := hppath e₀
    let a₀ := (att e₀).1
    have ha₀_piece : a₀ ∈ pieces e₀ := h1_att
    have hconn_sdiff : (G.induce (B \ {a₀})).Connected :=
      hB.connected_compl_singleton ⟨a₀, (hpsub e₀ ha₀_piece).1⟩
    let H' := H.deleteEdges {e₀.1}
    let ψ : ↥(B \ {a₀}) → V := fun w ↦
      if hw : w.1 ∈ V(H) then w.1
      else
        let e := (Set.mem_iUnion.mp (by rw [hpunion]; exact ⟨w.2.1, hw⟩)).choose
        if e = e₀ then (ep e₀).2 else (ep e).1
    have hψ_VH : ∀ w (_hw : w ∈ V(H)), ∀ hw' : w ∈ B \ {a₀},
        ψ ⟨w, hw'⟩ = w := fun w hw _ ↦ by dsimp only [ψ]; split_ifs; rfl
    have hψ_piece : ∀ (e : E(H)) (w : V) (hw : w ∈ pieces e) (hw' : w ∈ B \ {a₀}),
        ψ ⟨w, hw'⟩ = if e = e₀ then (ep e₀).2 else (ep e).1 := by
      intro e w hw hw'
      have hw_not : w ∉ V(H) := (hpsub e hw).2
      simp only [ψ, hw_not, ↓reduceDIte]
      have hmem : w ∈ ⋃ e', pieces e' := by rw [hpunion]; exact ⟨hw'.1, hw_not⟩
      have hw_ch : w ∈ pieces (Set.mem_iUnion.mp hmem).choose :=
        (Set.mem_iUnion.mp hmem).choose_spec
      have hee' : (Set.mem_iUnion.mp hmem).choose = e := by
        by_contra hne
        exact (hpdisj hne).le_bot ⟨hw_ch, hw⟩
      rw [hee']
    have hψ_mem : ∀ w : ↥(B \ {a₀}), ψ w ∈ V(H') := by
      intro w
      change ψ w ∈ V(H)
      dsimp only [ψ]
      split_ifs with h1 h2
      · exact h1
      · exact (hplink e₀).right_mem
      · exact (hplink _).left_mem
    have hstep_vh : ∀ u v : ↥(B \ {a₀}), u.1 ∈ V(H) → v.1 ∉ V(H) →
        (G.induce (B \ {a₀})).Adj u v → H'.Reachable (ψ u) (ψ v) := by
      intro u v hu hv huvG
      obtain ⟨e, hve⟩ := Set.mem_iUnion.mp (by rw [hpunion]; exact ⟨v.2.1, hv⟩)
      rw [hψ_VH u.1 hu u.2, hψ_piece e v.1 hve v.2]
      by_cases he : e = e₀
      · subst he
        rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
        rcases (hpadj e₀ u.1 hu v.1 hve).mp huvG with ⟨hu_eq, hva⟩ | ⟨hu_eq, _⟩
        · exact (v.2.2 hva).elim
        · rw [hu_eq]; exact Graph.Reachable.refl (hplink e₀).right_mem
      · rw [ite_eq_right_iff.mpr (fun h ↦ (he h).elim)]
        have he_del : H'.IsLink e.1 (ep e).1 (ep e).2 := by
          rw [Graph.deleteEdges_isLink]
          exact ⟨hplink e, fun hmem ↦ he (Subtype.ext (Set.mem_singleton_iff.mp hmem))⟩
        rcases (hpadj e u.1 hu v.1 hve).mp huvG with ⟨hu_eq, _⟩ | ⟨hu_eq, _⟩
        · rw [hu_eq]; exact Graph.Reachable.refl he_del.left_mem
        · rw [hu_eq]; exact he_del.symm.reachable
    have hstep : ∀ u v : ↥(B \ {a₀}), (G.induce (B \ {a₀})).Adj u v →
        H'.Reachable (ψ u) (ψ v) := by
      intro u v huvG
      by_cases hu : u.1 ∈ V(H) <;> by_cases hv : v.1 ∈ V(H)
      · exact (hpnoV u.1 hu v.1 hv huvG).elim
      · exact hstep_vh u v hu hv huvG
      · exact (hstep_vh v u hv hu huvG.symm).symm
      · obtain ⟨eu, hue⟩ := Set.mem_iUnion.mp (by rw [hpunion]; exact ⟨u.2.1, hu⟩)
        obtain ⟨ev, hve⟩ := Set.mem_iUnion.mp (by rw [hpunion]; exact ⟨v.2.1, hv⟩)
        have heuv : eu = ev := by by_contra hne; exact hpnoP eu ev hne u.1 hue v.1 hve huvG
        rw [hψ_piece eu u.1 hue u.2, hψ_piece ev v.1 hve v.2, heuv]
        exact Graph.Reachable.refl (by rw [← hψ_piece ev v.1 hve v.2]; exact hψ_mem v)
    have hu1_mem : (ep e₀).1 ∈ B \ {a₀} := ⟨hVB (hplink e₀).left_mem,
      fun h ↦ (hpsub e₀ ha₀_piece).2 (h ▸ (hplink e₀).left_mem)⟩
    have hu2_mem : (ep e₀).2 ∈ B \ {a₀} := ⟨hVB (hplink e₀).right_mem,
      fun h ↦ (hpsub e₀ ha₀_piece).2 (h ▸ (hplink e₀).right_mem)⟩
    have hreach_end : H'.Reachable (ep e₀).1 (ep e₀).2 := by
      obtain ⟨p⟩ := hconn_sdiff.preconnected
        ⟨(ep e₀).1, hu1_mem⟩ ⟨(ep e₀).2, hu2_mem⟩
      have hwalk : ∀ a b : ↥(B \ {a₀}), (G.induce (B \ {a₀})).Walk a b →
          H'.Reachable (ψ a) (ψ b) := by
        intro a b q
        induction q with
        | @nil u => exact Graph.Reachable.refl (hψ_mem u)
        | @cons x y _ hxy _ ih => exact (hstep x y hxy).trans ih
      have hr := hwalk ⟨(ep e₀).1, hu1_mem⟩ ⟨(ep e₀).2, hu2_mem⟩ p
      rwa [hψ_VH _ (hplink e₀).left_mem hu1_mem,
        hψ_VH _ (hplink e₀).right_mem hu2_mem] at hr
    have hH'_conn : H'.Connected := by
      rw [Graph.connected_iff_forall_reachable]
      refine ⟨(hHconn.nonempty : V(H').Nonempty), fun {x y} hx hy ↦ ?_⟩
      obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp
        ((Graph.connected_iff_forall_reachable.mp hHconn).2 hx hy)
      suffices hwalk : ∀ {a b : V}, H.Walk a b → a ∈ V(H) → H'.Reachable a b from
        hwalk p hx
      intro a b q ha
      induction q with
      | nil => exact Graph.Reachable.refl ha
      | cons e hl _ ih =>
        refine Graph.Reachable.trans ?_ (ih hl.right_mem)
        by_cases he : e = e₀.1
        · subst he
          rcases (hplink e₀).eq_and_eq_or_eq_and_eq hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hreach_end
          · exact hreach_end.symm
        · exact Graph.IsLink.reachable (e := e) (by
            rw [Graph.deleteEdges_isLink]; exact ⟨hl, he⟩)
    exact hHtree.not_connected_deleteEdges he₀_mem hH'_conn

private lemma isSub_comp_genKMatchingNum_eq_zero {V : Type*} [Finite V] {G : SimpleGraph V}
    {B : Set V} {k : ℕ} {H : Graph V V} (hk : 3 ≤ k) (hB : IsNontrivialBlock G B)
    (hsub : IsSub G B k H) (hcut : ∀ x ∈ cutVerticesIn G B, x ∈ V(H)) :
    ∀ C : (G.induce (V(H))ᶜ).ConnectedComponent,
      (Subtype.val '' C.supp ∩ (B \ V(H))).Nonempty →
      genKMatchingNum ((G.induce (V(H))ᶜ).induce C.supp) k = 0 := by
  intro C ⟨z, ⟨z₀, hz₀, hzx⟩, hzB, hzVH⟩
  subst hzx
  rcases (isSub_def G B k H).mp hsub with
    ⟨_, _, pieces, _, _, hpsub, hpcard, _, _, hpunion, _, _, _, hpnoP⟩
  have hz_union : z₀.1 ∈ ⋃ e : E(H), pieces e := by rw [hpunion]; exact ⟨hzB, hzVH⟩
  obtain ⟨e, hze⟩ := Set.mem_iUnion.mp hz_union
  have hsub_pieces : Subtype.val '' C.supp ⊆ pieces e := by
    rintro w ⟨w₀, hw₀, rfl⟩
    have hreach : (G.induce (V(H))ᶜ).Reachable z₀ w₀ := by
      rw [← ConnectedComponent.eq]
      exact ((C.mem_supp_iff z₀).mp hz₀).trans ((C.mem_supp_iff w₀).mp hw₀).symm
    obtain ⟨p⟩ := hreach
    suffices h : ∀ {a b : ↥(V(H))ᶜ}, (G.induce (V(H))ᶜ).Walk a b →
        a.1 ∈ pieces e → b.1 ∈ pieces e from h p hze
    intro a b walk ha
    induction walk with
    | nil => exact ha
    | @cons x y _ hxy _ ih =>
      apply ih
      have hxB : x.1 ∈ B := (hpsub e ha).1
      have hyB : y.1 ∈ B := by
        by_contra hy_not
        exact x.2 (hcut x.1 (mem_cutVerticesIn_of_adj_notMem hB.isBlock hxB hy_not hxy))
      have hy_union : y.1 ∈ ⋃ e' : E(H), pieces e' := by rw [hpunion]; exact ⟨hyB, y.2⟩
      obtain ⟨e', hye'⟩ := Set.mem_iUnion.mp hy_union
      have hee' : e' = e := by
        by_contra hne; exact hpnoP e e' (Ne.symm hne) x.1 ha y.1 hye' hxy
      exact hee' ▸ hye'
  have hcard_lt : Nat.card ↥C.supp < k := by
    rw [Nat.card_coe_set_eq, ← Set.ncard_image_of_injective C.supp Subtype.coe_injective]
    have hle := Set.ncard_le_ncard hsub_pieces (hpcard e).1
    exact lt_of_le_of_lt (hle.trans_eq (hpcard e).2) (by omega)
  exact genKMatchingNum_eq_zero_of_card_lt
    ((G.induce (V(H))ᶜ).induce C.supp) (by omega) hcard_lt

/-- **Case (iii) reduction**: Applying Lemma 2.1 to a nontrivial $k$-subdivision
block $B = \mathrm{Sub}_k(H)$ containing all cut-vertices of $G$ in $B$. -/
theorem subdivision_block_reduction {V : Type*} [Finite V] {G : SimpleGraph V} {B : Set V}
    {k : ℕ} {H : Graph V V} (hk : 3 ≤ k) (_hG : G.Connected) (hB : IsNontrivialBlock G B)
    (hsub : IsSub G B k H) (hcut : ∀ x ∈ cutVerticesIn G B, x ∈ V(H)) :
    genKMatchingNum G k = genKMatchingNum (G.induce (V(H))ᶜ) k + V(H).ncard ∧
    genKVertexCoverNum G k = genKVertexCoverNum (G.induce (V(H))ᶜ) k + V(H).ncard := by
  have hHconn : H.Connected := isSub_connected hB hsub
  have hHcyc : ¬ H.IsForest := isSub_not_isForest hB hsub hHconn
  have hcomp := isSub_comp_genKMatchingNum_eq_zero hk hB hsub hcut
  exact ⟨tio_genKMatchingNum_eq hk hsub.isTio hHconn hHcyc hcomp,
    tio_genKVertexCoverNum_eq hk hsub.isTio hHconn hHcyc hcomp⟩

end

end Papers.arxiv_2611_11207
