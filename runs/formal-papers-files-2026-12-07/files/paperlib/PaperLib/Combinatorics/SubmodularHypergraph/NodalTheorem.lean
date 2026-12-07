module

public import PaperLib.Combinatorics.SubmodularHypergraph.NodalClique

import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Courant Nodal Domain Theorem for Weak Nodal Domains and Second Eigenvectors

This file completes the Courant nodal domain theorem for submodular hypergraph `p`-Laplacians by
proving `#(weakNodalDomains x) ≤ k` for every `λ_k^{(p)}`-eigenpair when `1 < p` on a connected
submodular hypergraph (without multiplicity or gap hypotheses), together with exact two-nodal-domain
corollaries for `λ_2^{(p)}`-eigenvectors.

## Main declarations

* `SubmodularHypergraph.card_weakNodalDomains_le_of_isEigenpair`: on a connected submodular
  hypergraph with `1 < p` and `1 ≤ k`, every `λ_k^{(p)}`-eigenvector induces at most `k` weak nodal
  domains.
* `SubmodularHypergraph.card_weakNodalDomains_eq_two_of_second_eigenpair`: on a connected nontrivial
  submodular hypergraph with `1 < p`, every `λ_2^{(p)}`-eigenvector induces exact `2` weak nodal
  domains.
* `SubmodularHypergraph.card_strongNodalDomains_eq_two_of_second_eigenpair`: on a connected
  nontrivial submodular hypergraph with `1 < p`, if `λ_2^{(p)}` is simple (`3 ≤ |V| → λ_2 < λ_3`),
  then every `λ_2^{(p)}`-eigenvector induces exact `2` strong nodal domains.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Finset InnerProductSpace

namespace SubmodularHypergraph

section WeakNodalCourant

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SubmodularHypergraph V)

private theorem sum_subdiff_on_zero_clique {e C Z : Finset V}
    (hCe : C ∈ e.image (G.eComp e)) (hZC : Z ⊆ C) {z t_e : V → ℝ}
    (ht : t_e ∈ G.edgeSubdiff e z) (hZ0 : ∀ u ∈ Z, z u = 0) :
    ((∀ w ∈ C \ Z, 0 < z w) → ∑ u ∈ Z, t_e u = -G.edgeCut e Z) ∧
    ((∀ w ∈ C \ Z, z w < 0) → ∑ u ∈ Z, t_e u = G.edgeCut e Z) := by
  have htC : restrictVec t_e C ∈ lovaszSubdiff (G.blockEdgeCut e C) (restrictVec z C) := by
    have h1 := G.restrictVec_mem_lovaszSubdiff_blockEdgeCut ht hCe
    rw [mem_lovaszSubdiff_iff_mem_basePolyhedron (G.blockEdgeCut_empty e C)
      (G.isSymmSubmodular_blockEdgeCut e hCe).submodular] at h1 ⊢
    refine ⟨h1.1, ?_⟩
    rw [← G.lovaszExtension_blockEdgeCut_congr e C (fun v hv ↦ (restrictVec_of_mem z hv).symm),
      ← h1.2]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : v ∈ C <;> simp [hv]
  have hsumC0 : ∑ u ∈ C, t_e u = 0 := by
    have h0 := sum_eq_zero_of_mem_lovaszSubdiff (G.blockEdgeCut_empty e C)
      (G.isSymmSubmodular_blockEdgeCut e hCe) htC
    simp only [restrictVec_def, ← Finset.sum_filter] at h0
    have hfil : Finset.univ.filter (· ∈ C) = C := by ext v; simp
    rwa [hfil] at h0
  have hsplitC : ∑ u ∈ C, t_e u = ∑ u ∈ C \ Z, t_e u + ∑ u ∈ Z, t_e u :=
    (Finset.sum_sdiff hZC).symm
  have hcut_sdiff : G.blockEdgeCut e C (C \ Z) = G.edgeCut e Z := by
    have hsym := (G.isSymmSubmodular_blockEdgeCut e hCe).1 Z
    rw [blockEdgeCut_def, blockEdgeCut_def, Finset.inter_eq_left.mpr hZC] at hsym
    rw [blockEdgeCut_def, ← hsym]
    congr 1
    ext v; by_cases hvC : v ∈ C <;> by_cases hvZ : v ∈ Z <;> simp [hvC, hvZ]
  have hfilCZ : Finset.univ.filter (· ∈ C \ Z) = C \ Z := by ext v; simp
  constructor
  · intro hpos
    let ind_p : V → ℝ := fun v ↦ if v ∈ C \ Z then 1 else 0
    have hcompat : CoordStrictCompatible ind_p (restrictVec z C) := by
      rw [coordStrictCompatible_def]; intro a b hlt
      by_cases ha : a ∈ C \ Z
      · by_cases hb : b ∈ C \ Z
        · simp only [ind_p, ha, hb, ↓reduceIte, lt_self_iff_false] at hlt
        · have hz_b : restrictVec z C b = 0 := by
            by_cases hbC : b ∈ C
            · have hbZ : b ∈ Z := by
                by_contra hnot; exact hb (Finset.mem_sdiff.mpr ⟨hbC, hnot⟩)
              rw [restrictVec_of_mem z hbC, hZ0 b hbZ]
            · exact restrictVec_of_notMem z hbC
          rw [hz_b, restrictVec_of_mem z (Finset.mem_sdiff.mp ha).1]
          exact hpos a ha
      · by_cases hb : b ∈ C \ Z <;> simp only [ind_p, ha, hb, ↓reduceIte] at hlt <;> linarith
    have heq := sum_mul_eq_lovaszExtension_of_coordStrictCompatible (G.blockEdgeCut_empty e C)
      (G.isSymmSubmodular_blockEdgeCut e hCe).submodular hcompat htC
    dsimp [ind_p] at heq
    rw [lovaszExtension_indicator_of_map_empty (G.blockEdgeCut_empty e C), hcut_sdiff] at heq
    have hlhs : (∑ v : V, (if v ∈ C \ Z then (1 : ℝ) else 0) * restrictVec t_e C v) =
        ∑ u ∈ C \ Z, t_e u := by
      calc (∑ v : V, (if v ∈ C \ Z then (1 : ℝ) else 0) * restrictVec t_e C v)
        _ = ∑ v : V, if v ∈ C \ Z then t_e v else 0 :=
            Finset.sum_congr rfl fun v _ ↦ by
              by_cases hv : v ∈ C \ Z
              · simp only [hv, ↓reduceIte, one_mul,
                  restrictVec_of_mem t_e (Finset.mem_sdiff.mp hv).1]
              · simp only [hv, ↓reduceIte, zero_mul]
        _ = ∑ u ∈ C \ Z, t_e u := by rw [← Finset.sum_filter, hfilCZ]
    linarith
  · intro hneg
    let ind_n : V → ℝ := fun v ↦ if v ∈ C \ Z then -1 else 0
    have hcompat : CoordStrictCompatible ind_n (restrictVec z C) := by
      rw [coordStrictCompatible_def]; intro a b hlt
      by_cases hb : b ∈ C \ Z
      · by_cases ha : a ∈ C \ Z
        · simp only [ind_n, ha, hb, ↓reduceIte, lt_self_iff_false] at hlt
        · have hz_a : restrictVec z C a = 0 := by
            by_cases haC : a ∈ C
            · have haZ : a ∈ Z := by
                by_contra hnot; exact ha (Finset.mem_sdiff.mpr ⟨haC, hnot⟩)
              rw [restrictVec_of_mem z haC, hZ0 a haZ]
            · exact restrictVec_of_notMem z haC
          rw [hz_a, restrictVec_of_mem z (Finset.mem_sdiff.mp hb).1]
          exact hneg b hb
      · by_cases ha : a ∈ C \ Z <;> simp only [ind_n, ha, hb, ↓reduceIte] at hlt <;> linarith
    have heq := sum_mul_eq_lovaszExtension_of_coordStrictCompatible (G.blockEdgeCut_empty e C)
      (G.isSymmSubmodular_blockEdgeCut e hCe).submodular hcompat htC
    have hind_neg : lovaszExtension (G.blockEdgeCut e C) ind_n = G.edgeCut e Z := by
      have hneg_eq : ind_n = -(fun v ↦ if v ∈ C \ Z then (1 : ℝ) else 0) := by
        ext v; by_cases hv : v ∈ C \ Z <;> simp only [ind_n, hv, ↓reduceIte, Pi.neg_apply, neg_zero]
      rw [hneg_eq, lovaszExtension_neg_of_isSymmSubmodular (G.isSymmSubmodular_blockEdgeCut e hCe),
        lovaszExtension_indicator_of_map_empty (G.blockEdgeCut_empty e C), hcut_sdiff]
    rw [hind_neg] at heq
    have hlhs : (∑ v : V, ind_n v * restrictVec t_e C v) = -(∑ u ∈ C \ Z, t_e u) := by
      calc (∑ v : V, ind_n v * restrictVec t_e C v)
        _ = ∑ v : V, if v ∈ C \ Z then -t_e v else 0 :=
            Finset.sum_congr rfl fun v _ ↦ by
              by_cases hv : v ∈ C \ Z
              · simp only [ind_n, hv, ↓reduceIte, neg_one_mul,
                  restrictVec_of_mem t_e (Finset.mem_sdiff.mp hv).1]
              · simp only [ind_n, hv, ↓reduceIte, zero_mul]
        _ = -(∑ u ∈ C \ Z, t_e u) := by rw [← Finset.sum_filter, hfilCZ, Finset.sum_neg_distrib]
    linarith

private theorem exists_pos_boundary_from_overlap {x : V → ℝ} {A₁ A₂ : Finset V}
    (hA₁ : A₁ ∈ G.posWeakNodalDomains x) (hA₂ : A₂ ∈ G.negWeakNodalDomains x)
    (hZne : (A₁ ∩ A₂).Nonempty) :
    ∃ u₁ ∈ A₁ ∩ A₂, ∃ w₁ ∈ A₁ \ (A₁ ∩ A₂), ∃ e₁ ∈ G.edges,
      0 < x w₁ ∧ G.EdgeInseparable e₁ u₁ w₁ ∧
      0 < G.edgeCut e₁ (G.eComp e₁ u₁ ∩ (A₁ ∩ A₂)) ∧
      0 < G.edgeLovasz e₁ (restrictVec x A₁) := by
  obtain ⟨z₀, hz₀⟩ := hZne
  have hz₀A₁ : z₀ ∈ A₁ := (Finset.mem_inter.mp hz₀).1
  obtain ⟨hmax₁, v₁, hv₁A₁, hv₁_pos⟩ := (G.mem_posWeakNodalDomains_iff x A₁).mp hA₁
  rcases G.isMaxConnComponent_def _ A₁ ▸ hmax₁ with ⟨_, hA₁_P, hconn₁, _⟩
  obtain ⟨hz₀P, hv₁P, ⟨wk⟩⟩ := (G.isSubgraphConnected_def _ A₁ ▸ hconn₁) z₀ hz₀A₁ v₁ hv₁A₁
  have hv₁_notZ : v₁ ∉ A₁ ∩ A₂ := fun h ↦ by
    have hA₁_w : A₁ ∈ G.weakNodalDomains x :=
      (G.weakNodalDomains_def x).symm ▸ Finset.mem_union_left _ hA₁
    have hA₂_w : A₂ ∈ G.weakNodalDomains x :=
      (G.weakNodalDomains_def x).symm ▸ Finset.mem_union_right _ hA₂
    have hne : A₁ ≠ A₂ := fun heq ↦
      Finset.disjoint_left.mp (G.disjoint_pos_neg_weakNodalDomains x) hA₁ (heq ▸ hA₂)
    exact hv₁_pos.ne' (G.apply_eq_zero_of_mem_inter_weakNodalDomains hA₁_w hA₂_w hne
      (Finset.mem_inter.mp h).1 (Finset.mem_inter.mp h).2)
  have hex_step : ∀ {a b : nonnegSupport x},
      (G.effectiveGraph.induce (nonnegSupport x : Set V)).Walk a b →
      a.1 ∈ A₁ ∩ A₂ → b.1 ∉ A₁ ∩ A₂ →
      ∃ u₁ ∈ A₁ ∩ A₂, ∃ w₁ ∈ A₁ \ (A₁ ∩ A₂), G.effectiveGraph.Adj u₁ w₁ := by
    intro a b w_ind
    induction w_ind with
    | nil => intro ha hb; exact absurd ha hb
    | @cons a b c hab _ ih =>
      intro haZ hc_notZ
      by_cases hbZ : b.1 ∈ A₁ ∩ A₂
      · exact ih hbZ hc_notZ
      · have hbA₁ : b.1 ∈ A₁ :=
          G.mem_of_isMaxConnComponent_of_adj hmax₁ (Finset.mem_inter.mp haZ).1 b.2 hab
        exact ⟨a.1, haZ, b.1, Finset.mem_sdiff.mpr ⟨hbA₁, hbZ⟩, hab⟩
  obtain ⟨u₁, hu₁Z, w₁, hw₁_diff, hadj⟩ := hex_step wk hz₀ hv₁_notZ
  have hw₁A₁ : w₁ ∈ A₁ := (Finset.mem_sdiff.mp hw₁_diff).1
  have hw₁_notZ : w₁ ∉ A₁ ∩ A₂ := (Finset.mem_sdiff.mp hw₁_diff).2
  have hmax₂ := ((G.mem_negWeakNodalDomains_iff x A₂).mp hA₂).1
  have hxw₁_pos : 0 < x w₁ := by
    have hnn : 0 ≤ x w₁ := (mem_nonnegSupport_iff x w₁).mp (hA₁_P hw₁A₁)
    refine lt_of_le_of_ne hnn fun h0 ↦ hw₁_notZ (Finset.mem_inter.mpr ⟨hw₁A₁, ?_⟩)
    exact G.mem_of_isMaxConnComponent_of_adj hmax₂ (Finset.mem_inter.mp hu₁Z).2
      ((mem_nonposSupport_iff x w₁).mpr h0.symm.le) hadj
  obtain ⟨_, e₁, he₁, hins⟩ := G.effectiveGraph_adj.mp hadj
  have hu₁e : u₁ ∈ e₁ := (G.edgeInseparable_def e₁ u₁ w₁ ▸ hins).1
  let C₁ := G.eComp e₁ u₁
  have hC₁e : C₁ ∈ e₁.image (G.eComp e₁) := Finset.mem_image.mpr ⟨u₁, hu₁e, rfl⟩
  have hu₁C₁ : u₁ ∈ C₁ := G.self_mem_eComp hu₁e
  have hw₁C₁ : w₁ ∈ C₁ := (G.mem_eComp_iff hu₁e).mpr hins
  have hcut_pos : 0 < G.edgeCut e₁ (C₁ ∩ (A₁ ∩ A₂)) :=
    (G.edgeInseparable_def e₁ u₁ w₁ ▸ hins).2.2 (C₁ ∩ (A₁ ∩ A₂))
      (Finset.inter_subset_left.trans (G.eComp_subset e₁ u₁))
      (Finset.mem_inter.mpr ⟨hu₁C₁, hu₁Z⟩)
      (fun h ↦ hw₁_notZ (Finset.mem_inter.mp h).2)
  have hA₁_w : A₁ ∈ G.weakNodalDomains x :=
    (G.weakNodalDomains_def x).symm ▸ Finset.mem_union_left _ hA₁
  have hA₂_w : A₂ ∈ G.weakNodalDomains x :=
    (G.weakNodalDomains_def x).symm ▸ Finset.mem_union_right _ hA₂
  have hne : A₁ ≠ A₂ := fun heq ↦
    Finset.disjoint_left.mp (G.disjoint_pos_neg_weakNodalDomains x) hA₁ (heq ▸ hA₂)
  have hxu₁0 : x u₁ = 0 := G.apply_eq_zero_of_mem_inter_weakNodalDomains hA₁_w hA₂_w hne
    (Finset.mem_inter.mp hu₁Z).1 (Finset.mem_inter.mp hu₁Z).2
  have hfC₁_pos : 0 < lovaszExtension (G.blockEdgeCut e₁ C₁) (restrictVec x A₁) :=
    G.lovaszExtension_blockEdgeCut_pos_of_ne hC₁e hw₁C₁ hu₁C₁
      (by rw [restrictVec_of_mem x (Finset.mem_inter.mp hu₁Z).1, hxu₁0,
            restrictVec_of_mem x hw₁A₁]; exact hxw₁_pos)
  have hfe_pos : 0 < G.edgeLovasz e₁ (restrictVec x A₁) :=
    hfC₁_pos.trans_le (by
      rw [G.edgeLovasz_eq_sum_eComp]
      exact Finset.single_le_sum (fun C' hC' ↦
        lovaszExtension_nonneg_of_isSymmSubmodular (G.blockEdgeCut_empty e₁ C')
          (G.isSymmSubmodular_blockEdgeCut e₁ hC') _) hC₁e)
  exact ⟨u₁, hu₁Z, w₁, hw₁_diff, e₁, he₁, hxw₁_pos, hins, hcut_pos, hfe_pos⟩

private theorem sum_subdiff_over_zero_set {e Z : Finset V} {z t_e : V → ℝ}
    (ht : t_e ∈ G.edgeSubdiff e z) :
    ∑ u ∈ Z, t_e u =
      ∑ C ∈ (e.image (G.eComp e)).filter (fun C ↦ (C ∩ Z).Nonempty), ∑ u ∈ C ∩ Z, t_e u := by
  have houtside : ∑ u ∈ Z \ e, t_e u = 0 :=
    Finset.sum_eq_zero fun u hu ↦
      G.apply_eq_zero_of_mem_edgeSubdiff ht (Finset.mem_sdiff.mp hu).2
  have hsplitZ : ∑ u ∈ Z, t_e u = ∑ u ∈ Z \ e, t_e u + ∑ u ∈ Z ∩ e, t_e u := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter Z e), Finset.sdiff_union_inter]
  rw [hsplitZ, houtside, zero_add]
  have hpart : Z ∩ e =
      ((e.image (G.eComp e)).filter (fun C ↦ (C ∩ Z).Nonempty)).biUnion (fun C ↦ C ∩ Z) := by
    ext u
    simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨huZ, hue⟩
      exact ⟨G.eComp e u, ⟨⟨u, hue, rfl⟩, ⟨u, Finset.mem_inter.mpr ⟨G.self_mem_eComp hue, huZ⟩⟩⟩,
        G.self_mem_eComp hue, huZ⟩
    · rintro ⟨_, ⟨⟨a, _, rfl⟩, _⟩, huC, huZ⟩
      exact ⟨huZ, G.eComp_subset e a huC⟩
  have hdisj :
      (((e.image (G.eComp e)).filter (fun C ↦ (C ∩ Z).Nonempty) : Set (Finset V))).PairwiseDisjoint
        (fun C ↦ C ∩ Z) := by
    intro C₁ hC₁ C₂ hC₂ hne
    obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hC₁).1
    obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hC₂).1
    have hdisjC := (G.eComp_eq_or_disjoint ha₁ ha₂).resolve_left hne
    exact hdisjC.mono Finset.inter_subset_left Finset.inter_subset_left
  rw [hpart, Finset.sum_biUnion hdisj]

private theorem not_pos_neg_on_overlap {p lam : ℝ} (hp : 1 < p) {x : V → ℝ}
    {A₁ A₂ : Finset V} (hA₁ : A₁ ∈ G.posWeakNodalDomains x)
    (hA₂ : A₂ ∈ G.negWeakNodalDomains x) (hZne : (A₁ ∩ A₂).Nonempty)
    {α : Finset V → ℝ}
    (hy_eig : G.IsEigenpair p lam (∑ A ∈ G.weakNodalDomains x, α A • restrictVec x A))
    (hα₁ : 0 < α A₁) (hα₂ : α A₂ < 0) : False := by
  let Z := A₁ ∩ A₂
  let y := ∑ A ∈ G.weakNodalDomains x, α A • restrictVec x A
  have hA₁_w : A₁ ∈ G.weakNodalDomains x :=
    (G.weakNodalDomains_def x).symm ▸ Finset.mem_union_left _ hA₁
  have hA₂_w : A₂ ∈ G.weakNodalDomains x :=
    (G.weakNodalDomains_def x).symm ▸ Finset.mem_union_right _ hA₂
  have hne12 : A₁ ≠ A₂ := fun h ↦
    Finset.disjoint_left.mp (G.disjoint_pos_neg_weakNodalDomains x) hA₁ (h ▸ hA₂)
  have hxZ0 : ∀ u ∈ Z, x u = 0 := fun u hu ↦
    G.apply_eq_zero_of_mem_inter_weakNodalDomains hA₁_w hA₂_w hne12
      (Finset.mem_inter.mp hu).1 (Finset.mem_inter.mp hu).2
  have hyZ0 : ∀ u ∈ Z, y u = 0 := fun u hu ↦ by
    dsimp [y]; rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun B _ ↦ by simp [restrictVec_def, hxZ0 u hu]
  have hy_clique : ∀ e ∈ G.edges, ∀ C ∈ e.image (G.eComp e), (C ∩ Z).Nonempty →
      ∀ w ∈ C \ (C ∩ Z), 0 < y w := by
    intro e he C hCe hCZ w hw_sdiff
    rcases Finset.mem_sdiff.mp hw_sdiff with ⟨hwC, hw_notCZ⟩
    have hw_notZ : w ∉ Z := fun hwZ ↦ hw_notCZ (Finset.mem_inter.mpr ⟨hwC, hwZ⟩)
    obtain ⟨habs₁, _⟩ := G.clique_posWeakNodal_absorbs he hCe hA₁
      (hCZ.mono (Finset.inter_subset_inter_left Finset.inter_subset_left))
    obtain ⟨habs₂, _⟩ := G.clique_negWeakNodal_absorbs he hCe hA₂
      (hCZ.mono (Finset.inter_subset_inter_left Finset.inter_subset_right))
    have hxw_ne : x w ≠ 0 := fun h0 ↦
      hw_notZ (Finset.mem_inter.mpr ⟨habs₁ w hwC h0.ge, habs₂ w hwC h0.le⟩)
    dsimp [y]; rw [Finset.sum_apply]
    rcases lt_or_gt_of_ne hxw_ne with hxn | hxp
    · have hwA₂ : w ∈ A₂ := habs₂ w hwC hxn.le
      rw [Finset.sum_eq_single A₂]
      · simp only [Pi.smul_apply, smul_eq_mul, restrictVec_of_mem x hwA₂]
        exact mul_pos_of_neg_of_neg hα₂ hxn
      · intro B hB hBA₂
        have hnot : w ∉ B := fun hwB ↦
          hxn.ne (G.apply_eq_zero_of_mem_inter_weakNodalDomains hB hA₂_w hBA₂ hwB hwA₂)
        simp [hnot]
      · intro hn; exact absurd hA₂_w hn
    · have hwA₁ : w ∈ A₁ := habs₁ w hwC hxp.le
      rw [Finset.sum_eq_single A₁]
      · simp only [Pi.smul_apply, smul_eq_mul, restrictVec_of_mem x hwA₁]
        exact mul_pos hα₁ hxp
      · intro B hB hBA₁
        have hnot : w ∉ B := fun hwB ↦
          hxp.ne' (G.apply_eq_zero_of_mem_inter_weakNodalDomains hB hA₁_w hBA₁ hwB hwA₁)
        simp [hnot]
      · intro hn; exact absurd hA₁_w hn
  rw [isEigenpair_def] at hy_eig
  obtain ⟨_, z_y, hz_y, u_y, hu_y, hzy_eq⟩ := hy_eig
  rw [pLaplacian_def] at hz_y
  obtain ⟨t_y, ht_y, rfl⟩ := hz_y
  rw [G.muPowerSignSet_eq_singleton_of_one_lt hp, Set.mem_singleton_iff] at hu_y
  subst hu_y
  have hsum_Z_zero : ∑ u ∈ Z,
      (∑ e ∈ G.edges, (if p = 1 then G.edgeScale e
        else G.edgeScale e * G.edgeLovasz e y ^ (p - 1)) • t_y e) u = 0 := by
    dsimp only at hzy_eq
    rw [← hzy_eq]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    have hy0 : (∑ A ∈ G.weakNodalDomains x, α A • restrictVec x A) u = 0 := hyZ0 u hu
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hy0
    simp [Pi.smul_apply, Finset.sum_apply, powerSignVec_def, hy0]
  have hswap : ∑ u ∈ Z,
      (∑ e ∈ G.edges, (if p = 1 then G.edgeScale e
        else G.edgeScale e * G.edgeLovasz e y ^ (p - 1)) • t_y e) u =
      ∑ e ∈ G.edges, G.edgeScale e * G.edgeLovasz e y ^ (p - 1) * ∑ u ∈ Z, t_y e u := by
    have hp1_ne : p ≠ 1 := hp.ne'
    trans ∑ u ∈ Z, ∑ e ∈ G.edges, G.edgeScale e * G.edgeLovasz e y ^ (p - 1) * t_y e u
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun e _ ↦ by simp [hp1_ne, Pi.smul_apply, smul_eq_mul]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.mul_sum]
  rw [hswap] at hsum_Z_zero
  have hedge_np : ∀ e ∈ G.edges,
      G.edgeScale e * G.edgeLovasz e y ^ (p - 1) * (∑ u ∈ Z, t_y e u) ≤ 0 := by
    intro e he
    rw [G.sum_subdiff_over_zero_set (ht_y e he)]
    have hsum_c_np : ∑ C ∈ (e.image (G.eComp e)).filter (fun C ↦ (C ∩ Z).Nonempty),
        (∑ u ∈ C ∩ Z, t_y e u) ≤ 0 := by
      refine Finset.sum_nonpos fun C hCf ↦ ?_
      rcases Finset.mem_filter.mp hCf with ⟨hCe, hCZ⟩
      have h1 := (G.sum_subdiff_on_zero_clique hCe Finset.inter_subset_left (ht_y e he)
        (fun u hu ↦ hyZ0 u (Finset.mem_inter.mp hu).2)).1 (hy_clique e he C hCe hCZ)
      rw [h1]
      exact neg_nonpos.mpr (G.edgeCut_nonneg e _)
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (G.edgeScale_nonneg e) (Real.rpow_nonneg (G.edgeLovasz_nonneg e y) _)) hsum_c_np
  obtain ⟨u₁, hu₁Z, w₁, hw₁_diff, e₁, he₁, hxw₁_pos, hins, hcut_pos, _⟩ :=
    G.exists_pos_boundary_from_overlap hA₁ hA₂ hZne
  have hu₁e₁ : u₁ ∈ e₁ := (G.edgeInseparable_def e₁ u₁ w₁ ▸ hins).1
  let C₁ := G.eComp e₁ u₁
  have hC₁e : C₁ ∈ e₁.image (G.eComp e₁) := Finset.mem_image.mpr ⟨u₁, hu₁e₁, rfl⟩
  have hC₁Z_ne : (C₁ ∩ Z).Nonempty := ⟨u₁, Finset.mem_inter.mpr ⟨G.self_mem_eComp hu₁e₁, hu₁Z⟩⟩
  have hw₁_sdiff : w₁ ∈ C₁ \ (C₁ ∩ Z) :=
    Finset.mem_sdiff.mpr ⟨(G.mem_eComp_iff hu₁e₁).mpr hins,
      fun h ↦ (Finset.mem_sdiff.mp hw₁_diff).2 (Finset.mem_inter.mp h).2⟩
  have hyw₁_pos : 0 < y w₁ := hy_clique e₁ he₁ C₁ hC₁e hC₁Z_ne w₁ hw₁_sdiff
  have hfey_pos : 0 < G.edgeLovasz e₁ y := by
    have hfC₁ : 0 < lovaszExtension (G.blockEdgeCut e₁ C₁) y :=
      G.lovaszExtension_blockEdgeCut_pos_of_ne hC₁e ((G.mem_eComp_iff hu₁e₁).mpr hins)
        (G.self_mem_eComp hu₁e₁) (by rw [hyZ0 u₁ hu₁Z]; exact hyw₁_pos)
    exact hfC₁.trans_le (by
      rw [G.edgeLovasz_eq_sum_eComp]
      exact Finset.single_le_sum (fun C' hC' ↦
        lovaszExtension_nonneg_of_isSymmSubmodular (G.blockEdgeCut_empty e₁ C')
          (G.isSymmSubmodular_blockEdgeCut e₁ hC') _) hC₁e)
  have hsum_e₁_neg : ∑ u ∈ Z, t_y e₁ u < 0 := by
    rw [G.sum_subdiff_over_zero_set (ht_y e₁ he₁)]
    refine lt_of_lt_of_eq (Finset.sum_lt_sum (f := fun C ↦ ∑ u ∈ C ∩ Z, t_y e₁ u)
      (g := fun _ ↦ (0 : ℝ))
      (fun C hCf ↦ by
        rcases Finset.mem_filter.mp hCf with ⟨hCe, hCZ⟩
        have h1 := (G.sum_subdiff_on_zero_clique hCe Finset.inter_subset_left (ht_y e₁ he₁)
          (fun u hu ↦ hyZ0 u (Finset.mem_inter.mp hu).2)).1 (hy_clique e₁ he₁ C hCe hCZ)
        rw [h1]
        exact neg_nonpos.mpr (G.edgeCut_nonneg e₁ _))
      ⟨C₁, Finset.mem_filter.mpr ⟨hC₁e, hC₁Z_ne⟩, by
        have h1 := (G.sum_subdiff_on_zero_clique hC₁e Finset.inter_subset_left (ht_y e₁ he₁)
          (fun u hu ↦ hyZ0 u (Finset.mem_inter.mp hu).2)).1 (hy_clique e₁ he₁ C₁ hC₁e hC₁Z_ne)
        have hcpos : 0 < G.edgeCut e₁ (C₁ ∩ Z) := hcut_pos
        linarith⟩) Finset.sum_const_zero
  have he₁_neg : G.edgeScale e₁ * G.edgeLovasz e₁ y ^ (p - 1) * (∑ u ∈ Z, t_y e₁ u) < 0 :=
    mul_neg_of_pos_of_neg
      (mul_pos (G.edgeScale_pos e₁ he₁) (Real.rpow_pos_of_pos hfey_pos _)) hsum_e₁_neg
  have htot_neg := Finset.sum_lt_sum (g := fun _ ↦ (0 : ℝ)) hedge_np ⟨e₁, he₁, he₁_neg⟩
  simp only [Finset.sum_const_zero] at htot_neg
  linarith

private theorem overlap_clique_sign_and_zero_edges {x : V → ℝ} {A₁ A₂ : Finset V}
    (hA₁ : A₁ ∈ G.posWeakNodalDomains x) (hA₂ : A₂ ∈ G.negWeakNodalDomains x) :
    (∀ e ∈ G.edges, ∀ C ∈ e.image (G.eComp e), (C ∩ (A₁ ∩ A₂)).Nonempty →
      (G.edgeLovasz e (restrictVec x A₂) ≤ 0 → ∀ w ∈ C \ (C ∩ (A₁ ∩ A₂)), 0 < x w ∧ w ∈ A₁) ∧
      (G.edgeLovasz e (restrictVec x A₁) ≤ 0 → ∀ w ∈ C \ (C ∩ (A₁ ∩ A₂)), x w < 0 ∧ w ∈ A₂)) ∧
    (∀ {z : V → ℝ} {t : Finset V → V → ℝ},
      (∀ u ∈ A₁ ∩ A₂, z u = 0) → (∀ e ∈ G.edges, t e ∈ G.edgeSubdiff e z) →
      ∀ e ∈ G.edges, G.edgeLovasz e (restrictVec x A₁) ≤ 0 →
        G.edgeLovasz e (restrictVec x A₂) ≤ 0 → ∑ u ∈ A₁ ∩ A₂, t e u = 0) := by
  let Z := A₁ ∩ A₂
  have hA₁_w : A₁ ∈ G.weakNodalDomains x :=
    (G.weakNodalDomains_def x).symm ▸ Finset.mem_union_left _ hA₁
  have hA₂_w : A₂ ∈ G.weakNodalDomains x :=
    (G.weakNodalDomains_def x).symm ▸ Finset.mem_union_right _ hA₂
  have hne12 : A₁ ≠ A₂ := fun h ↦
    Finset.disjoint_left.mp (G.disjoint_pos_neg_weakNodalDomains x) hA₁ (h ▸ hA₂)
  have hxZ0 : ∀ u ∈ Z, x u = 0 := fun u hu ↦
    G.apply_eq_zero_of_mem_inter_weakNodalDomains hA₁_w hA₂_w hne12
      (Finset.mem_inter.mp hu).1 (Finset.mem_inter.mp hu).2
  have hclique_sign : ∀ e ∈ G.edges, ∀ C ∈ e.image (G.eComp e), (C ∩ Z).Nonempty →
      (G.edgeLovasz e (restrictVec x A₂) ≤ 0 → ∀ w ∈ C \ (C ∩ Z), 0 < x w ∧ w ∈ A₁) ∧
      (G.edgeLovasz e (restrictVec x A₁) ≤ 0 → ∀ w ∈ C \ (C ∩ Z), x w < 0 ∧ w ∈ A₂) := by
    intro e he C hCe hCZ
    obtain ⟨u₀, hu₀⟩ := hCZ
    rcases Finset.mem_inter.mp hu₀ with ⟨hu₀C, hu₀Z⟩
    obtain ⟨habs₁, _⟩ := G.clique_posWeakNodal_absorbs he hCe hA₁
      ⟨u₀, Finset.mem_inter.mpr ⟨hu₀C, (Finset.mem_inter.mp hu₀Z).1⟩⟩
    obtain ⟨habs₂, _⟩ := G.clique_negWeakNodal_absorbs he hCe hA₂
      ⟨u₀, Finset.mem_inter.mpr ⟨hu₀C, (Finset.mem_inter.mp hu₀Z).2⟩⟩
    have hge_C : ∀ z : V → ℝ, lovaszExtension (G.blockEdgeCut e C) z ≤ G.edgeLovasz e z :=
      fun z ↦ by
        rw [G.edgeLovasz_eq_sum_eComp]
        exact Finset.single_le_sum (fun C' hC' ↦
          lovaszExtension_nonneg_of_isSymmSubmodular (G.blockEdgeCut_empty e C')
            (G.isSymmSubmodular_blockEdgeCut e hC') _) hCe
    constructor
    · intro hf₂0 w hw
      rcases Finset.mem_sdiff.mp hw with ⟨hwC, hw_notCZ⟩
      have hxw_ne : x w ≠ 0 := fun h0 ↦ hw_notCZ (Finset.mem_inter.mpr ⟨hwC,
        Finset.mem_inter.mpr ⟨habs₁ w hwC h0.ge, habs₂ w hwC h0.le⟩⟩)
      rcases lt_or_gt_of_ne hxw_ne with hxn | hxp
      · exfalso
        have hu₀A₂ : u₀ ∈ A₂ := (Finset.mem_inter.mp hu₀Z).2
        have hwA₂ : w ∈ A₂ := habs₂ w hwC hxn.le
        have hlt_v : restrictVec x A₂ w < restrictVec x A₂ u₀ := by
          rw [restrictVec_of_mem x hwA₂, restrictVec_of_mem x hu₀A₂, hxZ0 u₀ hu₀Z]
          exact hxn
        have hposC := G.lovaszExtension_blockEdgeCut_pos_of_ne hCe hu₀C hwC hlt_v
        linarith [hge_C (restrictVec x A₂)]
      · exact ⟨hxp, habs₁ w hwC hxp.le⟩
    · intro hf₁0 w hw
      rcases Finset.mem_sdiff.mp hw with ⟨hwC, hw_notCZ⟩
      have hxw_ne : x w ≠ 0 := fun h0 ↦ hw_notCZ (Finset.mem_inter.mpr ⟨hwC,
        Finset.mem_inter.mpr ⟨habs₁ w hwC h0.ge, habs₂ w hwC h0.le⟩⟩)
      rcases lt_or_gt_of_ne hxw_ne with hxn | hxp
      · exact ⟨hxn, habs₂ w hwC hxn.le⟩
      · exfalso
        have hu₀A₁ : u₀ ∈ A₁ := (Finset.mem_inter.mp hu₀Z).1
        have hwA₁ : w ∈ A₁ := habs₁ w hwC hxp.le
        have hlt_v : restrictVec x A₁ u₀ < restrictVec x A₁ w := by
          rw [restrictVec_of_mem x hu₀A₁, hxZ0 u₀ hu₀Z, restrictVec_of_mem x hwA₁]
          exact hxp
        have hposC := G.lovaszExtension_blockEdgeCut_pos_of_ne hCe hwC hu₀C hlt_v
        linarith [hge_C (restrictVec x A₁)]
  refine ⟨hclique_sign, fun {z t} hz0 ht e he hf₁ hf₂ ↦ ?_⟩
  rw [G.sum_subdiff_over_zero_set (ht e he)]
  refine Finset.sum_eq_zero fun C hCf ↦ ?_
  rcases Finset.mem_filter.mp hCf with ⟨hCe, hCZ⟩
  have hC_sub_Z : C ⊆ Z := fun w hwC ↦ by
    by_contra hw_notZ
    have hw_sd : w ∈ C \ (C ∩ Z) :=
      Finset.mem_sdiff.mpr ⟨hwC, fun h ↦ hw_notZ (Finset.mem_inter.mp h).2⟩
    have h1 := ((hclique_sign e he C hCe hCZ).1 hf₂ w hw_sd).1
    have h2 := ((hclique_sign e he C hCe hCZ).2 hf₁ w hw_sd).1
    linarith
  have hCZ_eq : C ∩ Z = C := Finset.inter_eq_left.mpr hC_sub_Z
  obtain ⟨a₀, ha₀e, hC_eq⟩ := Finset.mem_image.mp hCe
  have hvac : ∀ w ∈ C \ (C ∩ Z), z w < 0 := fun w hw ↦ by
    obtain ⟨hwC, hw_not⟩ := Finset.mem_sdiff.mp hw
    exact (hw_not (Finset.mem_inter.mpr ⟨hwC, hC_sub_Z hwC⟩)).elim
  have hsum_c := (G.sum_subdiff_on_zero_clique hCe Finset.inter_subset_left (ht e he)
    (fun u hu ↦ hz0 u (Finset.mem_inter.mp hu).2)).2 hvac
  rw [hsum_c, hCZ_eq, ← hC_eq, G.edgeCut_eComp_eq_zero ha₀e]

private def signedPow (p c : ℝ) : ℝ :=
  if 0 < c then |c| ^ (p - 1) else if c < 0 then -(|c| ^ (p - 1)) else 0

private def overlapCutZ (G : SubmodularHypergraph V) (Z e : Finset V) : ℝ :=
  ∑ C ∈ (e.image (G.eComp e)).filter (fun C ↦ (C ∩ Z).Nonempty), G.edgeCut e (C ∩ Z)

private theorem eigenpair_sum_subdiff_eq_zero_on_zeroSet {p lam : ℝ} (hp : 1 < p)
    {Z : Finset V} {w : V → ℝ} (hw : G.IsEigenpair p lam w) (hw0 : ∀ u ∈ Z, w u = 0) :
    ∃ tw : Finset V → V → ℝ, (∀ e ∈ G.edges, tw e ∈ G.edgeSubdiff e w) ∧
      ∑ e ∈ G.edges, G.edgeScale e * G.edgeLovasz e w ^ (p - 1) * (∑ u ∈ Z, tw e u) = 0 := by
  rw [isEigenpair_def] at hw
  obtain ⟨_, zw, hzw, uw, huw, hzw_eq⟩ := hw
  rw [pLaplacian_def] at hzw
  obtain ⟨tw, htw, rfl⟩ := hzw
  rw [G.muPowerSignSet_eq_singleton_of_one_lt hp, Set.mem_singleton_iff] at huw
  subst huw
  refine ⟨tw, htw, ?_⟩
  trans ∑ u ∈ Z, (∑ e ∈ G.edges,
      (if p = 1 then G.edgeScale e else G.edgeScale e * G.edgeLovasz e w ^ (p - 1)) • tw e) u
  · trans ∑ e ∈ G.edges, ∑ u ∈ Z, G.edgeScale e * G.edgeLovasz e w ^ (p - 1) * tw e u
    · exact Finset.sum_congr rfl fun e _ ↦ by rw [Finset.mul_sum]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun e _ ↦ by simp [hp.ne', Pi.smul_apply, smul_eq_mul]
  · dsimp only at hzw_eq
    rw [← hzw_eq]
    exact Finset.sum_eq_zero fun u hu ↦ by simp [Pi.smul_apply, powerSignVec_def, hw0 u hu]

private theorem overlap_edge_balance {p : ℝ} {x z : V → ℝ} {A₁ A₂ : Finset V}
    (hex_both : ∀ e ∈ G.edges,
      0 < G.edgeLovasz e (restrictVec x A₁) → G.edgeLovasz e (restrictVec x A₂) ≤ 0)
    (c₁ c₂ : ℝ) {t : Finset V → V → ℝ}
    (hE₁ : ∀ e ∈ G.edges.filter (fun e ↦ 0 < G.edgeLovasz e (restrictVec x A₁)),
      G.edgeLovasz e z ^ (p - 1) * ∑ u ∈ A₁ ∩ A₂, t e u =
        -signedPow p c₁ * G.edgeLovasz e x ^ (p - 1) * overlapCutZ G (A₁ ∩ A₂) e)
    (hE₂ : ∀ e ∈ G.edges.filter (fun e ↦ 0 < G.edgeLovasz e (restrictVec x A₂)),
      G.edgeLovasz e z ^ (p - 1) * ∑ u ∈ A₁ ∩ A₂, t e u =
        signedPow p c₂ * G.edgeLovasz e x ^ (p - 1) * overlapCutZ G (A₁ ∩ A₂) e)
    (hE₀ : ∀ e ∈ G.edges,
      e ∉ G.edges.filter (fun e ↦ 0 < G.edgeLovasz e (restrictVec x A₁)) →
      e ∉ G.edges.filter (fun e ↦ 0 < G.edgeLovasz e (restrictVec x A₂)) →
      ∑ u ∈ A₁ ∩ A₂, t e u = 0) :
    ∑ e ∈ G.edges, G.edgeScale e * G.edgeLovasz e z ^ (p - 1) * (∑ u ∈ A₁ ∩ A₂, t e u) =
      -signedPow p c₁ *
        (∑ e ∈ G.edges.filter (fun e ↦ 0 < G.edgeLovasz e (restrictVec x A₁)),
          G.edgeScale e * G.edgeLovasz e x ^ (p - 1) * overlapCutZ G (A₁ ∩ A₂) e) +
      signedPow p c₂ *
        (∑ e ∈ G.edges.filter (fun e ↦ 0 < G.edgeLovasz e (restrictVec x A₂)),
          G.edgeScale e * G.edgeLovasz e x ^ (p - 1) * overlapCutZ G (A₁ ∩ A₂) e) := by
  classical
  let E₁ := G.edges.filter (fun e ↦ 0 < G.edgeLovasz e (restrictVec x A₁))
  let E₂ := G.edges.filter (fun e ↦ 0 < G.edgeLovasz e (restrictVec x A₂))
  have hdisj_E : Disjoint E₁ E₂ := Finset.disjoint_left.mpr fun e he₁ he₂ ↦
    not_lt.mpr (hex_both e (Finset.mem_filter.mp he₁).1 (Finset.mem_filter.mp he₁).2)
      (Finset.mem_filter.mp he₂).2
  have hsub_u : E₁ ∪ E₂ ⊆ G.edges :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [← Finset.sum_sdiff hsub_u, Finset.sum_union hdisj_E]
  have hs0 : ∑ e ∈ G.edges \ (E₁ ∪ E₂),
      G.edgeScale e * G.edgeLovasz e z ^ (p - 1) * (∑ u ∈ A₁ ∩ A₂, t e u) = 0 :=
    Finset.sum_eq_zero fun e he ↦ by
      rcases Finset.mem_sdiff.mp he with ⟨heg, hnot⟩
      rw [Finset.mem_union, not_or] at hnot
      rw [hE₀ e heg hnot.1 hnot.2, mul_zero]
  have hs1 : ∑ e ∈ E₁, G.edgeScale e * G.edgeLovasz e z ^ (p - 1) * (∑ u ∈ A₁ ∩ A₂, t e u) =
      -signedPow p c₁ * ∑ e ∈ E₁,
        G.edgeScale e * G.edgeLovasz e x ^ (p - 1) * overlapCutZ G (A₁ ∩ A₂) e := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e he ↦ by rw [mul_assoc (G.edgeScale e), hE₁ e he]; ring
  have hs2 : ∑ e ∈ E₂, G.edgeScale e * G.edgeLovasz e z ^ (p - 1) * (∑ u ∈ A₁ ∩ A₂, t e u) =
      signedPow p c₂ * ∑ e ∈ E₂,
        G.edgeScale e * G.edgeLovasz e x ^ (p - 1) * overlapCutZ G (A₁ ∩ A₂) e := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e he ↦ by rw [mul_assoc (G.edgeScale e), hE₂ e he]; ring
  rw [hs0, hs1, hs2, zero_add]

private theorem overlap_cut_weight_eq_and_pos {p lam : ℝ} (hp : 1 < p) {x : V → ℝ}
    (heig : G.IsEigenpair p lam x) {A₁ A₂ : Finset V}
    (hA₁ : A₁ ∈ G.posWeakNodalDomains x) (hA₂ : A₂ ∈ G.negWeakNodalDomains x)
    (hZne : (A₁ ∩ A₂).Nonempty)
    (hex_both : ∀ e ∈ G.edges,
      0 < G.edgeLovasz e (restrictVec x A₁) → G.edgeLovasz e (restrictVec x A₂) ≤ 0) :
    (∑ e ∈ G.edges.filter (fun e ↦ 0 < G.edgeLovasz e (restrictVec x A₁)),
        G.edgeScale e * G.edgeLovasz e x ^ (p - 1) * overlapCutZ G (A₁ ∩ A₂) e =
      ∑ e ∈ G.edges.filter (fun e ↦ 0 < G.edgeLovasz e (restrictVec x A₂)),
        G.edgeScale e * G.edgeLovasz e x ^ (p - 1) * overlapCutZ G (A₁ ∩ A₂) e) ∧
    0 < ∑ e ∈ G.edges.filter (fun e ↦ 0 < G.edgeLovasz e (restrictVec x A₁)),
      G.edgeScale e * G.edgeLovasz e x ^ (p - 1) * overlapCutZ G (A₁ ∩ A₂) e := by
  classical
  have hA₁_w : A₁ ∈ G.weakNodalDomains x :=
    (G.weakNodalDomains_def x).symm ▸ Finset.mem_union_left _ hA₁
  have hA₂_w : A₂ ∈ G.weakNodalDomains x :=
    (G.weakNodalDomains_def x).symm ▸ Finset.mem_union_right _ hA₂
  have hne12 : A₁ ≠ A₂ := fun h ↦
    Finset.disjoint_left.mp (G.disjoint_pos_neg_weakNodalDomains x) hA₁ (h ▸ hA₂)
  let Z := A₁ ∩ A₂
  have hxZ0 : ∀ u ∈ Z, x u = 0 := fun u hu ↦
    G.apply_eq_zero_of_mem_inter_weakNodalDomains hA₁_w hA₂_w hne12
      (Finset.mem_inter.mp hu).1 (Finset.mem_inter.mp hu).2
  obtain ⟨hclique_sign, hE₀_zero⟩ := G.overlap_clique_sign_and_zero_edges hA₁ hA₂
  constructor
  · obtain ⟨tx, htx, hz0_sum⟩ := G.eigenpair_sum_subdiff_eq_zero_on_zeroSet hp heig hxZ0
    have hbal := G.overlap_edge_balance (p := p) (z := x) hex_both 1 1 (t := tx)
      (fun e he₁ ↦ by
        rcases Finset.mem_filter.mp he₁ with ⟨he, hf₁⟩
        simp only [signedPow, zero_lt_one, ↓reduceIte, abs_one, Real.one_rpow, neg_one_mul]
        rw [G.sum_subdiff_over_zero_set (htx e he)]
        have hs : ∑ C ∈ (e.image (G.eComp e)).filter (fun C ↦ (C ∩ Z).Nonempty),
            (∑ u ∈ C ∩ Z, tx e u) = -overlapCutZ G Z e := by
          dsimp [overlapCutZ]; rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun C hCf ↦ ?_
          rcases Finset.mem_filter.mp hCf with ⟨hCe, hCZ⟩
          exact (G.sum_subdiff_on_zero_clique hCe Finset.inter_subset_left (htx e he)
            (fun u hu ↦ hxZ0 u (Finset.mem_inter.mp hu).2)).1
            fun w hw ↦ ((hclique_sign e he C hCe hCZ).1 (hex_both e he hf₁) w hw).1
        rw [hs]; ring)
      (fun e he₂ ↦ by
        rcases Finset.mem_filter.mp he₂ with ⟨he, hf₂⟩
        have hf₁ : G.edgeLovasz e (restrictVec x A₁) ≤ 0 :=
          not_lt.mp fun h ↦ not_lt.mpr (hex_both e he h) hf₂
        simp only [signedPow, zero_lt_one, ↓reduceIte, abs_one, Real.one_rpow, one_mul]
        rw [G.sum_subdiff_over_zero_set (htx e he)]
        have hs : ∑ C ∈ (e.image (G.eComp e)).filter (fun C ↦ (C ∩ Z).Nonempty),
            (∑ u ∈ C ∩ Z, tx e u) = overlapCutZ G Z e := by
          dsimp [overlapCutZ]
          refine Finset.sum_congr rfl fun C hCf ↦ ?_
          rcases Finset.mem_filter.mp hCf with ⟨hCe, hCZ⟩
          exact (G.sum_subdiff_on_zero_clique hCe Finset.inter_subset_left (htx e he)
            (fun u hu ↦ hxZ0 u (Finset.mem_inter.mp hu).2)).2
            fun w hw ↦ ((hclique_sign e he C hCe hCZ).2 hf₁ w hw).1
        rw [hs])
      (fun e he hn₁ hn₂ ↦ hE₀_zero hxZ0 htx e he
        (not_lt.mp fun h ↦ hn₁ (Finset.mem_filter.mpr ⟨he, h⟩))
        (not_lt.mp fun h ↦ hn₂ (Finset.mem_filter.mpr ⟨he, h⟩)))
    simp only [signedPow, zero_lt_one, ↓reduceIte, abs_one, Real.one_rpow] at hbal
    linarith
  · obtain ⟨u₁, hu₁Z, w₁, _, e₁, he₁, _, hins, hcut_pos, hfe_pos⟩ :=
      G.exists_pos_boundary_from_overlap hA₁ hA₂ hZne
    have hu₁e₁ : u₁ ∈ e₁ := (G.edgeInseparable_def e₁ u₁ w₁ ▸ hins).1
    have he₁_E₁ : e₁ ∈ G.edges.filter (fun e ↦ 0 < G.edgeLovasz e (restrictVec x A₁)) :=
      Finset.mem_filter.mpr ⟨he₁, hfe_pos⟩
    have hfex_pos : 0 < G.edgeLovasz e₁ x :=
      hfe_pos.trans_le (by
        rw [G.edgeLovasz_eq_sum_weakNodalDomains he₁ x]
        exact Finset.single_le_sum (fun B _ ↦ G.edgeLovasz_nonneg e₁ _) hA₁_w)
    have hcutZ_pos : 0 < overlapCutZ G Z e₁ :=
      lt_of_lt_of_le hcut_pos (Finset.single_le_sum
        (f := fun C ↦ G.edgeCut e₁ (C ∩ Z)) (fun _ _ ↦ G.edgeCut_nonneg e₁ _)
        (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨u₁, hu₁e₁, rfl⟩,
          ⟨u₁, Finset.mem_inter.mpr ⟨G.self_mem_eComp hu₁e₁, hu₁Z⟩⟩⟩))
    have hcutZ_nn : ∀ e, 0 ≤ overlapCutZ G Z e :=
      fun e ↦ Finset.sum_nonneg fun _ _ ↦ G.edgeCut_nonneg e _
    exact lt_of_lt_of_le
      (mul_pos (mul_pos (G.edgeScale_pos e₁ he₁)
        (Real.rpow_pos_of_pos hfex_pos (p - 1))) hcutZ_pos)
      (Finset.single_le_sum
        (f := fun e ↦ G.edgeScale e * G.edgeLovasz e x ^ (p - 1) * overlapCutZ G Z e)
        (fun e _ ↦ mul_nonneg (mul_nonneg (G.edgeScale_nonneg e)
          (Real.rpow_nonneg (G.edgeLovasz_nonneg e x) (p - 1))) (hcutZ_nn e)) he₁_E₁)

private theorem overlap_signedPow_eq {p lam : ℝ} (hp : 1 < p) {x : V → ℝ}
    (heig : G.IsEigenpair p lam x) {α : Finset V → ℝ}
    (hy_eig : G.IsEigenpair p lam (∑ A ∈ G.weakNodalDomains x, α A • restrictVec x A))
    (hQp_eq : G.pDirichlet p (∑ A ∈ G.weakNodalDomains x, α A • restrictVec x A) =
      lam * G.lpMuNormPow p (∑ A ∈ G.weakNodalDomains x, α A • restrictVec x A))
    {A₁ A₂ : Finset V} (hA₁ : A₁ ∈ G.posWeakNodalDomains x)
    (hA₂ : A₂ ∈ G.negWeakNodalDomains x) (hZne : (A₁ ∩ A₂).Nonempty)
    (hex_both : ∀ e ∈ G.edges,
      0 < G.edgeLovasz e (restrictVec x A₁) → G.edgeLovasz e (restrictVec x A₂) ≤ 0) :
    signedPow p (α A₁) = signedPow p (α A₂) := by
  classical
  have hA₁_w : A₁ ∈ G.weakNodalDomains x :=
    (G.weakNodalDomains_def x).symm ▸ Finset.mem_union_left _ hA₁
  have hA₂_w : A₂ ∈ G.weakNodalDomains x :=
    (G.weakNodalDomains_def x).symm ▸ Finset.mem_union_right _ hA₂
  have hne12 : A₁ ≠ A₂ := fun h ↦
    Finset.disjoint_left.mp (G.disjoint_pos_neg_weakNodalDomains x) hA₁ (h ▸ hA₂)
  let Z := A₁ ∩ A₂
  have hxZ0 : ∀ u ∈ Z, x u = 0 := fun u hu ↦
    G.apply_eq_zero_of_mem_inter_weakNodalDomains hA₁_w hA₂_w hne12
      (Finset.mem_inter.mp hu).1 (Finset.mem_inter.mp hu).2
  let y := ∑ A ∈ G.weakNodalDomains x, α A • restrictVec x A
  have hyZ0 : ∀ u ∈ Z, y u = 0 := fun u hu ↦ by
    dsimp [y]; rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun B _ ↦ by simp [restrictVec_def, hxZ0 u hu]
  obtain ⟨hclique_sign, hE₀_zero⟩ := G.overlap_clique_sign_and_zero_edges hA₁ hA₂
  let cutZ : Finset V → ℝ := overlapCutZ G Z
  let E₁ := G.edges.filter (fun e ↦ 0 < G.edgeLovasz e (restrictVec x A₁))
  let E₂ := G.edges.filter (fun e ↦ 0 < G.edgeLovasz e (restrictVec x A₂))
  let K₁ := ∑ e ∈ E₁, G.edgeScale e * G.edgeLovasz e x ^ (p - 1) * cutZ e
  let K₂ := ∑ e ∈ E₂, G.edgeScale e * G.edgeLovasz e x ^ (p - 1) * cutZ e
  obtain ⟨hx_sum_Z, hK₁_pos⟩ := G.overlap_cut_weight_eq_and_pos hp heig hA₁ hA₂ hZne hex_both
  change K₁ = K₂ at hx_sum_Z
  change 0 < K₁ at hK₁_pos
  obtain ⟨ty, hty, hz0_sum⟩ := G.eigenpair_sum_subdiff_eq_zero_on_zeroSet hp hy_eig hyZ0
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  have hfey_scale : ∀ {e A : Finset V}, e ∈ G.edges →
      A ∈ G.weakNodalDomains x → 0 < G.edgeLovasz e (restrictVec x A) →
      G.edgeLovasz e y ^ (p - 1) = |α A| ^ (p - 1) * G.edgeLovasz e x ^ (p - 1) := by
    intro e A he hA hfA
    obtain ⟨hlin, habs_fn⟩ := G.weakNodal_energy_eq_tightness hp heig hQp_eq he
    have heq_f : G.edgeLovasz e y = |α A| * G.edgeLovasz e x := by
      rw [hlin, G.edgeLovasz_eq_sum_weakNodalDomains he x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun B hB ↦ ?_
      rcases eq_or_lt_of_le (G.edgeLovasz_nonneg e (restrictVec x B)) with h0 | hpos
      · rw [← h0, mul_zero, mul_zero]
      · rw [habs_fn B hB A hA hpos hfA]
    rw [heq_f, Real.mul_rpow (abs_nonneg _) (G.edgeLovasz_nonneg e x)]
  have hy_single : ∀ {A : Finset V} {w : V}, A ∈ G.weakNodalDomains x → w ∈ A → x w ≠ 0 →
      y w = α A * x w := fun {A w} hA hwA hxw ↦ by
    dsimp [y]; rw [Finset.sum_apply, Finset.sum_eq_single A]
    · simp [hwA]
    · intro B hB hBA
      have hnot : w ∉ B := fun hwB ↦
        hxw (G.apply_eq_zero_of_mem_inter_weakNodalDomains hB hA hBA hwB hwA)
      simp [hnot]
    · intro hn; exact absurd hA hn
  have hbal_y := G.overlap_edge_balance (p := p) (z := y) hex_both (α A₁) (α A₂) (t := ty)
    (fun e he₁ ↦ by
      rcases Finset.mem_filter.mp he₁ with ⟨he, hf₁⟩
      have hf₂ := hex_both e he hf₁
      rw [hfey_scale he hA₁_w hf₁]
      rcases lt_trichotomy (α A₁) 0 with hlt | h0 | hgt
      · have hval : signedPow p (α A₁) = -(|α A₁| ^ (p - 1)) := by
          simp [signedPow, not_lt.mpr hlt.le, hlt]
        rw [hval, G.sum_subdiff_over_zero_set (hty e he)]
        have hs : ∑ C ∈ (e.image (G.eComp e)).filter (fun C ↦ (C ∩ Z).Nonempty),
            (∑ u ∈ C ∩ Z, ty e u) = cutZ e := by
          dsimp [cutZ, overlapCutZ]; refine Finset.sum_congr rfl fun C hCf ↦ ?_
          rcases Finset.mem_filter.mp hCf with ⟨hCe, hCZ⟩
          exact (G.sum_subdiff_on_zero_clique hCe Finset.inter_subset_left (hty e he)
            (fun u hu ↦ hyZ0 u (Finset.mem_inter.mp hu).2)).2 fun w hw ↦ by
            obtain ⟨hxp, hwA₁⟩ := (hclique_sign e he C hCe hCZ).1 hf₂ w hw
            change y w < 0; rw [hy_single hA₁_w hwA₁ hxp.ne']; exact mul_neg_of_neg_of_pos hlt hxp
        rw [hs]; ring
      · simp [signedPow, h0, Real.zero_rpow hp1_pos.ne']
      · have hval : signedPow p (α A₁) = |α A₁| ^ (p - 1) := by simp [signedPow, hgt]
        rw [hval, G.sum_subdiff_over_zero_set (hty e he)]
        have hs : ∑ C ∈ (e.image (G.eComp e)).filter (fun C ↦ (C ∩ Z).Nonempty),
            (∑ u ∈ C ∩ Z, ty e u) = -cutZ e := by
          dsimp [cutZ, overlapCutZ]; rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun C hCf ↦ ?_
          rcases Finset.mem_filter.mp hCf with ⟨hCe, hCZ⟩
          exact (G.sum_subdiff_on_zero_clique hCe Finset.inter_subset_left (hty e he)
            (fun u hu ↦ hyZ0 u (Finset.mem_inter.mp hu).2)).1 fun w hw ↦ by
            obtain ⟨hxp, hwA₁⟩ := (hclique_sign e he C hCe hCZ).1 hf₂ w hw
            change 0 < y w; rw [hy_single hA₁_w hwA₁ hxp.ne']; exact mul_pos hgt hxp
        rw [hs]; ring)
    (fun e he₂ ↦ by
      rcases Finset.mem_filter.mp he₂ with ⟨he, hf₂⟩
      have hf₁ : G.edgeLovasz e (restrictVec x A₁) ≤ 0 :=
        not_lt.mp fun h ↦ not_lt.mpr (hex_both e he h) hf₂
      rw [hfey_scale he hA₂_w hf₂]
      rcases lt_trichotomy (α A₂) 0 with hlt | h0 | hgt
      · have hval : signedPow p (α A₂) = -(|α A₂| ^ (p - 1)) := by
          simp [signedPow, not_lt.mpr hlt.le, hlt]
        rw [hval, G.sum_subdiff_over_zero_set (hty e he)]
        have hs : ∑ C ∈ (e.image (G.eComp e)).filter (fun C ↦ (C ∩ Z).Nonempty),
            (∑ u ∈ C ∩ Z, ty e u) = -cutZ e := by
          dsimp [cutZ, overlapCutZ]; rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun C hCf ↦ ?_
          rcases Finset.mem_filter.mp hCf with ⟨hCe, hCZ⟩
          exact (G.sum_subdiff_on_zero_clique hCe Finset.inter_subset_left (hty e he)
            (fun u hu ↦ hyZ0 u (Finset.mem_inter.mp hu).2)).1 fun w hw ↦ by
            obtain ⟨hxn, hwA₂⟩ := (hclique_sign e he C hCe hCZ).2 hf₁ w hw
            change 0 < y w; rw [hy_single hA₂_w hwA₂ hxn.ne]; exact mul_pos_of_neg_of_neg hlt hxn
        rw [hs]; ring
      · simp [signedPow, h0, Real.zero_rpow hp1_pos.ne']
      · have hval : signedPow p (α A₂) = |α A₂| ^ (p - 1) := by simp [signedPow, hgt]
        rw [hval, G.sum_subdiff_over_zero_set (hty e he)]
        have hs : ∑ C ∈ (e.image (G.eComp e)).filter (fun C ↦ (C ∩ Z).Nonempty),
            (∑ u ∈ C ∩ Z, ty e u) = cutZ e := by
          dsimp [cutZ, overlapCutZ]; refine Finset.sum_congr rfl fun C hCf ↦ ?_
          rcases Finset.mem_filter.mp hCf with ⟨hCe, hCZ⟩
          exact (G.sum_subdiff_on_zero_clique hCe Finset.inter_subset_left (hty e he)
            (fun u hu ↦ hyZ0 u (Finset.mem_inter.mp hu).2)).2 fun w hw ↦ by
            obtain ⟨hxn, hwA₂⟩ := (hclique_sign e he C hCe hCZ).2 hf₁ w hw
            change y w < 0; rw [hy_single hA₂_w hwA₂ hxn.ne]; exact mul_neg_of_pos_of_neg hgt hxn
        rw [hs])
    (fun e he hn₁ hn₂ ↦ hE₀_zero hyZ0 hty e he
      (not_lt.mp fun h ↦ hn₁ (Finset.mem_filter.mpr ⟨he, h⟩))
      (not_lt.mp fun h ↦ hn₂ (Finset.mem_filter.mpr ⟨he, h⟩)))
  rw [hz0_sum] at hbal_y
  change 0 = -signedPow p (α A₁) * K₁ + signedPow p (α A₂) * K₂ at hbal_y
  rw [← hx_sum_Z] at hbal_y
  have hdiff0 : (signedPow p (α A₂) - signedPow p (α A₁)) * K₁ = 0 := by linarith
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hdiff0).resolve_right hK₁_pos.ne')).symm

private theorem eq_of_overlap_weakNodalDomains {p lam : ℝ} (hp : 1 < p) {x : V → ℝ}
    (heig : G.IsEigenpair p lam x) {α : Finset V → ℝ}
    (hy_eig : G.IsEigenpair p lam (∑ A ∈ G.weakNodalDomains x, α A • restrictVec x A))
    (hQp_eq : G.pDirichlet p (∑ A ∈ G.weakNodalDomains x, α A • restrictVec x A) =
      lam * G.lpMuNormPow p (∑ A ∈ G.weakNodalDomains x, α A • restrictVec x A))
    {A₁ A₂ : Finset V} (hA₁ : A₁ ∈ G.posWeakNodalDomains x)
    (hA₂ : A₂ ∈ G.negWeakNodalDomains x) (hZne : (A₁ ∩ A₂).Nonempty) :
    α A₁ = α A₂ := by
  have hA₁_w : A₁ ∈ G.weakNodalDomains x :=
    (G.weakNodalDomains_def x).symm ▸ Finset.mem_union_left _ hA₁
  have hA₂_w : A₂ ∈ G.weakNodalDomains x :=
    (G.weakNodalDomains_def x).symm ▸ Finset.mem_union_right _ hA₂
  have hno_opp : ¬(0 < α A₁ ∧ α A₂ < 0) ∧ ¬(α A₁ < 0 ∧ 0 < α A₂) := by
    refine ⟨fun ⟨h1, h2⟩ ↦ G.not_pos_neg_on_overlap hp hA₁ hA₂ hZne hy_eig h1 h2,
      fun ⟨h1, h2⟩ ↦ ?_⟩
    have hneg_sum : -(∑ A ∈ G.weakNodalDomains x, α A • restrictVec x A) =
        ∑ A ∈ G.weakNodalDomains x, (-α A) • restrictVec x A := by
      ext v; simp [Finset.sum_apply]
    exact G.not_pos_neg_on_overlap hp hA₁ hA₂ hZne (α := fun A ↦ -α A)
      (hneg_sum ▸ G.isEigenpair_neg hy_eig) (neg_pos.mpr h1) (neg_lt_zero.mpr h2)
  by_cases hex_both : ∃ e ∈ G.edges,
      0 < G.edgeLovasz e (restrictVec x A₁) ∧ 0 < G.edgeLovasz e (restrictVec x A₂)
  · obtain ⟨e, he, hp₁, hp₂⟩ := hex_both
    have habs_eq := (G.weakNodal_energy_eq_tightness hp heig hQp_eq he).2 A₁ hA₁_w A₂ hA₂_w hp₁ hp₂
    rcases abs_eq_abs.mp habs_eq with heq | hneg
    · exact heq
    · rcases lt_trichotomy (α A₁) 0 with hlt | h0 | hgt
      · exact (hno_opp.2 ⟨hlt, by linarith⟩).elim
      · linarith
      · exact (hno_opp.1 ⟨hgt, by linarith⟩).elim
  · push Not at hex_both
    have hphi_eq := G.overlap_signedPow_eq hp heig hy_eig hQp_eq hA₁ hA₂ hZne hex_both
    have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
    have hphi_sign : ∀ c : ℝ,
        (0 < signedPow p c ↔ 0 < c) ∧ (signedPow p c < 0 ↔ c < 0) := fun c ↦ by
      constructor
      · constructor
        · intro h; by_contra hnc
          rcases eq_or_lt_of_le (not_lt.mp hnc) with rfl | hneg
          · simp [signedPow] at h
          · simp only [signedPow, not_lt.mpr hneg.le, hneg, ↓reduceIte] at h
            linarith [Real.rpow_pos_of_pos (abs_pos.mpr hneg.ne) (p - 1)]
        · intro hc; simp only [signedPow, hc, ↓reduceIte]
          exact Real.rpow_pos_of_pos (abs_pos.mpr hc.ne') _
      · constructor
        · intro h; by_contra hnc
          rcases eq_or_lt_of_le (not_lt.mp hnc) with rfl | hpos
          · simp [signedPow] at h
          · simp only [signedPow, hpos, ↓reduceIte] at h
            linarith [Real.rpow_pos_of_pos (abs_pos.mpr hpos.ne') (p - 1)]
        · intro hc; simp only [signedPow, not_lt.mpr hc.le, hc, ↓reduceIte]
          linarith [Real.rpow_pos_of_pos (abs_pos.mpr hc.ne) (p - 1)]
    rcases lt_trichotomy (α A₁) 0 with hlt₁ | h0₁ | hgt₁
    · have hlt₂ : α A₂ < 0 := (hphi_sign (α A₂)).2.mp (hphi_eq ▸ (hphi_sign (α A₁)).2.mpr hlt₁)
      simp only [signedPow, not_lt.mpr hlt₁.le, hlt₁, not_lt.mpr hlt₂.le, hlt₂, ↓reduceIte,
        neg_inj] at hphi_eq
      have habs : |α A₁| = |α A₂| := by
        calc |α A₁| = (|α A₁| ^ (p - 1)) ^ (1 / (p - 1)) := by
              rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp1_pos.ne', Real.rpow_one]
          _ = (|α A₂| ^ (p - 1)) ^ (1 / (p - 1)) := by rw [hphi_eq]
          _ = |α A₂| := by
              rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp1_pos.ne', Real.rpow_one]
      rw [abs_of_neg hlt₁, abs_of_neg hlt₂] at habs; linarith
    · by_contra hne₂
      have hne0 : α A₂ ≠ 0 := fun h0₂ ↦ hne₂ (h0₁.trans h0₂.symm)
      rcases lt_or_gt_of_ne hne0 with hlt₂ | hgt₂
      · exact absurd ((hphi_sign (α A₁)).2.mp (hphi_eq.symm ▸ (hphi_sign (α A₂)).2.mpr hlt₂))
          (by simp [h0₁])
      · exact absurd ((hphi_sign (α A₁)).1.mp (hphi_eq.symm ▸ (hphi_sign (α A₂)).1.mpr hgt₂))
          (by simp [h0₁])
    · have hgt₂ : 0 < α A₂ := (hphi_sign (α A₂)).1.mp (hphi_eq ▸ (hphi_sign (α A₁)).1.mpr hgt₁)
      simp only [signedPow, hgt₁, hgt₂, ↓reduceIte] at hphi_eq
      have habs : |α A₁| = |α A₂| := by
        calc |α A₁| = (|α A₁| ^ (p - 1)) ^ (1 / (p - 1)) := by
              rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp1_pos.ne', Real.rpow_one]
          _ = (|α A₂| ^ (p - 1)) ^ (1 / (p - 1)) := by rw [hphi_eq]
          _ = |α A₂| := by
              rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp1_pos.ne', Real.rpow_one]
      rw [abs_of_pos hgt₁, abs_of_pos hgt₂] at habs; exact habs

private theorem eq_const_on_weakNodalDomains {p lam : ℝ} (hp : 1 < p) (hconn : G.IsConnected)
    {x : V → ℝ} (heig : G.IsEigenpair p lam x) {α : Finset V → ℝ}
    (hy_eig : G.IsEigenpair p lam (∑ A ∈ G.weakNodalDomains x, α A • restrictVec x A))
    (hQp_eq : G.pDirichlet p (∑ A ∈ G.weakNodalDomains x, α A • restrictVec x A) =
      lam * G.lpMuNormPow p (∑ A ∈ G.weakNodalDomains x, α A • restrictVec x A))
    {A₀ B₀ : Finset V} (hA₀ : A₀ ∈ G.weakNodalDomains x) (hB₀ : B₀ ∈ G.weakNodalDomains x) :
    α A₀ = α B₀ := by
  classical
  have hx_ne : x ≠ 0 := (G.isEigenpair_def p lam x ▸ heig).1
  have hcoupled : ∀ A B : Finset V, A ∈ G.weakNodalDomains x → B ∈ G.weakNodalDomains x →
      A ≠ B → ((A ∩ B).Nonempty ∨
        ∃ e ∈ G.edges, ∃ C ∈ e.image (G.eComp e), (C ∩ A).Nonempty ∧ (C ∩ B).Nonempty) →
      α A = α B := by
    intro A B hA hB hAB hrel
    rw [weakNodalDomains_def, Finset.mem_union] at hA hB
    rcases hA with hAp | hAn <;> rcases hB with hBp | hBn
    · exfalso
      rcases hrel with hov | ⟨e, he, C, hCe, hCA, hCB⟩
      · exact Finset.not_disjoint_iff_nonempty_inter.mpr hov
          (G.disjoint_of_mem_posWeakNodalDomains hAp hBp hAB)
      · obtain ⟨_, hdisjC⟩ := G.clique_posWeakNodal_absorbs he hCe hAp hCA
        exact Finset.not_disjoint_iff_nonempty_inter.mpr hCB (hdisjC B hBp hAB.symm)
    · rcases (A ∩ B).eq_empty_or_nonempty with hemp | hov
      · rcases hrel with hov' | ⟨e, he, C, hCe, hCA, hCB⟩
        · exact (Finset.not_nonempty_empty (hemp ▸ hov')).elim
        · exact G.eq_of_disjoint_eComp_bridge hp heig hQp_eq hAp hBn
            (Finset.disjoint_iff_inter_eq_empty.mpr hemp) he hCe hCA hCB
      · exact G.eq_of_overlap_weakNodalDomains hp heig hy_eig hQp_eq hAp hBn hov
    · rcases (B ∩ A).eq_empty_or_nonempty with hemp | hov
      · rcases hrel with hov' | ⟨e, he, C, hCe, hCA, hCB⟩
        · rw [Finset.inter_comm] at hov'
          exact (Finset.not_nonempty_empty (hemp ▸ hov')).elim
        · exact (G.eq_of_disjoint_eComp_bridge hp heig hQp_eq hBp hAn
            (Finset.disjoint_iff_inter_eq_empty.mpr hemp) he hCe hCB hCA).symm
      · exact (G.eq_of_overlap_weakNodalDomains hp heig hy_eig hQp_eq hBp hAn hov).symm
    · exfalso
      rcases hrel with hov | ⟨e, he, C, hCe, hCA, hCB⟩
      · exact Finset.not_disjoint_iff_nonempty_inter.mpr hov
          (G.disjoint_of_mem_negWeakNodalDomains hAn hBn hAB)
      · obtain ⟨_, hdisjC⟩ := G.clique_negWeakNodal_absorbs he hCe hAn hCA
        exact Finset.not_disjoint_iff_nonempty_inter.mpr hCB (hdisjC B hBn hAB.symm)
  by_contra hne_α
  let I := (G.weakNodalDomains x).filter (fun A ↦ α A = α A₀)
  let J := (G.weakNodalDomains x).filter (fun A ↦ α A ≠ α A₀)
  let U₁ := I.biUnion id
  let U₂ := J.biUnion id
  have hA₀_I : A₀ ∈ I := Finset.mem_filter.mpr ⟨hA₀, rfl⟩
  have hB₀_J : B₀ ∈ J := Finset.mem_filter.mpr ⟨hB₀, Ne.symm hne_α⟩
  have hdisj_U : Disjoint U₁ U₂ := by
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨A, hAI, hvA⟩ := Finset.mem_biUnion.mp hv₁
    obtain ⟨B, hBJ, hvB⟩ := Finset.mem_biUnion.mp hv₂
    rcases Finset.mem_filter.mp hAI with ⟨hAw, hαA⟩
    rcases Finset.mem_filter.mp hBJ with ⟨hBw, hαB⟩
    have hAB : A ≠ B := fun h ↦ hαB (h ▸ hαA)
    exact hαB ((hcoupled A B hAw hBw hAB (Or.inl ⟨v, Finset.mem_inter.mpr ⟨hvA, hvB⟩⟩)).symm.trans
      hαA)
  have hunion_U : U₁ ∪ U₂ = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    obtain ⟨A, hAw, hvA⟩ := G.exists_mem_weakNodalDomains_of_isConnected hconn hx_ne v
    by_cases hα : α A = α A₀
    · exact Or.inl (Finset.mem_biUnion.mpr ⟨A, Finset.mem_filter.mpr ⟨hAw, hα⟩, hvA⟩)
    · exact Or.inr (Finset.mem_biUnion.mpr ⟨A, Finset.mem_filter.mpr ⟨hAw, hα⟩, hvA⟩)
  have hA₀_ne : A₀.Nonempty := by
    rcases Finset.mem_union.mp (G.weakNodalDomains_def x ▸ hA₀) with hp₀ | hn₀
    · exact (G.isMaxConnComponent_def _ A₀ ▸ ((G.mem_posWeakNodalDomains_iff x A₀).mp hp₀).1).1
    · exact (G.isMaxConnComponent_def _ A₀ ▸ ((G.mem_negWeakNodalDomains_iff x A₀).mp hn₀).1).1
  have hB₀_ne : B₀.Nonempty := by
    rcases Finset.mem_union.mp (G.weakNodalDomains_def x ▸ hB₀) with hp₀ | hn₀
    · exact (G.isMaxConnComponent_def _ B₀ ▸ ((G.mem_posWeakNodalDomains_iff x B₀).mp hp₀).1).1
    · exact (G.isMaxConnComponent_def _ B₀ ▸ ((G.mem_negWeakNodalDomains_iff x B₀).mp hn₀).1).1
  obtain ⟨u₁₀, hu₁₀⟩ := hA₀_ne
  obtain ⟨u₂₀, hu₂₀⟩ := hB₀_ne
  have hu₁₀_U₁ : u₁₀ ∈ U₁ := Finset.mem_biUnion.mpr ⟨A₀, hA₀_I, hu₁₀⟩
  have hu₂₀_U₂ : u₂₀ ∈ U₂ := Finset.mem_biUnion.mpr ⟨B₀, hB₀_J, hu₂₀⟩
  have hconn_eff := (@isConnected_iff_effectiveGraph_connected V _ _ G ⟨u₁₀⟩).mp hconn
  obtain ⟨wk⟩ := hconn_eff u₁₀ u₂₀
  have hex_cross : ∀ {a b : V}, G.effectiveGraph.Walk a b → a ∈ U₁ → b ∉ U₁ →
      ∃ u₁ ∈ U₁, ∃ u₂ ∉ U₁, G.effectiveGraph.Adj u₁ u₂ := by
    intro a b w_eff
    induction w_eff with
    | nil => intro ha hb; exact absurd ha hb
    | @cons a b c hab _ ih =>
      intro ha hc
      by_cases hb : b ∈ U₁
      · exact ih hb hc
      · exact ⟨a, ha, b, hb, hab⟩
  obtain ⟨u₁, hu₁_U₁, u₂, hu₂_notU₁, hadj⟩ :=
    hex_cross wk hu₁₀_U₁ (Finset.disjoint_right.mp hdisj_U hu₂₀_U₂)
  have hu₂_U₂ : u₂ ∈ U₂ := by
    have hmem : u₂ ∈ U₁ ∪ U₂ := hunion_U.symm ▸ Finset.mem_univ u₂
    exact (Finset.mem_union.mp hmem).resolve_left hu₂_notU₁
  obtain ⟨A, hAI, hu₁A⟩ := Finset.mem_biUnion.mp hu₁_U₁
  obtain ⟨B, hBJ, hu₂B⟩ := Finset.mem_biUnion.mp hu₂_U₂
  rcases Finset.mem_filter.mp hAI with ⟨hAw, hαA⟩
  rcases Finset.mem_filter.mp hBJ with ⟨hBw, hαB⟩
  have hAB : A ≠ B := fun h ↦ hαB (h ▸ hαA)
  obtain ⟨_, e, he, hins⟩ := G.effectiveGraph_adj.mp hadj
  have hu₁e : u₁ ∈ e := (G.edgeInseparable_def e u₁ u₂ ▸ hins).1
  let C := G.eComp e u₁
  have hCe : C ∈ e.image (G.eComp e) := Finset.mem_image.mpr ⟨u₁, hu₁e, rfl⟩
  have hCA : (C ∩ A).Nonempty := ⟨u₁, Finset.mem_inter.mpr ⟨G.self_mem_eComp hu₁e, hu₁A⟩⟩
  have hCB : (C ∩ B).Nonempty :=
    ⟨u₂, Finset.mem_inter.mpr ⟨(G.mem_eComp_iff hu₁e).mpr hins, hu₂B⟩⟩
  exact hαB ((hcoupled A B hAw hBw hAB (Or.inr ⟨e, he, C, hCe, hCA, hCB⟩)).symm.trans hαA)

/-- **Weak nodal domain Courant bound (`p > 1`)**: on any connected submodular hypergraph `G`, if
`1 < p`, `1 ≤ k`, and `(G.minimaxEigenvalue p k, x)` is a `△_p`-eigenpair, then `x` induces at most
`k` weak nodal domains: `(G.weakNodalDomains x).card ≤ k`. -/
theorem card_weakNodalDomains_le_of_isEigenpair (hconn : G.IsConnected) {p : ℝ} (hp : 1 < p)
    {k : ℕ} (hk : 1 ≤ k) {x : V → ℝ} (heig : G.IsEigenpair p (G.minimaxEigenvalue p k) x) :
    (G.weakNodalDomains x).card ≤ k := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let m := (G.weakNodalDomains x).card
  by_contra hgt
  have hk1_le_m : k + 1 ≤ m := by omega
  let W := G.weakNodalSpace x
  have hfinW : Module.finrank ℝ W = m := (G.finrank_weakNodalSpace x).2
  let Sx : Submodule ℝ (EuclideanSpace ℝ V) := Submodule.span ℝ {WithLp.toLp 2 x}
  let W' : Submodule ℝ (EuclideanSpace ℝ V) := W ⊓ Sxᗮ
  have hk_le_W' : k ≤ Module.finrank ℝ W' := by
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq W Sxᗮ
    have hsup_le : Module.finrank ℝ ↥(W ⊔ Sxᗮ) ≤ Fintype.card V := by
      simpa [finrank_euclideanSpace] using Submodule.finrank_le (W ⊔ Sxᗮ)
    have north_dim := Submodule.finrank_add_finrank_orthogonal Sx
    have hSx_le : Module.finrank ℝ Sx ≤ 1 := by
      classical
      simpa using finrank_span_le_card (R := ℝ) ({WithLp.toLp 2 x} : Set (EuclideanSpace ℝ V))
    rw [finrank_euclideanSpace] at north_dim
    change Module.finrank ℝ ↥(W ⊔ Sxᗮ) + Module.finrank ℝ W' =
      Module.finrank ℝ W + Module.finrank ℝ ↥Sxᗮ at hdim
    omega
  let A_star : Set (EuclideanSpace ℝ V) := (W' : Set (EuclideanSpace ℝ V)) ∩ G.lpMuSphereEuc p
  have hA_mem : A_star ∈ G.sphereGenusFamily p k :=
    G.sphereGenusFamily_anti hk_le_W' (G.subspace_inter_mem_sphereGenusFamily hp0 W')
  obtain ⟨z₀, hz₀⟩ := G.nonempty_of_mem_sphereGenusFamily hk hA_mem
  have hsup_le : sSup ((fun z : EuclideanSpace ℝ V ↦ G.pDirichlet p z.ofLp) '' A_star) ≤
      G.minimaxEigenvalue p k := by
    refine csSup_le ⟨G.pDirichlet p z₀.ofLp, z₀, hz₀, rfl⟩ ?_
    rintro _ ⟨z, ⟨hzW', hzS⟩, rfl⟩
    dsimp only
    have hle := G.pDirichlet_le_of_mem_weakNodalSpace hp.le heig hzW'.1
    have hpow1 : G.lpMuNormPow p z.ofLp = 1 :=
      (G.mem_lpMuSphere_iff_lpMuNormPow_eq_one hp0).mp hzS
    rw [hpow1, mul_one] at hle
    exact hle
  have hmin : sSup ((fun z : EuclideanSpace ℝ V ↦ G.pDirichlet p z.ofLp) '' A_star) =
      G.minimaxEigenvalue p k :=
    le_antisymm hsup_le (G.minimaxEigenvalue_le_sSup hp.le hk hA_mem)
  obtain ⟨y_euc, ⟨⟨hyW, hy_orth⟩, hyS⟩, hy_Q, _, _, hy_eig⟩ :=
    G.exists_isEigenpair_of_minimizingSet hp.le hk hA_mem hmin
  change y_euc ∈ G.weakNodalSpace x at hyW
  rw [weakNodalSpace_def] at hyW
  obtain ⟨α, _, hy_ofLp⟩ := exists_coeff_of_mem_span_restrictVec x (G.weakNodalDomains x) hyW
  have hy_norm1 : G.lpMuNormPow p y_euc.ofLp = 1 :=
    (G.mem_lpMuSphere_iff_lpMuNormPow_eq_one hp0).mp hyS
  have hQp_eq : G.pDirichlet p (∑ A ∈ G.weakNodalDomains x, α A • restrictVec x A) =
      G.minimaxEigenvalue p k *
        G.lpMuNormPow p (∑ A ∈ G.weakNodalDomains x, α A • restrictVec x A) := by
    rw [← hy_ofLp, hy_Q, hy_norm1, mul_one]
  have hm_pos : 0 < (G.weakNodalDomains x).card := by omega
  obtain ⟨A₀, hA₀⟩ := Finset.card_pos.mp hm_pos
  have hconst_α : ∀ B ∈ G.weakNodalDomains x, α B = α A₀ := fun B hB ↦
    (G.eq_const_on_weakNodalDomains hp hconn heig (hy_ofLp ▸ hy_eig) hQp_eq hA₀ hB).symm
  have hy_span : y_euc = α A₀ • WithLp.toLp 2 x := by
    ext v
    change y_euc.ofLp v = α A₀ * x v
    have hx_v : x v = (∑ B ∈ G.weakNodalDomains x, restrictVec x B) v := by
      rw [G.sum_restrictVec_weakNodalDomains x]
    rw [hy_ofLp, hx_v, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun B hB ↦ by simp [Pi.smul_apply, smul_eq_mul, hconst_α B hB]
  have hy_in_Sx : y_euc ∈ Sx := by
    rw [hy_span]
    exact Submodule.smul_mem Sx _ (Submodule.subset_span (Set.mem_singleton _))
  have hin0 : ⟪y_euc, y_euc⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal hy_in_Sx hy_orth
  have hy0 : y_euc = 0 := real_inner_self_nonpos.mp hin0.le
  exact G.ne_zero_of_mem_lpMuSphere hp0 hyS (by simp [hy0])

/-- **Exact two weak nodal domains for `λ_2^{(p)}`-eigenvectors (`p > 1`)**: on any connected
submodular hypergraph with `[Nontrivial V]` and `1 < p`, every eigenvector `x` associated with
`G.minimaxEigenvalue p 2` has `(G.weakNodalDomains x).card = 2`. -/
theorem card_weakNodalDomains_eq_two_of_second_eigenpair [Nontrivial V] (hconn : G.IsConnected)
    {p : ℝ} (hp : 1 < p) {x : V → ℝ} (heig : G.IsEigenpair p (G.minimaxEigenvalue p 2) x) :
    (G.weakNodalDomains x).card = 2 := by
  have hlam2_pos := G.minimaxEigenvalue_two_pos_of_isConnected hconn hp.le
  have hnc : ¬∃ c : ℝ, x = fun _ ↦ c := by
    rintro ⟨c, rfl⟩
    have hc_ne : c ≠ 0 := fun h0 ↦ (G.isEigenpair_def _ _ _ ▸ heig).1 (by ext v; simp [h0])
    have heig0 : G.IsEigenpair p 0 (fun _ : V ↦ c) := G.isEigenpair_zero_const hc_ne
    have hr1 := G.rayleigh_eq_of_isEigenpair hp.le heig
    have hr0 := G.rayleigh_eq_of_isEigenpair hp.le heig0
    linarith
  exact le_antisymm (G.card_weakNodalDomains_le_of_isEigenpair hconn hp (by omega) heig)
    (G.two_le_card_weakNodalDomains_of_one_lt hconn hp heig hnc)

/-- **Exact two strong nodal domains for simple `λ_2^{(p)}`-eigenvectors (`p > 1`)**: on any
connected submodular hypergraph with `[Nontrivial V]` and `1 < p`, if `λ_2^{(p)}` is simple
(`3 ≤ Fintype.card V → λ_2^{(p)} < λ_3^{(p)}`), then every `λ_2^{(p)}`-eigenvector `x` has
`(G.strongNodalDomains x).card = 2`. -/
theorem card_strongNodalDomains_eq_two_of_second_eigenpair [Nontrivial V] (hconn : G.IsConnected)
    {p : ℝ} (hp : 1 < p) {x : V → ℝ} (heig : G.IsEigenpair p (G.minimaxEigenvalue p 2) x)
    (hsimple : 3 ≤ Fintype.card V → G.minimaxEigenvalue p 2 < G.minimaxEigenvalue p 3) :
    (G.strongNodalDomains x).card = 2 := by
  have hlam2_pos := G.minimaxEigenvalue_two_pos_of_isConnected hconn hp.le
  have hnc : ¬∃ c : ℝ, x = fun _ ↦ c := by
    rintro ⟨c, rfl⟩
    have hc_ne : c ≠ 0 := fun h0 ↦ (G.isEigenpair_def _ _ _ ▸ heig).1 (by ext v; simp [h0])
    have heig0 : G.IsEigenpair p 0 (fun _ : V ↦ c) := G.isEigenpair_zero_const hc_ne
    have hr1 := G.rayleigh_eq_of_isEigenpair hp.le heig
    have hr0 := G.rayleigh_eq_of_isEigenpair hp.le heig0
    linarith
  have hle := G.card_strongNodalDomains_le_of_isEigenpair hp.le (k := 2) (r := 1)
    (by omega) le_rfl heig (by simpa using hsimple)
  exact le_antisymm (by simpa using hle)
    (G.two_le_card_strongNodalDomains_of_one_lt hconn hp heig hnc)

end WeakNodalCourant

end SubmodularHypergraph
