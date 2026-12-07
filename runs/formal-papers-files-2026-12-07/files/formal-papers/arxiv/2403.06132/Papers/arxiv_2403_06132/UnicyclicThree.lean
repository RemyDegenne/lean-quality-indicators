module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Musawi, S. H. Jafari, "Connectivity
   of $3$-distance graphs", arXiv:2403.06132v1, https://arxiv.org/abs/2403.06132v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_06132.C3Patterns

import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic.Linarith

/-!
# Characterization of $C_3$-Unicyclic Graphs with Connected $3$-Distance Graph

Formalization under standard Lean axioms of the complete characterization of finite
$C_3$-unicyclic graphs whose $3$-distance graph is connected from S. R. Musawi and S. H. Jafari,
*Connectivity of $3$-distance graphs* (`arXiv:2403.06132v1`).

## Main declarations

- $C_3$-unicyclic characterization: `distGraph_three_connected_c3_iff`.

## Source correspondence

Section 2 (`main.tex`, lines 507–558):
- `\label{the216}` (lines 510–558): `distGraph_three_connected_c3_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_06132

open SimpleGraph

/-! ### 1. Complete Characterization of $C_3$-Unicyclic Graphs -/

section UnicyclicC3Characterization

private def rotC3 (k : Fin 3) : cycleGraph 3 ≃g cycleGraph 3 where
  toEquiv := Equiv.addRight k
  map_rel_iff' := fun {a b} ↦ by
    simp only [Equiv.coe_addRight, cycleGraph_adj', add_sub_add_right_eq_sub]

private def swapC3 : cycleGraph 3 ≃g cycleGraph 3 where
  toEquiv := Equiv.neg _
  map_rel_iff' := fun {a b} ↦ by fin_cases a <;> fin_cases b <;> decide

private def swap01C3 : cycleGraph 3 ≃g cycleGraph 3 where
  toEquiv :=
    { toFun := ![1, 0, 2]
      invFun := ![1, 0, 2]
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  map_rel_iff' := fun {a b} ↦ by fin_cases a <;> fin_cases b <;> decide

private lemma c3_card_cycleNeighbors_eq_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [DecidablePred (· ∈ cycleVerts G)]
    (hG : G.IsUnicyclic) (fc : cycleGraph 3 ↪g G) (i : Fin 3) :
    ((G.neighborFinset (fc i)).filter (· ∈ cycleVerts G)).card = 2 := by
  have hdeg2 := cycleGraph_degree_three_le (n := 0) (v := i)
  rw [← hdeg2, ← card_neighborFinset_eq_degree]; symm
  refine Finset.card_bij (fun (j : Fin 3) _ ↦ fc j) (fun j hj ↦ ?_)
    (fun _ _ _ _ hab ↦ fc.injective hab) (fun v hv ↦ ?_)
  · rw [Finset.mem_filter, mem_neighborFinset, cycleVerts_eq_range_cycleEmbedding hG (n := 0) fc]
    exact ⟨fc.map_rel_iff.mpr ((mem_neighborFinset _ i j).mp hj), j, rfl⟩
  · rw [Finset.mem_filter, mem_neighborFinset, cycleVerts_eq_range_cycleEmbedding hG (n := 0) fc]
      at hv
    obtain ⟨hadj, j, rfl⟩ := hv
    exact ⟨j, (mem_neighborFinset _ i j).mpr (fc.map_rel_iff.mp hadj), rfl⟩

private lemma c3_unique_offCycle_neighbor {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (fc : cycleGraph 3 ↪g G) {i : Fin 3} (hdeg : G.degree (fc i) = 3)
    {w₀ v : V} (hw₀_not : w₀ ∉ cycleVerts G) (hw₀_adj : G.Adj (fc i) w₀)
    (hv_not : v ∉ cycleVerts G) (hv_adj : G.Adj (fc i) v) : v = w₀ := by
  classical
  have hpart := (Finset.card_filter_add_card_filter_not
    (p := fun z ↦ z ∈ cycleVerts G) (s := G.neighborFinset (fc i))).symm
  rw [card_neighborFinset_eq_degree, hdeg, c3_card_cycleNeighbors_eq_two hG fc i] at hpart
  have hcard1 : ((G.neighborFinset (fc i)).filter (· ∉ cycleVerts G)).card = 1 := by omega
  exact Finset.card_le_one.mp hcard1.le v
    (Finset.mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr hv_adj, hv_not⟩) w₀
    (Finset.mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr hw₀_adj, hw₀_not⟩)

private lemma c3_dist_w_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (fc : cycleGraph 3 ↪g G) {i : Fin 3} (hdeg : G.degree (fc i) = 3)
    {w₀ z : V} (hw₀_not : w₀ ∉ cycleVerts G) (hw₀_adj : G.Adj (fc i) w₀)
    (hz_ne : z ≠ fc i) (hzp : unicyclicProj hG z = fc i) :
    G.dist w₀ z + 1 = G.dist z (fc i) := by
  have hCV := mem_cycleVerts_cycleEmbedding hG (n := 0) fc
  have hw₀p := (offCycle_neighbor_proj_and_dist hG (hCV i) hw₀_not hw₀_adj).1
  have hr := (reachable_deleteEdges_cycleEdges_iff hG).mpr
    ((unicyclicProj_eq_self_of_mem hG (hCV i)).trans hzp.symm)
  obtain ⟨q, hq, hqlen⟩ := hr.exists_path_of_dist
  cases q with
  | nil => exact absurd rfl hz_ne.symm
  | @cons _ b _ hfb q' =>
    have hq1_adj : G.Adj (fc i) b := (deleteEdges_adj.mp hfb).1
    have hq1_proj : unicyclicProj hG b = fc i :=
      ((reachable_deleteEdges_cycleEdges_iff hG).mp hfb.reachable).symm.trans
        (unicyclicProj_eq_self_of_mem hG (hCV i))
    have hq1_not : b ∉ cycleVerts G := fun hC ↦
      hfb.ne ((unicyclicProj_eq_self_of_mem hG hC).symm.trans hq1_proj).symm
    have hq1_eq : b = w₀ := c3_unique_offCycle_neighbor hG fc hdeg hw₀_not hw₀_adj hq1_not hq1_adj
    subst hq1_eq
    have hq'_path : q'.IsPath := (Walk.cons_isPath_iff hfb q').mp hq |>.1
    obtain ⟨qt, hqt, hqt_len⟩ := q'.reachable.exists_path_of_dist
    have hqt_eq : q' = qt := Subtype.mk.inj
      (((deleteEdges_cycleEdges_isAcyclic G).subsingleton_path b z).elim
        ⟨q', hq'_path⟩ ⟨qt, hqt⟩)
    rw [unicyclic_dist_eq_of_proj_eq hG (hw₀p.trans hzp.symm),
      SimpleGraph.dist_comm (G := G) (u := z) (v := fc i),
      unicyclic_dist_eq_of_proj_eq hG ((unicyclicProj_eq_self_of_mem hG (hCV i)).trans hzp.symm),
      ← hqt_len, ← hqt_eq, ← hqlen, Walk.length_cons]

private lemma c3_two_short_fibers_htGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (fc : cycleGraph 3 ↪g G) (hD3 : (G.distGraph 3).Connected)
    (hdeg_le : G.degree (fc 1) ≤ G.degree (fc 2))
    (hleaf1 : ∀ v : V, unicyclicProj hG v = fc 1 → G.dist v (fc 1) ≤ 1)
    (hleaf2 : ∀ v : V, unicyclicProj hG v = fc 2 → G.dist v (fc 2) ≤ 1) :
    ∃ k : ℕ, HasThreeInducedCopy (htGraph (3 * k + 1)) G ∨
      HasThreeInducedCopy (htGraph (3 * k + 2)) G := by
  classical
  have hCV := mem_cycleVerts_cycleEmbedding hG (n := 0) fc
  have hc01 : G.dist (fc 0) (fc 1) = 1 := dist_eq_one_iff_adj.mpr (fc.map_rel_iff.mpr (by decide))
  have hc02 : G.dist (fc 0) (fc 2) = 1 := dist_eq_one_iff_adj.mpr (fc.map_rel_iff.mpr (by decide))
  have hc12 : G.dist (fc 1) (fc 2) = 1 := dist_eq_one_iff_adj.mpr (fc.map_rel_iff.mpr (by decide))
  let H : G.Subgraph := (⊤ : G.Subgraph).induce {v : V | unicyclicProj hG v ≠ fc 1}
  obtain ⟨hTree, hDistEq, hInd⟩ := deleteProjFiber_isTree_and_isometric hG (by omega : 0 ≤ 1) fc 1
  have hMemH : ∀ {v : V}, unicyclicProj hG v ≠ fc 1 → v ∈ H.verts := fun h ↦ by simpa [H] using h
  have hf0_m : fc 0 ∈ H.verts := hMemH (by
    rw [unicyclicProj_eq_self_of_mem hG (hCV 0)]; exact fc.injective.ne (by decide))
  have hf2_m : fc 2 ∈ H.verts := hMemH (by
    rw [unicyclicProj_eq_self_of_mem hG (hCV 2)]; exact fc.injective.ne (by decide))
  let _ : Nontrivial H.verts :=
    ⟨⟨fc 0, hf0_m⟩, ⟨fc 2, hf2_m⟩, fun h ↦ fc.injective.ne (by decide) (Subtype.mk.inj h)⟩
  have hdeg0 : 3 ≤ G.degree (fc 0) := by
    have h2 := two_le_degree_cycleEmbedding (n := 0) fc 0
    by_contra hlt
    have hdeg0_2 : G.degree (fc 0) = 2 := by omega
    obtain ⟨y, hy⟩ : ∃ y : V, (G.distGraph 3).Adj (fc 0) y := by
      have step_ne : ∀ {u v : V} (p : (G.distGraph 3).Walk u v), u ≠ v →
          ∃ y : V, (G.distGraph 3).Adj u y := by
        intro u v p huv; cases p with
        | nil => exact False.elim (huv rfl)
        | cons hadj _ => exact ⟨_, hadj⟩
      exact step_ne (hD3 (fc 0) (fc 1)).some (fc.injective.ne (by decide))
    have hd3 : G.dist (fc 0) y = 3 := (hG.1.distGraph_adj_iff_of_pos (by omega)).mp hy
    obtain ⟨iy, hiy⟩ := exists_index_of_mem_cycleVerts hG (n := 0) fc
      (unicyclicProj_mem_cycleVerts hG y)
    fin_cases iy
    · have := (projFiber_eq_singleton_of_degree_eq_two hG (n := 0) fc hdeg0_2).mp hiy.symm
      subst this; simp at hd3
    · have heq := unicyclic_dist_eq_of_proj_ne hG (u := fc 0) (v := y) (by
        rw [unicyclicProj_eq_self_of_mem hG (hCV 0), ← hiy]; exact fc.injective.ne (by decide))
      rw [unicyclicProj_eq_self_of_mem hG (hCV 0), SimpleGraph.dist_self, zero_add, ← hiy] at heq
      have h1 := hleaf1 y hiy.symm
      change G.dist y (fc 1) ≤ 1 at h1
      change G.dist (fc 0) y = G.dist (fc 0) (fc 1) + G.dist y (fc 1) at heq
      omega
    · have heq := unicyclic_dist_eq_of_proj_ne hG (u := fc 0) (v := y) (by
        rw [unicyclicProj_eq_self_of_mem hG (hCV 0), ← hiy]; exact fc.injective.ne (by decide))
      rw [unicyclicProj_eq_self_of_mem hG (hCV 0), SimpleGraph.dist_self, zero_add, ← hiy] at heq
      have h2' := hleaf2 y hiy.symm
      change G.dist y (fc 2) ≤ 1 at h2'
      change G.dist (fc 0) y = G.dist (fc 0) (fc 2) + G.dist y (fc 2) at heq
      omega
  obtain ⟨z₀, hz₀_not, hz₀_adj⟩ :=
    (exists_offCycle_neighbor_iff_three_le_degree hG (n := 0) fc 0).mpr hdeg0
  obtain ⟨hz₀p, hz₀d⟩ := offCycle_neighbor_proj_and_dist hG (hCV 0) hz₀_not hz₀_adj
  have hz₀_m : z₀ ∈ H.verts := hMemH (by rw [hz₀p]; exact fc.injective.ne (by decide))
  have adjH : ∀ {u v : H.verts}, G.dist u.1 v.1 = 3 → (H.coe.distGraph 3).Adj u v := fun h ↦
    (hTree.connected.distGraph_adj_iff_of_pos (by omega)).mpr ((hDistEq _ _).trans h)
  have hfc1_step : ∀ b : V, G.dist (fc 1) b = 3 →
      ∃ hb : b ∈ H.verts, (H.coe.distGraph 3).Reachable ⟨fc 2, hf2_m⟩ ⟨b, hb⟩ := by
    intro b hdb
    obtain ⟨ib, hib⟩ := exists_index_of_mem_cycleVerts hG (n := 0) fc
      (unicyclicProj_mem_cycleVerts hG b)
    fin_cases ib
    · have hb_m : b ∈ H.verts := hMemH (by rw [← hib]; exact fc.injective.ne (by decide))
      have heq1 := unicyclic_dist_eq_of_proj_ne hG (u := fc 1) (v := b) (by
        rw [unicyclicProj_eq_self_of_mem hG (hCV 1), ← hib]; exact fc.injective.ne (by decide))
      have heq2 := unicyclic_dist_eq_of_proj_ne hG (u := fc 2) (v := b) (by
        rw [unicyclicProj_eq_self_of_mem hG (hCV 2), ← hib]; exact fc.injective.ne (by decide))
      rw [unicyclicProj_eq_self_of_mem hG (hCV 1), SimpleGraph.dist_self, zero_add, ← hib] at heq1
      rw [unicyclicProj_eq_self_of_mem hG (hCV 2), SimpleGraph.dist_self, zero_add, ← hib] at heq2
      have hc10 : G.dist (fc 1) (fc 0) = 1 := by rw [SimpleGraph.dist_comm]; exact hc01
      have hc20 : G.dist (fc 2) (fc 0) = 1 := by rw [SimpleGraph.dist_comm]; exact hc02
      refine ⟨hb_m, (adjH ?_).reachable⟩
      change G.dist (fc 2) b = 3
      change G.dist (fc 1) b = G.dist (fc 1) (fc 0) + G.dist b (fc 0) at heq1
      change G.dist (fc 2) b = G.dist (fc 2) (fc 0) + G.dist b (fc 0) at heq2
      omega
    · have h1 := hleaf1 b hib.symm
      rw [SimpleGraph.dist_comm] at hdb
      change G.dist b (fc 1) ≤ 1 at h1; omega
    · have heq1 := unicyclic_dist_eq_of_proj_ne hG (u := fc 1) (v := b) (by
        rw [unicyclicProj_eq_self_of_mem hG (hCV 1), ← hib]; exact fc.injective.ne (by decide))
      rw [unicyclicProj_eq_self_of_mem hG (hCV 1), SimpleGraph.dist_self, zero_add, ← hib] at heq1
      have h2 := hleaf2 b hib.symm
      change G.dist b (fc 2) ≤ 1 at h2
      change G.dist (fc 1) b = G.dist (fc 1) (fc 2) + G.dist b (fc 2) at heq1
      omega
  have hD3H : (H.coe.distGraph 3).Connected := by
    by_cases hdeg1 : 3 ≤ G.degree (fc 1)
    · obtain ⟨y₂, hy₂_not, hy₂_adj⟩ :=
        (exists_offCycle_neighbor_iff_three_le_degree hG (n := 0) fc 2).mpr (by omega)
      obtain ⟨hy₂p, hy₂d⟩ := offCycle_neighbor_proj_and_dist hG (hCV 2) hy₂_not hy₂_adj
      have hy₂_m : y₂ ∈ H.verts := hMemH (by rw [hy₂p]; exact fc.injective.ne (by decide))
      let π : V → H.verts := fun v ↦
        if hv : unicyclicProj hG v ≠ fc 1 then ⟨v, hMemH hv⟩
        else if v = fc 1 then ⟨fc 2, hf2_m⟩ else ⟨y₂, hy₂_m⟩
      have hπ_mem : ∀ {v : V} (hm : v ∈ H.verts), π v = ⟨v, hm⟩ := fun {v} hm ↦ by
        have hv : unicyclicProj hG v ≠ fc 1 := by simpa [H] using hm
        exact Subtype.ext (by dsimp only [π]; split_ifs; rfl)
      have hπ_id : ∀ x : H.verts, π x.1 = x := fun x ↦ hπ_mem x.2
      have hk1_step : ∀ a b : V, unicyclicProj hG a = fc 1 → a ≠ fc 1 → G.dist a b = 3 →
          ∃ hb : b ∈ H.verts, (H.coe.distGraph 3).Reachable ⟨y₂, hy₂_m⟩ ⟨b, hb⟩ := by
        intro a b hap ha_ne hdab
        have ha1 : G.dist a (fc 1) = 1 := by
          have := hleaf1 a hap; have := hG.1.pos_dist_of_ne ha_ne; omega
        obtain ⟨ib, hib⟩ := exists_index_of_mem_cycleVerts hG (n := 0) fc
          (unicyclicProj_mem_cycleVerts hG b)
        fin_cases ib
        · have hb_m : b ∈ H.verts := hMemH (by rw [← hib]; exact fc.injective.ne (by decide))
          have heqa := unicyclic_dist_eq_of_proj_ne hG (u := a) (v := b) (by
            rw [hap, ← hib]; exact fc.injective.ne (by decide))
          have heqy := unicyclic_dist_eq_of_proj_ne hG (u := y₂) (v := b) (by
            rw [hy₂p, ← hib]; exact fc.injective.ne (by decide))
          rw [hap, ha1, ← hib] at heqa
          rw [hy₂p, hy₂d, ← hib] at heqy
          have hc10 : G.dist (fc 1) (fc 0) = 1 := by rw [SimpleGraph.dist_comm]; exact hc01
          have hc20 : G.dist (fc 2) (fc 0) = 1 := by rw [SimpleGraph.dist_comm]; exact hc02
          refine ⟨hb_m, (adjH ?_).reachable⟩
          change G.dist y₂ b = 3
          change G.dist a b = 1 + G.dist (fc 1) (fc 0) + G.dist b (fc 0) at heqa
          change G.dist y₂ b = 1 + G.dist (fc 2) (fc 0) + G.dist b (fc 0) at heqy
          omega
        · have h1 := hleaf1 b hib.symm
          have htri := hG.1.dist_triangle (u := a) (v := fc 1) (w := b)
          rw [SimpleGraph.dist_comm (G := G) (u := fc 1) (v := b)] at htri
          change G.dist b (fc 1) ≤ 1 at h1; omega
        · have hb_m : b ∈ H.verts := hMemH (by rw [← hib]; exact fc.injective.ne (by decide))
          have heqa := unicyclic_dist_eq_of_proj_ne hG (u := a) (v := b) (by
            rw [hap, ← hib]; exact fc.injective.ne (by decide))
          rw [hap, ha1, ← hib] at heqa
          change G.dist a b = 1 + G.dist (fc 1) (fc 2) + G.dist b (fc 2) at heqa
          have hb2 : G.dist b (fc 2) = 1 := by omega
          have hyz : G.dist y₂ z₀ = 3 := by
            rw [unicyclic_dist_eq_of_proj_ne hG (by
              rw [hy₂p, hz₀p]; exact fc.injective.ne (by decide)), hy₂p, hy₂d, hz₀p, hz₀d,
              SimpleGraph.dist_comm (G := G) (u := fc 2) (v := fc 0), hc02]
          have hzb : G.dist z₀ b = 3 := by
            have hbp : unicyclicProj hG b = fc 2 := hib.symm
            rw [unicyclic_dist_eq_of_proj_ne hG (by
              rw [hz₀p, hbp]; exact fc.injective.ne (by decide)), hz₀p, hz₀d, hbp, hb2, hc02]
          exact ⟨hb_m, (adjH (u := ⟨y₂, hy₂_m⟩) (v := ⟨z₀, hz₀_m⟩) hyz).reachable.trans
            (adjH (u := ⟨z₀, hz₀_m⟩) (v := ⟨b, hb_m⟩) hzb).reachable⟩
      have hπ_step : ∀ {a b : V}, (G.distGraph 3).Adj a b →
          (H.coe.distGraph 3).Reachable (π a) (π b) := by
        have one_side : ∀ a b : V, unicyclicProj hG a = fc 1 → G.dist a b = 3 →
            (H.coe.distGraph 3).Reachable (π a) (π b) := by
          intro a b hap hdab
          have ha_not : ¬(unicyclicProj hG a ≠ fc 1) := not_not.mpr hap
          by_cases ha1 : a = fc 1
          · subst ha1
            obtain ⟨hb_m, hreach⟩ := hfc1_step b hdab
            have hπa : π (fc 1) = ⟨fc 2, hf2_m⟩ := by
              dsimp only [π]; simp only [ha_not, ↓reduceDIte, ↓reduceIte]
            rw [hπa, hπ_mem hb_m]; exact hreach
          · obtain ⟨hb_m, hreach⟩ := hk1_step a b hap ha1 hdab
            have hπa : π a = ⟨y₂, hy₂_m⟩ := by
              dsimp only [π]; simp only [ha_not, ha1, ↓reduceDIte, ↓reduceIte]
            rw [hπa, hπ_mem hb_m]; exact hreach
        intro a b hab
        have hdab : G.dist a b = 3 := (hG.1.distGraph_adj_iff_of_pos (by omega)).mp hab
        by_cases ha : unicyclicProj hG a ≠ fc 1
        · by_cases hb : unicyclicProj hG b ≠ fc 1
          · rw [hπ_mem (hMemH ha), hπ_mem (hMemH hb)]
            exact (adjH (u := ⟨a, hMemH ha⟩) (v := ⟨b, hMemH hb⟩) hdab).reachable
          · exact (one_side b a (not_not.mp hb) (by rw [SimpleGraph.dist_comm]; exact hdab)).symm
        · exact one_side a b (not_not.mp ha) hdab
      have hπ_walk : ∀ {a b : V}, (G.distGraph 3).Walk a b →
          (H.coe.distGraph 3).Reachable (π a) (π b) := by
        intro a b w; induction w with
        | nil => exact Reachable.refl _
        | cons hadj _ ih => exact (hπ_step hadj).trans ih
      exact ⟨fun x y ↦ by rw [← hπ_id x, ← hπ_id y]; exact hπ_walk (hD3 x.1 y.1).some⟩
    · have h2 := two_le_degree_cycleEmbedding (n := 0) fc 1
      have hdeg1_2 : G.degree (fc 1) = 2 := by omega
      let π : V → H.verts := fun v ↦
        if hv : unicyclicProj hG v ≠ fc 1 then ⟨v, hMemH hv⟩ else ⟨fc 2, hf2_m⟩
      have hπ_mem : ∀ {v : V} (hm : v ∈ H.verts), π v = ⟨v, hm⟩ := fun {v} hm ↦ by
        have hv : unicyclicProj hG v ≠ fc 1 := by simpa [H] using hm
        exact Subtype.ext (by dsimp only [π]; split_ifs; rfl)
      have hπ_id : ∀ x : H.verts, π x.1 = x := fun x ↦ hπ_mem x.2
      have hπ_step : ∀ {a b : V}, (G.distGraph 3).Adj a b →
          (H.coe.distGraph 3).Reachable (π a) (π b) := by
        have one_side : ∀ a b : V, ¬(unicyclicProj hG a ≠ fc 1) → G.dist a b = 3 →
            (H.coe.distGraph 3).Reachable (π a) (π b) := by
          intro a b ha hdab
          have ha_eq : a = fc 1 :=
            (projFiber_eq_singleton_of_degree_eq_two hG (n := 0) fc hdeg1_2).mp (not_not.mp ha)
          subst ha_eq
          obtain ⟨hb_m, hreach⟩ := hfc1_step b hdab
          have hπa : π (fc 1) = ⟨fc 2, hf2_m⟩ := by
            dsimp only [π]; simp only [ha, ↓reduceDIte]
          rw [hπa, hπ_mem hb_m]; exact hreach
        intro a b hab
        have hdab : G.dist a b = 3 := (hG.1.distGraph_adj_iff_of_pos (by omega)).mp hab
        by_cases ha : unicyclicProj hG a ≠ fc 1
        · by_cases hb : unicyclicProj hG b ≠ fc 1
          · rw [hπ_mem (hMemH ha), hπ_mem (hMemH hb)]
            exact (adjH (u := ⟨a, hMemH ha⟩) (v := ⟨b, hMemH hb⟩) hdab).reachable
          · exact (one_side b a hb (by rw [SimpleGraph.dist_comm]; exact hdab)).symm
        · exact one_side a b ha hdab
      have hπ_walk : ∀ {a b : V}, (G.distGraph 3).Walk a b →
          (H.coe.distGraph 3).Reachable (π a) (π b) := by
        intro a b w; induction w with
        | nil => exact Reachable.refl _
        | cons hadj _ ih => exact (hπ_step hadj).trans ih
      exact ⟨fun x y ↦ by rw [← hπ_id x, ← hπ_id y]; exact hπ_walk (hD3 x.1 y.1).some⟩
  obtain ⟨k, hk | hk⟩ := hasThreeInducedCopy_htGraph_of_isTree_connected hTree hD3H
  · exact ⟨k, Or.inl (hInd.hasThreeInducedCopy hk)⟩
  · exact ⟨k, Or.inr (hInd.hasThreeInducedCopy hk)⟩

private lemma c3_copy_c3F1Graph_of_four_le_degree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (fc : cycleGraph 3 ↪g G) (hdeg4 : 4 ≤ G.degree (fc 0))
    (hdeep0 : ∃ a b : V, a ∉ cycleVerts G ∧ G.Adj (fc 0) a ∧ b ≠ fc 0 ∧ G.Adj a b)
    (hdeep1 : ∃ a b : V, a ∉ cycleVerts G ∧ G.Adj (fc 1) a ∧ b ≠ fc 1 ∧ G.Adj a b) :
    HasThreeInducedCopy c3F1Graph G := by
  classical
  have hCV := mem_cycleVerts_cycleEmbedding hG (n := 0) fc
  obtain ⟨a₀, b₀, ha₀_not, ha₀_adj, hb₀_ne, hab₀⟩ := hdeep0
  obtain ⟨a₁, b₁, ha₁_not, ha₁_adj, hb₁_ne, hab₁⟩ := hdeep1
  obtain ⟨ha₀p, ha₀d, hb₀p, hb₀d⟩ :=
    offCycle_two_step_proj_and_dist hG (hCV 0) ha₀_not ha₀_adj hb₀_ne hab₀
  obtain ⟨ha₁p, ha₁d, hb₁p, hb₁d⟩ :=
    offCycle_two_step_proj_and_dist hG (hCV 1) ha₁_not ha₁_adj hb₁_ne hab₁
  -- Since `4 ≤ G.degree (fc 0)` and only `2` neighbors of `fc 0` lie on the cycle, there are at
  -- least `2` off-cycle neighbors of `fc 0`, so one of them `c₀ ≠ a₀`!
  have hex_c₀ : ∃ c₀ : V, c₀ ∉ cycleVerts G ∧ G.Adj (fc 0) c₀ ∧ c₀ ≠ a₀ := by
    have hpart := (Finset.card_filter_add_card_filter_not
      (p := fun z ↦ z ∈ cycleVerts G) (s := G.neighborFinset (fc 0))).symm
    rw [card_neighborFinset_eq_degree, c3_card_cycleNeighbors_eq_two hG fc 0] at hpart
    have h2 : 1 < ((G.neighborFinset (fc 0)).filter (· ∉ cycleVerts G)).card := by omega
    obtain ⟨c₀, hc₀_mem, hc₀_ne⟩ := Finset.exists_mem_ne h2 a₀
    rw [Finset.mem_filter, mem_neighborFinset] at hc₀_mem
    exact ⟨c₀, hc₀_mem.2, hc₀_mem.1, hc₀_ne⟩
  obtain ⟨c₀, hc₀_not, hc₀_adj, hc₀_ne_a₀⟩ := hex_c₀
  obtain ⟨hc₀p, hc₀d⟩ := offCycle_neighbor_proj_and_dist hG (hCV 0) hc₀_not hc₀_adj
  let g : Fin 8 → V := ![fc 1, fc 0, fc 2, a₁, b₁, a₀, b₀, c₀]
  have g_adj : ∀ {u v : Fin 8}, c3F1Graph.Adj u v → G.Adj (g u) (g v) := by
    intro u v huv
    rw [c3F1Graph_adj, pairAdjBool_iff, c3F1Pairs_def] at huv
    simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at huv
    rcases huv with ⟨p, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, hp⟩ <;>
      rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fc.map_rel_iff.mpr (by decide)
    · exact fc.map_rel_iff.mpr (by decide)
    · exact fc.map_rel_iff.mpr (by decide)
    · exact fc.map_rel_iff.mpr (by decide)
    · exact fc.map_rel_iff.mpr (by decide)
    · exact fc.map_rel_iff.mpr (by decide)
    · exact ha₁_adj
    · exact ha₁_adj.symm
    · exact hab₁
    · exact hab₁.symm
    · exact ha₀_adj
    · exact ha₀_adj.symm
    · exact hab₀
    · exact hab₀.symm
    · exact hc₀_adj
    · exact hc₀_adj.symm
  have g_inj : Function.Injective g := by
    let idx : Fin 8 → Fin 3 × ℕ :=
      ![(1, 0), (0, 0), (2, 0), (1, 1), (1, 2), (0, 1), (0, 2), (0, 1)]
    have hSpec : ∀ i : Fin 8, unicyclicProj hG (g i) = fc (idx i).1 ∧
        G.dist (g i) (fc (idx i).1) = (idx i).2 := fun i ↦ by
      fin_cases i <;> simp [g, idx, unicyclicProj_eq_self_of_mem hG (hCV _),
        ha₀p, ha₀d, hb₀p, hb₀d, ha₁p, ha₁d, hb₁p, hb₁d, hc₀p, hc₀d]
    intro i j hij
    have hfst : (idx i).1 = (idx j).1 := fc.injective (by rw [← (hSpec i).1, hij, (hSpec j).1])
    have hsnd : (idx i).2 = (idx j).2 := by rw [← (hSpec i).2, hij, hfst, (hSpec j).2]
    by_cases h57 : (i = 5 ∧ j = 7) ∨ (i = 7 ∧ j = 5)
    · rcases h57 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact False.elim (hc₀_ne_a₀ hij.symm)
      · exact False.elim (hc₀_ne_a₀ hij)
    · have hidx_eq : idx i = idx j := Prod.ext hfst hsnd
      clear hij hfst hsnd hSpec
      revert h57 hidx_eq; revert i j; decide
  exact hasThreeInducedCopy_of_unicyclic_copy c3F1Graph_isUnicyclic hG
    ⟨⟨g, fun {u v} huv ↦ g_adj huv⟩, g_inj⟩

private lemma c3_offCycle_adj_not_cycleEdges {V : Type*}
    {G : SimpleGraph V} {x z : V}
    (hx_not : x ∉ cycleVerts G) (hz_adj : G.Adj x z) :
    (G.deleteEdges (cycleEdges G)).Adj x z :=
  deleteEdges_adj.mpr ⟨hz_adj, fun ⟨u, c, hc, hec⟩ ↦
    hx_not ⟨u, c, hc, c.fst_mem_support_of_mem_edges hec⟩⟩

private lemma acyclic_dist_eq_length_of_isPath {V : Type*} {F : SimpleGraph V}
    (hF : F.IsAcyclic) {u v : V} {p : F.Walk u v} (hp : p.IsPath) :
    F.dist u v = p.length := by
  obtain ⟨q, hq, hqlen⟩ := p.reachable.exists_path_of_dist
  exact hqlen.symm.trans (congrArg Walk.length
    (Subtype.mk.inj ((hF.subsingleton_path u v).elim ⟨q, hq⟩ ⟨p, hp⟩)))

private lemma c3_innerNode_gives_c3FtGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (fc : cycleGraph 3 ↪g G)
    (hdeep1 : ∃ a b : V, a ∉ cycleVerts G ∧ G.Adj (fc 1) a ∧ b ≠ fc 1 ∧ G.Adj a b)
    {u : V} (hu_not : u ∉ cycleVerts G) (hu_proj : unicyclicProj hG u = fc 0)
    (hu_inner : IsInnerNode G u) :
    HasThreeInducedCopy (c3FtGraph (G.dist u (fc 0))) G := by
  classical
  have hCV := mem_cycleVerts_cycleEmbedding hG (n := 0) fc
  obtain ⟨a₁, b₁, ha₁_not, ha₁_adj, hb₁_ne, hab₁⟩ := hdeep1
  obtain ⟨ha₁p, ha₁d, hb₁p, hb₁d⟩ :=
    offCycle_two_step_proj_and_dist hG (hCV 1) ha₁_not ha₁_adj hb₁_ne hab₁
  set t : ℕ := G.dist u (fc 0) with ht_def
  have ht_pos : 0 < t := hG.1.pos_dist_of_ne fun h ↦ hu_not (h ▸ hCV 0)
  have hF_acyc := deleteEdges_cycleEdges_isAcyclic G
  have hr_f0_u : (G.deleteEdges (cycleEdges G)).Reachable (fc 0) u :=
    (reachable_deleteEdges_cycleEdges_iff hG).mpr
      ((unicyclicProj_eq_self_of_mem hG (hCV 0)).trans hu_proj.symm)
  obtain ⟨q, hq, hqlen⟩ := hr_f0_u.exists_path_of_dist
  have hqt : q.length = t := by
    rw [hqlen, SimpleGraph.dist_comm, ← unicyclic_dist_eq_of_proj_eq hG
      (hu_proj.trans (unicyclicProj_eq_self_of_mem hG (hCV 0)).symm), ← ht_def]
  have hq_spec : ∀ k : ℕ, k ≤ t →
      unicyclicProj hG (q.getVert k) = fc 0 ∧ G.dist (q.getVert k) (fc 0) = k := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Walk.getVert_zero]
      exact ⟨unicyclicProj_eq_self_of_mem hG (hCV 0), SimpleGraph.dist_self⟩
    | succ k ih =>
      intro hk
      obtain ⟨hpk, hdk⟩ := ih (by omega)
      have hadj_del := q.adj_getVert_succ (by omega : k < q.length)
      have hproj_k1 : unicyclicProj hG (q.getVert (k + 1)) = fc 0 :=
        ((reachable_deleteEdges_cycleEdges_iff hG).mp hadj_del.reachable).symm.trans hpk
      refine ⟨hproj_k1, le_antisymm ?_ ?_⟩
      · have hd1 : G.dist (q.getVert (k + 1)) (q.getVert k) ≤ 1 :=
          (G.dist_le (deleteEdges_adj.mp hadj_del).1.symm.toWalk).trans_eq (by simp)
        have htri := hG.1.dist_triangle (u := q.getVert (k + 1)) (v := q.getVert k) (w := fc 0)
        omega
      · have hrem : ∀ m d : ℕ, m + d ≤ t → G.dist (q.getVert m) (q.getVert (m + d)) ≤ d := by
          intro m d; induction d with
          | zero => intro _; simp
          | succ d ihd =>
            intro hmd
            have h1 := ihd (by omega)
            have h2 : G.dist (q.getVert (m + d)) (q.getVert (m + (d + 1))) ≤ 1 := by
              have ha := (deleteEdges_adj.mp (q.adj_getVert_succ (by omega : m + d < q.length))).1
              exact (G.dist_le (by simpa [Nat.add_assoc] using ha.toWalk)).trans_eq (by simp)
            have htri := hG.1.dist_triangle (u := q.getVert m) (v := q.getVert (m + d))
              (w := q.getVert (m + (d + 1)))
            omega
        have hdu : G.dist (q.getVert (k + 1)) u ≤ t - (k + 1) := by
          have := hrem (k + 1) (t - (k + 1)) (by omega)
          rwa [show k + 1 + (t - (k + 1)) = q.length by omega, Walk.getVert_length] at this
        have htri := hG.1.dist_triangle (u := fc 0) (v := q.getVert (k + 1)) (w := u)
        rw [SimpleGraph.dist_comm (G := G) (u := fc 0) (v := u), ← ht_def,
          SimpleGraph.dist_comm (G := G) (u := fc 0)] at htri
        omega
  -- Extract the predecessor `p` of `u` along `q` and branches `v₁ - v₂` and `c₀` at `u`
  let p : V := q.penultimate
  obtain ⟨v₁, v₂, c₀, hv₁_ne_p, hc₀_ne_p, hc₀_ne_v₁, hv₁_adj, hc₀_adj, hv₂_ne_u, hv₂_adj⟩ :=
    hu_inner.exists_branches_ne p
  have hdel_uv₁ := c3_offCycle_adj_not_cycleEdges hu_not hv₁_adj
  have hdel_uc₀ := c3_offCycle_adj_not_cycleEdges hu_not hc₀_adj
  have hv₁_not_supp : v₁ ∉ q.support := fun hm ↦
    hv₁_ne_p (hF_acyc.eq_penultimate_of_adj_end hq hdel_uv₁ hm)
  have hc₀_not_supp : c₀ ∉ q.support := fun hm ↦
    hc₀_ne_p (hF_acyc.eq_penultimate_of_adj_end hq hdel_uc₀ hm)
  have hq1_path : (q.concat hdel_uv₁).IsPath := hq.concat hv₁_not_supp hdel_uv₁
  have hv₁p : unicyclicProj hG v₁ = fc 0 :=
    ((reachable_deleteEdges_cycleEdges_iff hG).mp (q.concat hdel_uv₁).reachable).symm.trans
      (unicyclicProj_eq_self_of_mem hG (hCV 0))
  have hv₁d : G.dist v₁ (fc 0) = t + 1 := by
    rw [SimpleGraph.dist_comm, unicyclic_dist_eq_of_proj_eq hG
      ((unicyclicProj_eq_self_of_mem hG (hCV 0)).trans hv₁p.symm),
      acyclic_dist_eq_length_of_isPath hF_acyc hq1_path, Walk.length_concat, hqt]
  have hv₁_notC : v₁ ∉ cycleVerts G := fun hC ↦ by
    have := (unicyclicProj_eq_self_of_mem hG hC).symm.trans hv₁p
    rw [this, SimpleGraph.dist_self] at hv₁d; omega
  have hdel_v₁v₂ := c3_offCycle_adj_not_cycleEdges hv₁_notC hv₂_adj
  have hpen_q1 : (q.concat hdel_uv₁).penultimate = u := by
    rw [← Walk.snd_reverse, Walk.reverse_concat, Walk.snd_cons]
  have hv₂_not_supp : v₂ ∉ (q.concat hdel_uv₁).support := fun hm ↦
    hv₂_ne_u ((hF_acyc.eq_penultimate_of_adj_end hq1_path hdel_v₁v₂ hm).trans hpen_q1)
  have hq2_path : ((q.concat hdel_uv₁).concat hdel_v₁v₂).IsPath :=
    hq1_path.concat hv₂_not_supp hdel_v₁v₂
  have hv₂p : unicyclicProj hG v₂ = fc 0 :=
    ((reachable_deleteEdges_cycleEdges_iff hG).mp
      ((q.concat hdel_uv₁).concat hdel_v₁v₂).reachable).symm.trans
      (unicyclicProj_eq_self_of_mem hG (hCV 0))
  have hv₂d : G.dist v₂ (fc 0) = t + 2 := by
    rw [SimpleGraph.dist_comm, unicyclic_dist_eq_of_proj_eq hG
      ((unicyclicProj_eq_self_of_mem hG (hCV 0)).trans hv₂p.symm),
      acyclic_dist_eq_length_of_isPath hF_acyc hq2_path, Walk.length_concat,
      Walk.length_concat, hqt]
  have hqc_path : (q.concat hdel_uc₀).IsPath := hq.concat hc₀_not_supp hdel_uc₀
  have hc₀p : unicyclicProj hG c₀ = fc 0 :=
    ((reachable_deleteEdges_cycleEdges_iff hG).mp (q.concat hdel_uc₀).reachable).symm.trans
      (unicyclicProj_eq_self_of_mem hG (hCV 0))
  have hc₀d : G.dist c₀ (fc 0) = t + 1 := by
    rw [SimpleGraph.dist_comm, unicyclic_dist_eq_of_proj_eq hG
      ((unicyclicProj_eq_self_of_mem hG (hCV 0)).trans hc₀p.symm),
      acyclic_dist_eq_length_of_isPath hF_acyc hqc_path, Walk.length_concat, hqt]
  let g : C3FtVert t → V
    | .x1 => fc 0
    | .x2 => fc 1
    | .x3 => fc 2
    | .a => a₁
    | .b => b₁
    | .c => c₀
    | .u i => if i.1 < t then q.getVert (i.1 + 1) else if i.1 = t then v₁ else v₂
  have g_inj : Function.Injective g := by
    have g_spec : ∀ v : C3FtVert t, unicyclicProj hG (g v) = fc (c3FtProj v) ∧
        G.dist (g v) (fc (c3FtProj v)) = c3FtCoord v + c3FtLeaf v := fun v ↦ by
      cases v with
      | x1 => exact ⟨unicyclicProj_eq_self_of_mem hG (hCV 0), SimpleGraph.dist_self⟩
      | x2 => exact ⟨unicyclicProj_eq_self_of_mem hG (hCV 1), SimpleGraph.dist_self⟩
      | x3 => exact ⟨unicyclicProj_eq_self_of_mem hG (hCV 2), SimpleGraph.dist_self⟩
      | a => exact ⟨ha₁p, ha₁d⟩
      | b => exact ⟨hb₁p, hb₁d⟩
      | c => exact ⟨hc₀p, hc₀d⟩
      | u i =>
        dsimp only [g]
        simp only [c3FtProj_u, c3FtCoord_u, c3FtLeaf_u, add_zero]
        split_ifs with h1 h2
        · exact hq_spec (i.1 + 1) (by omega)
        · simpa [h2] using And.intro hv₁p hv₁d
        · have hi : i.1 = t + 1 := by omega
          simpa [hi] using And.intro hv₂p hv₂d
    intro x y hxy
    have hp : c3FtProj x = c3FtProj y := fc.injective (by rw [← (g_spec x).1, hxy, (g_spec y).1])
    have hd : c3FtCoord x + c3FtLeaf x = c3FtCoord y + c3FtLeaf y := by
      have := congrArg (fun z ↦ G.dist z (fc (c3FtProj x))) hxy
      rw [(g_spec x).2, hp, (g_spec y).2] at this; exact this
    cases x <;> cases y <;> simp at hp hd
    all_goals first
      | rfl
      | omega
      | (exfalso; rename_i i; have hi : i.1 = t := by omega
         dsimp only [g] at hxy; simp only [hi, lt_irrefl, ↓reduceIte] at hxy
         exact hc₀_ne_v₁ hxy)
      | (exfalso; rename_i i; have hi : i.1 = t := by omega
         dsimp only [g] at hxy; simp only [hi, lt_irrefl, ↓reduceIte] at hxy
         exact hc₀_ne_v₁ hxy.symm)
      | (rename_i i j; exact congrArg C3FtVert.u (Fin.ext (by omega)))
  have g_adj : ∀ {x y : C3FtVert t}, (c3FtGraph t).Adj x y → G.Adj (g x) (g y) := by
    intro x y hxy
    have hu_eq : q.getVert t = u := by rw [← hqt]; exact q.getVert_length
    have step_u : ∀ a' b' : Fin (t + 2), a'.1 + 1 = b'.1 → G.Adj (g (.u a')) (g (.u b')) := by
      intro a' b' hab
      dsimp only [g]
      by_cases hbt : b'.1 < t
      · have hat : a'.1 < t := by omega
        simp only [hat, hbt, ↓reduceIte]
        have hadj := (deleteEdges_adj.mp (q.adj_getVert_succ (by omega : a'.1 + 1 < q.length))).1
        simpa [hab] using hadj
      · by_cases hbe : b'.1 = t
        · have hat : a'.1 < t := by omega
          simp only [hat, hbe, lt_irrefl, ↓reduceIte]
          have hget : q.getVert (a'.1 + 1) = u := by rw [hab, hbe]; exact hu_eq
          rw [hget]; exact hv₁_adj
        · have hae : a'.1 = t := by omega
          simp only [hae, lt_irrefl, hbt, hbe, ↓reduceIte]
          exact hv₂_adj
    rw [c3FtGraph_adj, c3FtAdj_iff] at hxy
    rcases hxy with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨i, hi0, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨i, j, h | h, rfl, rfl⟩ |
      ⟨ht0, _⟩ | ⟨i, _, hit, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact fc.map_rel_iff.mpr (by decide)
    · exact fc.map_rel_iff.mpr (by decide)
    · exact fc.map_rel_iff.mpr (by decide)
    · exact fc.map_rel_iff.mpr (by decide)
    · exact fc.map_rel_iff.mpr (by decide)
    · exact fc.map_rel_iff.mpr (by decide)
    · exact ha₁_adj
    · exact ha₁_adj.symm
    · exact hab₁
    · exact hab₁.symm
    · dsimp only [g]
      have h01 := (deleteEdges_adj.mp (q.adj_getVert_succ (by omega : 0 < q.length))).1
      rw [Walk.getVert_zero, zero_add] at h01
      simp only [hi0, ht_pos, ↓reduceIte, zero_add]
      exact h01
    · dsimp only [g]
      have h01 := (deleteEdges_adj.mp (q.adj_getVert_succ (by omega : 0 < q.length))).1
      rw [Walk.getVert_zero, zero_add] at h01
      simp only [hi0, ht_pos, ↓reduceIte, zero_add]
      exact h01.symm
    · exact step_u i j h
    · exact (step_u j i h).symm
    · omega
    · dsimp only [g]
      have hlt : i.1 < t := by omega
      simp only [hlt, ↓reduceIte, hit, hu_eq]
      exact hc₀_adj.symm
    · dsimp only [g]
      have hlt : i.1 < t := by omega
      simp only [hlt, ↓reduceIte, hit, hu_eq]
      exact hc₀_adj
  exact hasThreeInducedCopy_of_unicyclic_copy (c3FtGraph_isUnicyclic t) hG
    ⟨⟨g, fun {x y} hxy ↦ g_adj hxy⟩, g_inj⟩

private lemma c3_no_c3Ft_implies_deg_three_inner_mod_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (fc : cycleGraph 3 ↪g G)
    (hnoFt : ¬∃ t : ℕ, (∃ k : ℕ, t = 3 * k ∨ t = 3 * k + 2) ∧
      HasThreeInducedCopy (c3FtGraph t) G)
    (hdeep1 : ∃ a b : V, a ∉ cycleVerts G ∧ G.Adj (fc 1) a ∧ b ≠ fc 1 ∧ G.Adj a b)
    {u : V} (hu_not : u ∉ cycleVerts G) (hu_proj : unicyclicProj hG u = fc 0)
    (hu_inner : IsInnerNode G u) :
    G.dist u (fc 0) % 3 = 1 := by
  by_contra hne
  have hcopy := c3_innerNode_gives_c3FtGraph hG fc hdeep1 hu_not hu_proj hu_inner
  refine hnoFt ⟨G.dist u (fc 0), ⟨G.dist u (fc 0) / 3, ?_⟩, hcopy⟩
  omega

private lemma c3_two_deep_one_short_deg_three_contra {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (fc : cycleGraph 3 ↪g G) (hD3 : (G.distGraph 3).Connected)
    (hnoFt : ¬∃ t : ℕ, (∃ k : ℕ, t = 3 * k ∨ t = 3 * k + 2) ∧
      HasThreeInducedCopy (c3FtGraph t) G)
    (hd0 : G.degree (fc 0) = 3) (hd1 : G.degree (fc 1) = 3)
    (hdeep0 : ∃ a b : V, a ∉ cycleVerts G ∧ G.Adj (fc 0) a ∧ b ≠ fc 0 ∧ G.Adj a b)
    (hdeep1 : ∃ a b : V, a ∉ cycleVerts G ∧ G.Adj (fc 1) a ∧ b ≠ fc 1 ∧ G.Adj a b)
    (hleaf2 : ∀ v : V, unicyclicProj hG v = fc 2 → G.dist v (fc 2) ≤ 1) :
    False := by
  classical
  have hCV := mem_cycleVerts_cycleEmbedding hG (n := 0) fc
  have hc01 : G.dist (fc 0) (fc 1) = 1 := dist_eq_one_iff_adj.mpr (fc.map_rel_iff.mpr (by decide))
  have hc02 : G.dist (fc 0) (fc 2) = 1 := dist_eq_one_iff_adj.mpr (fc.map_rel_iff.mpr (by decide))
  have hc12 : G.dist (fc 1) (fc 2) = 1 := dist_eq_one_iff_adj.mpr (fc.map_rel_iff.mpr (by decide))
  obtain ⟨w₀, hw₀_not, hw₀_adj⟩ :=
    (exists_offCycle_neighbor_iff_three_le_degree hG (n := 0) fc 0).mpr (by omega)
  obtain ⟨hw₀p, hw₀d⟩ := offCycle_neighbor_proj_and_dist hG (hCV 0) hw₀_not hw₀_adj
  let H : G.Subgraph := (⊤ : G.Subgraph).induce {v : V | unicyclicProj hG v ≠ fc 2}
  obtain ⟨hTree, hDistEq, hInd⟩ := deleteProjFiber_isTree_and_isometric hG (by omega : 0 ≤ 1) fc 2
  have hMemH : ∀ {v : V}, unicyclicProj hG v ≠ fc 2 → v ∈ H.verts := fun h ↦ by simpa [H] using h
  have hf0_m : fc 0 ∈ H.verts := hMemH (by
    rw [unicyclicProj_eq_self_of_mem hG (hCV 0)]; exact fc.injective.ne (by decide))
  have hw₀_m : w₀ ∈ H.verts := hMemH (by rw [hw₀p]; exact fc.injective.ne (by decide))
  have hdist_w0_0 : ∀ {z : V}, z ≠ fc 0 → unicyclicProj hG z = fc 0 →
      G.dist w₀ z + 1 = G.dist z (fc 0) :=
    fun hne hzp ↦ c3_dist_w_eq hG fc hd0 hw₀_not hw₀_adj hne hzp
  have hdist_w0_1 : ∀ {z : V}, unicyclicProj hG z = fc 1 → G.dist w₀ z = G.dist z (fc 1) + 2 := by
    intro z hzp
    rw [unicyclic_dist_eq_of_proj_ne hG (by rw [hw₀p, hzp]; exact fc.injective.ne (by decide)),
      hw₀p, hw₀d, hzp, hc01]; omega
  have hInnerH : ∀ u : H.verts, IsInnerNode H.coe u → 3 ∣ H.coe.dist ⟨w₀, hw₀_m⟩ u := by
    intro u hu_in
    rw [hDistEq]
    have hu_notC : u.1 ∉ cycleVerts G := by
      intro huC
      obtain ⟨iu, hiu⟩ := exists_index_of_mem_cycleVerts hG (n := 0) fc huC
      have hiu_ne2 : iu ≠ 2 := fun h ↦
        (by simpa [H] using u.2 : unicyclicProj hG u.1 ≠ fc 2)
          (by rw [← hiu, h, unicyclicProj_eq_self_of_mem hG (hCV 2)])
      have hc3_deg : G.degree u.1 = 3 := by
        fin_cases iu
        · rw [← hiu]; exact hd0
        · rw [← hiu]; exact hd1
        · exact False.elim (hiu_ne2 rfl)
      obtain ⟨⟨v₁, v₂, v₃, h12, h13, h23, ha1, ha2, ha3⟩, _⟩ := hu_in
      have hsub : ({fc 2, v₁.1, v₂.1, v₃.1} : Finset V) ⊆ G.neighborFinset u.1 := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact (mem_neighborFinset _ _ _).mpr (by
            rw [← hiu]; fin_cases iu
            · exact fc.map_rel_iff.mpr (by decide)
            · exact fc.map_rel_iff.mpr (by decide)
            · exact False.elim (hiu_ne2 rfl))
        · exact (mem_neighborFinset _ _ _).mpr ha1.2.2
        · exact (mem_neighborFinset _ _ _).mpr ha2.2.2
        · exact (mem_neighborFinset _ _ _).mpr ha3.2.2
      have hne2 : ∀ w : H.verts, fc 2 ≠ w.1 := fun w hw ↦
        (by simpa [H] using w.2 : unicyclicProj hG w.1 ≠ fc 2)
          (hw ▸ unicyclicProj_eq_self_of_mem hG (hCV 2))
      have hcard4 : ({fc 2, v₁.1, v₂.1, v₃.1} : Finset V).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hne2 v₁, hne2 v₂, hne2 v₃]),
          Finset.card_insert_of_notMem (by simp [Subtype.ext_iff.not.mp h12,
            Subtype.ext_iff.not.mp h13]),
          Finset.card_insert_of_notMem (by simp [Subtype.ext_iff.not.mp h23]),
          Finset.card_singleton]
      have hle := Finset.card_le_card hsub
      rw [hcard4, card_neighborFinset_eq_degree, hc3_deg] at hle
      omega
    have hu_in_G : IsInnerNode G u.1 := isInnerNode_of_copy H.coeCopy hu_in
    obtain ⟨iu, hiu⟩ := exists_index_of_mem_cycleVerts hG (n := 0) fc
      (unicyclicProj_mem_cycleVerts hG u.1)
    fin_cases iu
    · have hpu : unicyclicProj hG u.1 = fc 0 := hiu.symm
      have hmod := c3_no_c3Ft_implies_deg_three_inner_mod_one hG fc hnoFt hdeep1 hu_notC hpu
        hu_in_G
      have hne0 : u.1 ≠ fc 0 := fun h ↦ hu_notC (h ▸ hCV 0)
      have hdw := hdist_w0_0 hne0 hpu
      change 3 ∣ G.dist w₀ u.1
      omega
    · have hpu : unicyclicProj hG u.1 = fc 1 := hiu.symm
      let fc01 : cycleGraph 3 ↪g G := swap01C3.toEmbedding.trans fc
      have hfc01_0 : fc01 0 = fc 1 := rfl
      have hfc01_1 : fc01 1 = fc 0 := rfl
      have hmod := c3_no_c3Ft_implies_deg_three_inner_mod_one hG fc01 hnoFt
        (by rw [hfc01_1]; exact hdeep0) hu_notC (by rw [hfc01_0]; exact hpu) hu_in_G
      rw [hfc01_0] at hmod
      have hdw := hdist_w0_1 hpu
      change 3 ∣ G.dist w₀ u.1
      omega
    · exact False.elim ((by simpa [H] using u.2 : unicyclicProj hG u.1 ≠ fc 2) hiu.symm)
  have hw₀_nbrs : ∃ n₁ n₂ : H.verts, n₁ ≠ n₂ ∧ H.coe.Adj ⟨w₀, hw₀_m⟩ n₁ ∧
      H.coe.Adj ⟨w₀, hw₀_m⟩ n₂ := by
    obtain ⟨a₀, b₀, ha₀_not, ha₀_adj, hb₀_ne, hab₀⟩ := hdeep0
    have ha₀_eq : a₀ = w₀ := c3_unique_offCycle_neighbor hG fc hd0 hw₀_not hw₀_adj ha₀_not ha₀_adj
    subst ha₀_eq
    have hb₀_m : b₀ ∈ H.verts := by
      obtain ⟨_, _, hbp, _⟩ := offCycle_two_step_proj_and_dist hG (hCV 0) ha₀_not ha₀_adj hb₀_ne
        hab₀
      exact hMemH (by rw [hbp]; exact fc.injective.ne (by decide))
    refine ⟨⟨fc 0, hf0_m⟩, ⟨b₀, hb₀_m⟩, fun h ↦ hb₀_ne (Subtype.mk.inj h).symm,
      ⟨hw₀_m, hf0_m, hw₀_adj.symm⟩, ⟨hw₀_m, hb₀_m, hab₀⟩⟩
  obtain ⟨n₁, n₂, hn12, hrn1, hrn2⟩ := hw₀_nbrs
  let S : V → Prop := fun v ↦ 3 ∣ G.dist w₀ v
  have hS_w0 : S w₀ := by simp [S]
  have hS_f0 : ¬S (fc 0) := by change ¬3 ∣ G.dist w₀ (fc 0); rw [hw₀d]; omega
  have hLeaf2_w0 : ∀ {z : V}, z ≠ fc 2 → unicyclicProj hG z = fc 2 → G.dist w₀ z = 3 := by
    intro z hzf2 hzp
    have hz1 : G.dist z (fc 2) = 1 := by
      have := hleaf2 z hzp; have := hG.1.pos_dist_of_ne hzf2; omega
    rw [unicyclic_dist_eq_of_proj_ne hG (by rw [hw₀p, hzp]; exact fc.injective.ne (by decide)),
      hw₀p, hw₀d, hzp, hz1, hc02]
  have hClosed : ∀ ⦃x y : V⦄, (G.distGraph 3).Adj x y → S x → S y := by
    intro x y hxy hx
    have hd3 : G.dist x y = 3 := (hG.1.distGraph_adj_iff_of_pos (by omega)).mp hxy
    by_cases hxH : unicyclicProj hG x ≠ fc 2
    · by_cases hyH : unicyclicProj hG y ≠ fc 2
      · have hdvd := isTree_mod_three_step hTree hn12 hrn1 hrn2 hInnerH
          ((hInd.distGraph_adj_iff (le_rfl : 3 ≤ 3)).mpr hxy :
            (H.coe.distGraph 3).Adj ⟨x, hMemH hxH⟩ ⟨y, hMemH hyH⟩)
          (by rw [hDistEq]; exact hx)
        rw [hDistEq] at hdvd; exact hdvd
      · have hyp : unicyclicProj hG y = fc 2 := not_not.mp hyH
        by_cases hy2 : y = fc 2
        · subst hy2; exfalso
          have hne : unicyclicProj hG x ≠ unicyclicProj hG (fc 2) := by
            rw [unicyclicProj_eq_self_of_mem hG (hCV 2)]; exact hxH
          have heq := unicyclic_dist_eq_of_proj_ne hG hne
          rw [unicyclicProj_eq_self_of_mem hG (hCV 2), SimpleGraph.dist_self, add_zero] at heq
          obtain ⟨ix, hix⟩ := exists_index_of_mem_cycleVerts hG (n := 0) fc
            (unicyclicProj_mem_cycleVerts hG x)
          fin_cases ix
          · have hpx : unicyclicProj hG x = fc 0 := hix.symm
            rw [hpx, hc02] at heq
            have hxd : G.dist x (fc 0) = 2 := by omega
            have hxf0 : x ≠ fc 0 := fun h ↦ by rw [h, SimpleGraph.dist_self] at hxd; omega
            have hdw := hdist_w0_0 hxf0 hpx
            change 3 ∣ G.dist w₀ x at hx; omega
          · have hpx : unicyclicProj hG x = fc 1 := hix.symm
            rw [hpx, hc12] at heq
            have hxd : G.dist x (fc 1) = 2 := by omega
            have hdw := hdist_w0_1 hpx
            change 3 ∣ G.dist w₀ x at hx; omega
          · exact hxH hix.symm
        · change 3 ∣ G.dist w₀ y; rw [hLeaf2_w0 hy2 hyp]
    · have hxp : unicyclicProj hG x = fc 2 := not_not.mp hxH
      have hx2 : x ≠ fc 2 := by
        intro h; subst h
        have hw0_2 : G.dist w₀ (fc 2) = 2 := by
          rw [unicyclic_dist_eq_of_proj_ne hG (by
            rw [hw₀p, unicyclicProj_eq_self_of_mem hG (hCV 2)]
            exact fc.injective.ne (by decide)), hw₀p, hw₀d,
            unicyclicProj_eq_self_of_mem hG (hCV 2), SimpleGraph.dist_self, add_zero, hc02]
        change 3 ∣ G.dist w₀ (fc 2) at hx; rw [hw0_2] at hx; omega
      have hdx2 : G.dist x (fc 2) = 1 := by
        have := hleaf2 x hxp; have := hG.1.pos_dist_of_ne hx2; omega
      have hyH : unicyclicProj hG y ≠ fc 2 := by
        intro hyp
        have hle := hG.1.dist_triangle (u := x) (v := fc 2) (w := y)
        have hy1 := hleaf2 y hyp
        rw [SimpleGraph.dist_comm (G := G) (u := fc 2) (v := y)] at hle; omega
      obtain ⟨iy, hiy⟩ := exists_index_of_mem_cycleVerts hG (n := 0) fc
        (unicyclicProj_mem_cycleVerts hG y)
      have heq := unicyclic_dist_eq_of_proj_ne hG (u := x) (v := y) (by rw [hxp]; exact Ne.symm hyH)
      rw [hxp, hdx2, ← hiy] at heq
      fin_cases iy
      · have hpy : unicyclicProj hG y = fc 0 := hiy.symm
        have hyd : G.dist y (fc 0) = 1 := by
          change G.dist x y = 1 + G.dist (fc 2) (fc 0) + G.dist y (fc 0) at heq
          rw [SimpleGraph.dist_comm (G := G) (u := fc 2) (v := fc 0), hc02] at heq; omega
        have hy_notC : y ∉ cycleVerts G := fun hC ↦ by
          have hy_eq : y = fc 0 := (unicyclicProj_eq_self_of_mem hG hC).symm.trans hpy
          rw [hy_eq, SimpleGraph.dist_self] at hyd; omega
        have hy_adj : G.Adj (fc 0) y := (dist_eq_one_iff_adj.mp hyd).symm
        change 3 ∣ G.dist w₀ y
        rw [c3_unique_offCycle_neighbor hG fc hd0 hw₀_not hw₀_adj hy_notC hy_adj,
          SimpleGraph.dist_self]
        simp
      · have hyd : G.dist y (fc 1) = 1 := by
          change G.dist x y = 1 + G.dist (fc 2) (fc 1) + G.dist y (fc 1) at heq
          rw [SimpleGraph.dist_comm (G := G) (u := fc 2) (v := fc 1), hc12] at heq; omega
        have hdw := hdist_w0_1 hiy.symm
        change 3 ∣ G.dist w₀ y; rw [hdw, hyd]
      · exact False.elim (hyH hiy.symm)
  exact not_connected_of_closed_pred S hS_w0 hS_f0 hClosed hD3

private lemma c3_all_deep_deg_three_contra {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (fc : cycleGraph 3 ↪g G) (hD3 : (G.distGraph 3).Connected)
    (hnoFt : ¬∃ t : ℕ, (∃ k : ℕ, t = 3 * k ∨ t = 3 * k + 2) ∧
      HasThreeInducedCopy (c3FtGraph t) G)
    (hdeg : ∀ i : Fin 3, G.degree (fc i) = 3)
    (hdeep : ∀ i : Fin 3, ∃ a b : V, a ∉ cycleVerts G ∧ G.Adj (fc i) a ∧ b ≠ fc i ∧ G.Adj a b) :
    False := by
  classical
  have hCV := mem_cycleVerts_cycleEmbedding hG (n := 0) fc
  have hc_dist : ∀ i j : Fin 3, i ≠ j → G.dist (fc i) (fc j) = 1 := fun i j hij ↦
    dist_eq_one_iff_adj.mpr (fc.map_rel_iff.mpr
      (by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide))
  have off_w : ∀ i : Fin 3, ∃ w : V, w ∉ cycleVerts G ∧ G.Adj (fc i) w := fun i ↦
    (exists_offCycle_neighbor_iff_three_le_degree hG (n := 0) fc i).mpr (by rw [hdeg i])
  choose w hw_not hw_adj using off_w
  let S : V → Prop := fun v ↦ v ∉ cycleVerts G ∧ G.dist v (unicyclicProj hG v) % 3 = 1
  have hS_w0 : S (w 0) :=
    ⟨hw_not 0, by
      obtain ⟨hp, hd⟩ := offCycle_neighbor_proj_and_dist hG (hCV 0) (hw_not 0) (hw_adj 0)
      rw [hp, hd]⟩
  have hS_f0 : ¬S (fc 0) := fun h ↦ h.1 (hCV 0)
  have hClosed : ∀ ⦃x y : V⦄, (G.distGraph 3).Adj x y → S x → S y := by
    intro x y hxy ⟨hx_notC, hx_mod⟩
    have hd3 : G.dist x y = 3 := (hG.1.distGraph_adj_iff_of_pos (by omega)).mp hxy
    by_cases hproj_eq : unicyclicProj hG x = unicyclicProj hG y
    · obtain ⟨ix, hix⟩ := exists_index_of_mem_cycleVerts hG (n := 0) fc
        (unicyclicProj_mem_cycleVerts hG x)
      let fcR : cycleGraph 3 ↪g G := (rotC3 ix).toEmbedding.trans fc
      have hfcR0 : fcR 0 = fc ix := by simp [fcR, rotC3]
      have hfcR1 : fcR 1 = fc (1 + ix) := by simp [fcR, rotC3]
      have hCVR := mem_cycleVerts_cycleEmbedding hG (n := 0) fcR
      have hy_ne_cyc : y ≠ fc ix := fun h ↦ by
        subst h; have : G.dist x (unicyclicProj hG x) = 3 := by rw [← hix]; exact hd3
        omega
      let H : G.Subgraph := (⊤ : G.Subgraph).induce {v : V | unicyclicProj hG v ≠ fcR 2}
      obtain ⟨hTreeH, hDistEqH, hIndH⟩ :=
        deleteProjFiber_isTree_and_isometric hG (by omega : 0 ≤ 1) fcR 2
      have hMemH : ∀ {v : V}, unicyclicProj hG v ≠ fcR 2 → v ∈ H.verts :=
        fun h ↦ by simpa [H] using h
      have hix_ne2 : fc ix ≠ fcR 2 := by rw [← hfcR0]; exact fcR.injective.ne (by decide)
      have hx_m : x ∈ H.verts := hMemH (by rw [← hix]; exact hix_ne2)
      have hy_m : y ∈ H.verts := hMemH (by rw [← hproj_eq, ← hix]; exact hix_ne2)
      have hw_ix_proj := (offCycle_neighbor_proj_and_dist hG (hCV ix) (hw_not ix) (hw_adj ix)).1
      have hw_m : w ix ∈ H.verts := hMemH (by rw [hw_ix_proj]; exact hix_ne2)
      have hf0_m : fc ix ∈ H.verts := hMemH (by
        rw [unicyclicProj_eq_self_of_mem hG (hCV ix)]; exact hix_ne2)
      have hdist_w_ix : ∀ {z : V}, z ≠ fc ix → unicyclicProj hG z = fc ix →
          G.dist (w ix) z + 1 = G.dist z (fc ix) :=
        fun hz_ne hzp ↦ c3_dist_w_eq hG fc (hdeg ix) (hw_not ix) (hw_adj ix) hz_ne hzp
      have hdist_w_1 : ∀ {z : V}, unicyclicProj hG z = fcR 1 →
          G.dist (w ix) z = G.dist z (fcR 1) + 2 := by
        intro z hzp
        have hw_d := (offCycle_neighbor_proj_and_dist hG (hCV ix) (hw_not ix) (hw_adj ix)).2
        have hc01R : G.dist (fc ix) (fcR 1) = 1 := by
          rw [← hfcR0]; exact dist_eq_one_iff_adj.mpr (fcR.map_rel_iff.mpr (by decide))
        rw [unicyclic_dist_eq_of_proj_ne hG (by
            rw [hw_ix_proj, hzp, ← hfcR0]; exact fcR.injective.ne (by decide)),
          hw_ix_proj, hw_d, hzp, hc01R]
        omega
      have hInnerH : ∀ u : H.verts, IsInnerNode H.coe u → 3 ∣ H.coe.dist ⟨w ix, hw_m⟩ u := by
        intro u hu_in
        rw [hDistEqH]
        have hu_notC : u.1 ∉ cycleVerts G := by
          intro huC
          obtain ⟨iu, hiu⟩ := exists_index_of_mem_cycleVerts hG (n := 0) fcR huC
          have hiu_ne2 : iu ≠ 2 := fun h ↦
            (by simpa [H] using u.2 : unicyclicProj hG u.1 ≠ fcR 2)
              (by rw [← hiu, h, unicyclicProj_eq_self_of_mem hG (hCVR 2)])
          have hc3_deg : G.degree u.1 = 3 := by
            rw [← hiu]; exact hdeg _
          obtain ⟨⟨v₁, v₂, v₃, h12, h13, h23, ha1, ha2, ha3⟩, _⟩ := hu_in
          have hsub : ({fcR 2, v₁.1, v₂.1, v₃.1} : Finset V) ⊆ G.neighborFinset u.1 := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl
            · exact (mem_neighborFinset _ _ _).mpr (by
                rw [← hiu]; fin_cases iu
                · exact fcR.map_rel_iff.mpr (by decide)
                · exact fcR.map_rel_iff.mpr (by decide)
                · exact False.elim (hiu_ne2 rfl))
            · exact (mem_neighborFinset _ _ _).mpr ha1.2.2
            · exact (mem_neighborFinset _ _ _).mpr ha2.2.2
            · exact (mem_neighborFinset _ _ _).mpr ha3.2.2
          have hne2 : ∀ w : H.verts, fcR 2 ≠ w.1 := fun w hw ↦
            (by simpa [H] using w.2 : unicyclicProj hG w.1 ≠ fcR 2)
              (hw ▸ unicyclicProj_eq_self_of_mem hG (hCVR 2))
          have hcard4 : ({fcR 2, v₁.1, v₂.1, v₃.1} : Finset V).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [hne2 v₁, hne2 v₂, hne2 v₃]),
              Finset.card_insert_of_notMem (by simp [Subtype.ext_iff.not.mp h12,
                Subtype.ext_iff.not.mp h13]),
              Finset.card_insert_of_notMem (by simp [Subtype.ext_iff.not.mp h23]),
              Finset.card_singleton]
          have hle := Finset.card_le_card hsub
          rw [hcard4, card_neighborFinset_eq_degree, hc3_deg] at hle
          omega
        have hu_in_G : IsInnerNode G u.1 := isInnerNode_of_copy H.coeCopy hu_in
        obtain ⟨iu, hiu⟩ := exists_index_of_mem_cycleVerts hG (n := 0) fcR
          (unicyclicProj_mem_cycleVerts hG u.1)
        fin_cases iu
        · have hpu : unicyclicProj hG u.1 = fc ix := by rw [← hfcR0]; exact hiu.symm
          have hmod := c3_no_c3Ft_implies_deg_three_inner_mod_one hG fcR hnoFt
            (by rw [hfcR1]; exact hdeep (1 + ix)) hu_notC (by rw [hfcR0]; exact hpu) hu_in_G
          rw [hfcR0] at hmod
          have hu_ne : u.1 ≠ fc ix := fun h ↦ hu_notC (h ▸ hCV ix)
          have hdw := hdist_w_ix hu_ne hpu
          change 3 ∣ G.dist (w ix) u.1
          omega
        · have hpu : unicyclicProj hG u.1 = fcR 1 := hiu.symm
          let fc01 : cycleGraph 3 ↪g G := swap01C3.toEmbedding.trans fcR
          have hfc01_0 : fc01 0 = fcR 1 := rfl
          have hfc01_1 : fc01 1 = fcR 0 := rfl
          have hmod := c3_no_c3Ft_implies_deg_three_inner_mod_one hG fc01 hnoFt
            (by rw [hfc01_1, hfcR0]; exact hdeep ix) hu_notC (by rw [hfc01_0]; exact hpu) hu_in_G
          rw [hfc01_0] at hmod
          have hdw := hdist_w_1 hpu
          change 3 ∣ G.dist (w ix) u.1
          omega
        · exact False.elim ((by simpa [H] using u.2 : unicyclicProj hG u.1 ≠ fcR 2) hiu.symm)
      have hw_nbrs : ∃ n₁ n₂ : H.verts, n₁ ≠ n₂ ∧ H.coe.Adj ⟨w ix, hw_m⟩ n₁ ∧
          H.coe.Adj ⟨w ix, hw_m⟩ n₂ := by
        obtain ⟨a₀, b₀, ha₀_not, ha₀_adj, hb₀_ne, hab₀⟩ := hdeep ix
        have ha₀_eq : a₀ = w ix :=
          c3_unique_offCycle_neighbor hG fc (hdeg ix) (hw_not ix) (hw_adj ix) ha₀_not ha₀_adj
        subst ha₀_eq
        have hb₀_m : b₀ ∈ H.verts := by
          obtain ⟨_, _, hbp, _⟩ := offCycle_two_step_proj_and_dist hG (hCV ix) ha₀_not ha₀_adj
            hb₀_ne hab₀
          exact hMemH (by rw [hbp]; exact hix_ne2)
        refine ⟨⟨fc ix, hf0_m⟩, ⟨b₀, hb₀_m⟩, fun h ↦ hb₀_ne (Subtype.mk.inj h).symm,
          ⟨hw_m, hf0_m, ha₀_adj.symm⟩, ⟨hw_m, hb₀_m, hab₀⟩⟩
      obtain ⟨n₁, n₂, hn12, hrn1, hrn2⟩ := hw_nbrs
      have hH_adj_xy : (H.coe.distGraph 3).Adj ⟨x, hx_m⟩ ⟨y, hy_m⟩ :=
        (hIndH.distGraph_adj_iff (le_rfl : 3 ≤ 3)).mpr hxy
      have hx_dvd : 3 ∣ H.coe.dist ⟨w ix, hw_m⟩ ⟨x, hx_m⟩ := by
        rw [hDistEqH]
        have hx_ne : x ≠ fc ix := fun h ↦ hx_notC (h ▸ hCV ix)
        have hdw := hdist_w_ix hx_ne hix.symm
        have hx_mod' : G.dist x (fc ix) % 3 = 1 := by simpa [← hix] using hx_mod
        change 3 ∣ G.dist (w ix) x; omega
      have hy_dvd := isTree_mod_three_step hTreeH hn12 hrn1 hrn2 hInnerH hH_adj_xy hx_dvd
      rw [hDistEqH] at hy_dvd
      have hy_notC : y ∉ cycleVerts G := fun hyC ↦
        hy_ne_cyc ((unicyclicProj_eq_self_of_mem hG hyC).symm.trans (hproj_eq.symm.trans hix.symm))
      have hdw := hdist_w_ix hy_ne_cyc (hproj_eq.symm.trans hix.symm)
      change 3 ∣ G.dist (w ix) y at hy_dvd
      refine ⟨hy_notC, ?_⟩
      rw [← hproj_eq, ← hix]
      omega
    · have hne_c : G.dist (unicyclicProj hG x) (unicyclicProj hG y) = 1 := by
        obtain ⟨ix, hix⟩ := exists_index_of_mem_cycleVerts hG (n := 0) fc
          (unicyclicProj_mem_cycleVerts hG x)
        obtain ⟨iy, hiy⟩ := exists_index_of_mem_cycleVerts hG (n := 0) fc
          (unicyclicProj_mem_cycleVerts hG y)
        have hxy_i : ix ≠ iy := fun h ↦ hproj_eq (by rw [← hix, ← hiy, h])
        rw [← hix, ← hiy]; exact hc_dist ix iy hxy_i
      have heq := unicyclic_dist_eq_of_proj_ne hG hproj_eq
      rw [hd3, hne_c] at heq
      have hx_pos : 1 ≤ G.dist x (unicyclicProj hG x) :=
        hG.1.pos_dist_of_ne fun h ↦ hx_notC (h ▸ unicyclicProj_mem_cycleVerts hG x)
      have hy_d1 : G.dist y (unicyclicProj hG y) = 1 := by omega
      refine ⟨fun hyC ↦ ?_, by rw [hy_d1]⟩
      rw [unicyclicProj_eq_self_of_mem hG hyC, SimpleGraph.dist_self] at hy_d1; omega
  exact not_connected_of_closed_pred S hS_w0 hS_f0 hClosed hD3

/-- Complete characterization of unicyclic graphs with unique cycle of length $3$ whose
$3$-distance graph is connected. -/
theorem distGraph_three_connected_c3_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    {u₀ : V} {c : G.Walk u₀ u₀} (hc : c.IsCycle) (hlen : c.length = 3) :
    (G.distGraph 3).Connected ↔
      (∃ k : ℕ, HasThreeInducedCopy (htGraph (3 * k + 1)) G ∨
        HasThreeInducedCopy (htGraph (3 * k + 2)) G) ∨
      HasThreeInducedCopy c3F1Graph G ∨
      ∃ t : ℕ, (∃ k : ℕ, t = 3 * k ∨ t = 3 * k + 2) ∧
        HasThreeInducedCopy (c3FtGraph t) G := by
  let fc : cycleGraph 3 ↪g G := cycleEmbeddingOfIsCycle hG hc hlen
  refine ⟨fun hD3 ↦ ?_, ?_⟩
  · by_contra hnot
    have hnoHt : ∀ k : ℕ, ¬(HasThreeInducedCopy (htGraph (3 * k + 1)) G ∨
        HasThreeInducedCopy (htGraph (3 * k + 2)) G) := fun k hk ↦ hnot (Or.inl ⟨k, hk⟩)
    have hnoF1 : ¬HasThreeInducedCopy c3F1Graph G := fun h ↦ hnot (Or.inr (Or.inl h))
    have hnoFt : ¬∃ t : ℕ, (∃ k : ℕ, t = 3 * k ∨ t = 3 * k + 2) ∧
        HasThreeInducedCopy (c3FtGraph t) G := fun h ↦ hnot (Or.inr (Or.inr h))
    have hsplit : ∀ i : Fin 3,
        (∃ a b : V, a ∉ cycleVerts G ∧ G.Adj (fc i) a ∧ b ≠ fc i ∧ G.Adj a b) ∨
          (∀ v : V, unicyclicProj hG v = fc i → G.dist v (fc i) ≤ 1) :=
      fun i ↦ exists_nonleaf_or_fiber_dist_le_one hG (n := 0) fc i
    have two_short : ∀ (fc' : cycleGraph 3 ↪g G),
        (∀ v : V, unicyclicProj hG v = fc' 1 → G.dist v (fc' 1) ≤ 1) →
        (∀ v : V, unicyclicProj hG v = fc' 2 → G.dist v (fc' 2) ≤ 1) → False := by
      intro fc' hl1 hl2
      rcases le_total (G.degree (fc' 1)) (G.degree (fc' 2)) with hle | hle
      · obtain ⟨k, hk⟩ := c3_two_short_fibers_htGraph hG fc' hD3 hle hl1 hl2
        exact hnoHt k hk
      · have h12 : swapC3 1 = 2 ∧ swapC3 2 = 1 := by decide
        let fcS : cycleGraph 3 ↪g G := swapC3.toEmbedding.trans fc'
        have hfS1 : fcS 1 = fc' 2 := by simp [fcS, h12.1]
        have hfS2 : fcS 2 = fc' 1 := by simp [fcS, h12.2]
        have hl1' : ∀ v : V, unicyclicProj hG v = fcS 1 → G.dist v (fcS 1) ≤ 1 := by
          rw [hfS1]; exact hl2
        have hl2' : ∀ v : V, unicyclicProj hG v = fcS 2 → G.dist v (fcS 2) ≤ 1 := by
          rw [hfS2]; exact hl1
        obtain ⟨k, hk⟩ := c3_two_short_fibers_htGraph hG fcS hD3
          (by rw [hfS1, hfS2]; exact hle) hl1' hl2'
        exact hnoHt k hk
    have two_deep_one_short : ∀ (fc' : cycleGraph 3 ↪g G),
        (∃ a b : V, a ∉ cycleVerts G ∧ G.Adj (fc' 0) a ∧ b ≠ fc' 0 ∧ G.Adj a b) →
        (∃ a b : V, a ∉ cycleVerts G ∧ G.Adj (fc' 1) a ∧ b ≠ fc' 1 ∧ G.Adj a b) →
        (∀ v : V, unicyclicProj hG v = fc' 2 → G.dist v (fc' 2) ≤ 1) → False := by
      intro fc' hd0 hd1 hl2
      by_cases h40 : 4 ≤ G.degree (fc' 0)
      · exact hnoF1 (c3_copy_c3F1Graph_of_four_le_degree hG fc' h40 hd0 hd1)
      · by_cases h41 : 4 ≤ G.degree (fc' 1)
        · let fcS := swap01C3.toEmbedding.trans fc'
          have hfS0 : fcS 0 = fc' 1 := rfl
          have hfS1 : fcS 1 = fc' 0 := rfl
          exact hnoF1 (c3_copy_c3F1Graph_of_four_le_degree hG fcS
            (by rw [hfS0]; exact h41) (by rw [hfS0]; exact hd1) (by rw [hfS1]; exact hd0))
        · have hd0_3 : 3 ≤ G.degree (fc' 0) :=
            (exists_offCycle_neighbor_iff_three_le_degree hG (n := 0) fc' 0).mp (by
              obtain ⟨a, _, ha_n, ha_a, _⟩ := hd0; exact ⟨a, ha_n, ha_a⟩)
          have hd1_3 : 3 ≤ G.degree (fc' 1) :=
            (exists_offCycle_neighbor_iff_three_le_degree hG (n := 0) fc' 1).mp (by
              obtain ⟨a, _, ha_n, ha_a, _⟩ := hd1; exact ⟨a, ha_n, ha_a⟩)
          exact c3_two_deep_one_short_deg_three_contra hG fc' hD3 hnoFt
            (by omega) (by omega) hd0 hd1 hl2
    have hrot0 : ∀ k i : Fin 3, ((rotC3 k).toEmbedding.trans fc) i = fc (i + k) := fun k i ↦ rfl
    rcases hsplit 0 with hd0 | hl0 <;> rcases hsplit 1 with hd1 | hl1 <;>
      rcases hsplit 2 with hd2 | hl2
    · by_cases hex4 : ∃ i : Fin 3, 4 ≤ G.degree (fc i)
      · obtain ⟨i, hi⟩ := hex4
        let fcR := (rotC3 i).toEmbedding.trans fc
        have hfR0 : fcR 0 = fc i := by simp [fcR, rotC3]
        have hfR1 : fcR 1 = fc (1 + i) := by simp [fcR, rotC3]
        have hdeep_i : ∀ j : Fin 3,
            ∃ a b : V, a ∉ cycleVerts G ∧ G.Adj (fc j) a ∧ b ≠ fc j ∧ G.Adj a b := fun j ↦ by
          fin_cases j
          · exact hd0
          · exact hd1
          · exact hd2
        exact hnoF1 (c3_copy_c3F1Graph_of_four_le_degree hG fcR
          (by rw [hfR0]; exact hi) (by rw [hfR0]; exact hdeep_i i)
          (by rw [hfR1]; exact hdeep_i (1 + i)))
      · push Not at hex4
        have hdeg : ∀ i : Fin 3, G.degree (fc i) = 3 := fun i ↦ by
          have h3 : 3 ≤ G.degree (fc i) :=
            (exists_offCycle_neighbor_iff_three_le_degree hG (n := 0) fc i).mp (by
              fin_cases i
              · obtain ⟨a, _, ha_n, ha_a, _⟩ := hd0; exact ⟨a, ha_n, ha_a⟩
              · obtain ⟨a, _, ha_n, ha_a, _⟩ := hd1; exact ⟨a, ha_n, ha_a⟩
              · obtain ⟨a, _, ha_n, ha_a, _⟩ := hd2; exact ⟨a, ha_n, ha_a⟩)
          have h4 := hex4 i; omega
        exact c3_all_deep_deg_three_contra hG fc hD3 hnoFt hdeg fun i ↦ by
          fin_cases i
          · exact hd0
          · exact hd1
          · exact hd2
    · exact two_deep_one_short fc hd0 hd1 hl2
    · exact two_deep_one_short ((rotC3 2).toEmbedding.trans fc)
        (by rw [hrot0]; exact hd2) (by rw [hrot0]; exact hd0) (by rw [hrot0]; exact hl1)
    · exact two_short fc hl1 hl2
    · exact two_deep_one_short ((rotC3 1).toEmbedding.trans fc)
        (by rw [hrot0]; exact hd1) (by rw [hrot0]; exact hd2) (by rw [hrot0]; exact hl0)
    · exact two_short ((rotC3 1).toEmbedding.trans fc)
        (by rw [hrot0]; exact hl2) (by rw [hrot0]; exact hl0)
    · exact two_short ((rotC3 2).toEmbedding.trans fc)
        (by rw [hrot0]; exact hl0) (by rw [hrot0]; exact hl1)
    · exact two_short fc hl1 hl2
  · rintro (⟨k, hk | hk⟩ | ⟨f, _⟩ | ⟨t, ⟨k, rfl | rfl⟩, ⟨f, _⟩⟩)
    · exact distGraph_three_connected_of_hasThreeInducedCopy_htGraph_smallCycle hG (by omega)
        fc (by omega) (gcd_three_eq_one_of_not_dvd (by omega)) hk
    · exact distGraph_three_connected_of_hasThreeInducedCopy_htGraph_smallCycle hG (by omega)
        fc (by omega) (gcd_three_eq_one_of_not_dvd (by omega)) hk
    · exact distGraph_three_connected_of_unicyclic_copy_of_cycle_dist c3F1Graph_isUnicyclic hG
        distGraph_three_c3F1Graph_connected c3F1Graph_rad f
    · exact distGraph_three_connected_of_unicyclic_copy_of_cycle_dist
        (c3FtGraph_isUnicyclic (3 * k)) hG
        (distGraph_three_c3FtGraph_connected (by omega)) (c3FtGraph_rad (3 * k)) f
    · exact distGraph_three_connected_of_unicyclic_copy_of_cycle_dist
        (c3FtGraph_isUnicyclic (3 * k + 2)) hG
        (distGraph_three_c3FtGraph_connected (by omega)) (c3FtGraph_rad (3 * k + 2)) f

end UnicyclicC3Characterization

end Papers.arxiv_2403_06132
