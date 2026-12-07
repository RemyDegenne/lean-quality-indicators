module

public import PaperLib.Combinatorics.SimpleGraph.GraphBurning
public import PaperLib.Combinatorics.SimpleGraph.TreeSplitting

/-!
# Spanning-Tree Burning Reduction and the Connected Burning Bound

This module establishes induced spanning-tree extension, the Bonato--Janssen--Roshanbin
spanning-tree reduction for graph burning, Jordan's geodesic center bound on trees, the
Bessy--Bonato--Janssen--Rautenbach--Roshanbin (`[BBJRR18]`) tree ball-cover theorem, and the
universal connected burning bound $\beta(G) \le \sqrt{2|V|}$:

1. **Induced spanning-tree extension and spanning-tree burning reduction
   (`SimpleGraph.Connected.exists_isTree_le_induce_eq`,
   `SimpleGraph.Connected.exists_isTree_le_burningNumber_eq`)**: every tree inside an induced
   subgraph `G.induce S` of a connected graph `G` extends to a spanning tree `T ≤ G` with
   `T.induce S = T₀`, and every finite connected graph `G` admits a spanning tree `T ≤ G` with
   `T.burningNumber = G.burningNumber`.
2. **Jordan geodesic center and rooted sector--bridge complementation
   (`SimpleGraph.IsTree.dist_uniquePath_getVert_half_le`,
   `SimpleGraph.IsTree.sector_eq_bridgeReachSet_treeParent`,
   `SimpleGraph.IsTree.compl_sector_eq_bridgeReachSet_treeParent`)**: the midpoint of any
   diameter-realizing path in a tree lies within distance `d - d / 2` of every vertex, and for any
   non-root vertex `a ≠ o` the rooted sector `hT.sector o a` equals
   `T.bridgeReachSet a (hT.treeParent o a)` while its complement induces a subtree.
3. **`[BBJRR18]` tree ball-cover theorem and connected burning bound
   (`SimpleGraph.IsTree.exists_iUnion_closedBallFinset_eq_univ_of_two_mul_card_le`,
   `SimpleGraph.IsTree.exists_biUnion_closedBallFinset_eq_univ_of_two_mul_card_le`,
   `SimpleGraph.Connected.burningNumber_sq_le_two_mul_card`,
   `SimpleGraph.Connected.burningNumber_le_sqrt_two_mul_card`)**: for any nonempty finite set
   `R : Finset ℕ` of distinct radii satisfying `2 * Fintype.card V ≤ ∑ x ∈ R, (2 * x + 3)`, every
   finite tree `T` is covered by closed balls of radii `x ∈ R`, yielding
   `G.burningNumber ^ 2 ≤ 2 * Fintype.card V` and
   `(G.burningNumber : ℝ) ≤ Real.sqrt (2 * Fintype.card V)` for every finite connected graph `G`.
4. **Star burning numbers, `[Nontrivial]` equality witnesses, and disconnected counterexamples**:
   `(starGraph r).burningNumber = 2` on `[Nontrivial V]` (specialized to `starGraph (0 : Fin 4)`),
   exact equality `(pathGraph 2).burningNumber ^ 2 = 2 * Fintype.card (Fin 2)` on `Fin 2`, and
   sharpness refutations of both bounds on the disconnected graph `(⊥ : SimpleGraph (Fin 3))`.

## Main declarations

- `SimpleGraph.Connected.exists_isTree_le_induce_eq`,
  `SimpleGraph.Connected.exists_isTree_le_burningNumber_eq`
- `SimpleGraph.IsTree.dist_uniquePath_getVert_half_le`,
  `SimpleGraph.IsTree.sector_eq_bridgeReachSet_treeParent`,
  `SimpleGraph.IsTree.compl_sector_eq_bridgeReachSet_treeParent`
- `SimpleGraph.IsTree.exists_iUnion_closedBallFinset_eq_univ_of_two_mul_card_le`,
  `SimpleGraph.IsTree.exists_biUnion_closedBallFinset_eq_univ_of_two_mul_card_le`
- `SimpleGraph.IsTree.burningNumber_sq_le_two_mul_card`,
  `SimpleGraph.Connected.burningNumber_sq_le_two_mul_card`,
  `SimpleGraph.IsTree.burningNumber_le_sqrt_two_mul_card`,
  `SimpleGraph.Connected.burningNumber_le_sqrt_two_mul_card`
- `SimpleGraph.burningNumber_starGraph_of_nontrivial`,
  `SimpleGraph.burningNumber_starGraph_fin_four`,
  `SimpleGraph.burningNumber_pathGraph_two`,
  `SimpleGraph.burningNumber_sq_pathGraph_two_eq_two_mul_card`,
  `SimpleGraph.not_burningNumber_sq_le_two_mul_card_bot_fin_three`,
  `SimpleGraph.not_burningNumber_le_sqrt_two_mul_card_bot_fin_three`
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Induced Spanning-Tree Extension and Spanning-Tree Burning Reduction -/

section SpanningTreeReduction

section InduceExtension
variable {V : Type*} {G : SimpleGraph V}

private lemma mem_of_walk_map_subtype {S : Set V} {T₀ : SimpleGraph S} {u v : V}
    (p : (T₀.map Subtype.val).Walk u v) (hu : u ∈ S) :
    ∀ w ∈ p.support, w ∈ S := by
  let emb : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  induction p with
  | nil =>
    intro w hw
    simp only [Walk.support_nil, List.mem_singleton] at hw
    exact hw ▸ hu
  | cons hadj _ ih =>
    obtain ⟨_, b, -, -, hb⟩ := (map_adj emb T₀ _ _).mp hadj
    intro w hw
    rw [Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw'
    · exact hu
    · exact ih (hb ▸ b.2) w hw'

private lemma isAcyclic_map_subtype (S : Set V) {T₀ : SimpleGraph S} (hT₀ : T₀.IsAcyclic) :
    (T₀.map Subtype.val).IsAcyclic := by
  let emb : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let H : SimpleGraph V := T₀.map emb
  have hind : H.induce S = T₀ := by
    ext ⟨a, ha⟩ ⟨b, hb⟩
    exact map_adj_apply (f := emb)
  intro v c hc
  obtain ⟨a, _, -, ha, -⟩ := (map_adj emb T₀ _ _).mp (c.adj_snd hc.not_nil)
  have hv : v ∈ S := ha ▸ a.2
  have hw : ∀ w ∈ c.support, w ∈ S := mem_of_walk_map_subtype c hv
  let c₀ : (H.induce S).Walk ⟨v, hv⟩ ⟨v, hv⟩ := c.induce S hw
  have hmap : (c₀.map (Embedding.induce S).toHom).IsCycle := by
    rwa [Walk.map_induce]
  have hc₀ : c₀.IsCycle :=
    (Walk.isCycle_map_iff_of_injective Subtype.val_injective).mp hmap
  have hacyc_ind : (H.induce S).IsAcyclic := hind.symm ▸ hT₀
  exact hacyc_ind c₀ hc₀

/-- Every tree `T₀ ≤ G.induce S` on a vertex subset `S : Set V` of a connected simple graph `G`
extends to a spanning tree `T ≤ G` whose induced subgraph on `S` equals `T₀`. -/
theorem Connected.exists_isTree_le_induce_eq (hG : G.Connected) (S : Set V) {T₀ : SimpleGraph S}
    (hT₀_le : T₀ ≤ G.induce S) (hT₀ : T₀.IsTree) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ T.induce S = T₀ := by
  let emb : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let H : SimpleGraph V := T₀.map emb
  have hHG : H ≤ G := by
    intro u v huv
    obtain ⟨a, b, hab, ha, hb⟩ := (map_adj emb T₀ u v).mp huv
    exact ha ▸ hb ▸ hT₀_le hab
  obtain ⟨T, hHT, hTG, hT⟩ :=
    hG.exists_isTree_le_of_le_of_isAcyclic hHG (isAcyclic_map_subtype S hT₀.isAcyclic)
  have hle : T₀ ≤ T.induce S := fun a b hab ↦ hHT ((map_adj_apply (f := emb)).mpr hab)
  have : Nonempty S := hT₀.connected.nonempty
  have hmax : Maximal IsAcyclic T₀ := maximal_isAcyclic_iff_isTree.mpr hT₀
  exact ⟨T, hTG, hT, le_antisymm (hmax.le_of_ge (hT.isAcyclic.induce S) hle) hle⟩

end InduceExtension

section BurningTreeReduction

private lemma exists_pred_adj_of_not_root {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {b : ℕ} (x : Fin (b + 1) → V) (τ : V → ℕ) (hτ_le : ∀ v k, τ v ≤ k.val + G.dist (x k) v)
    (hτ_att : ∀ v, ∃ k : Fin (b + 1), k.val + G.dist (x k) v = τ v) {v : V}
    (hnot : ¬ ∃ k : Fin (b + 1), x k = v ∧ k.val = τ v) :
    ∃ u : V, G.Adj u v ∧ τ u + 1 ≤ τ v := by
  obtain ⟨k, hk⟩ := hτ_att v
  have hne : v ≠ x k := fun h ↦ by subst h; rw [dist_self, add_zero] at hk; exact hnot ⟨k, rfl, hk⟩
  obtain ⟨q, -, hq_len⟩ := hG.exists_path_of_dist v (x k)
  have hq_nil : ¬ q.Nil := Walk.not_nil_of_ne hne
  have hadj : G.Adj q.snd v := (q.adj_snd hq_nil).symm
  have htail : q.tail.length + 1 = G.dist (x k) v := by
    rw [Walk.length_tail_add_one hq_nil, hq_len, dist_comm]
  have hdu : G.dist (x k) q.snd ≤ q.tail.length := dist_comm (u := x k) ▸ dist_le q.tail
  have hle := hτ_le q.snd k
  exact ⟨q.snd, hadj, by omega⟩

private lemma isAcyclic_parentForest {V : Type*} (τ : V → ℕ) (isRoot : V → Prop) (par : V → V)
    (hpar_lt : ∀ v, ¬ isRoot v → τ (par v) + 1 ≤ τ v) :
    (SimpleGraph.fromRel fun u v ↦ ¬ isRoot v ∧ u = par v).IsAcyclic := by
  classical
  let F : SimpleGraph V := SimpleGraph.fromRel fun u v ↦ ¬ isRoot v ∧ u = par v
  intro v₀ c hc
  let S : Finset V := c.support.toFinset
  obtain ⟨w, hwS, hw_max⟩ :=
    Finset.exists_max_image S τ ⟨v₀, List.mem_toFinset.mpr c.start_mem_support⟩
  have hw : w ∈ c.support := List.mem_toFinset.mp hwS
  let c' : F.Walk w w := c.rotate w hw
  have hc' : c'.IsCycle := hc.rotate hw
  have hnn : ¬ c'.Nil := hc'.not_nil
  have hadj₁ : F.Adj w c'.snd := c'.adj_snd hnn
  have hadj₂ : F.Adj w c'.penultimate := (c'.adj_penultimate hnn).symm
  have hu₁_mem : c'.snd ∈ S := by
    rw [List.mem_toFinset, ← Walk.mem_support_rotate_iff c w hw]; exact c'.getVert_mem_support 1
  have hu₂_mem : c'.penultimate ∈ S := by
    rw [List.mem_toFinset, ← Walk.mem_support_rotate_iff c w hw]
    exact c'.getVert_mem_support (c'.length - 1)
  have hle₁ : τ c'.snd ≤ τ w := hw_max c'.snd hu₁_mem
  have hle₂ : τ c'.penultimate ≤ τ w := hw_max c'.penultimate hu₂_mem
  have hu₁_eq : c'.snd = par w := by
    rcases (fromRel_adj _ _ _).mp hadj₁ with ⟨-, ⟨hnr, hpar⟩ | ⟨_, hpar⟩⟩
    · have := hpar_lt c'.snd hnr; rw [← hpar] at this; omega
    · exact hpar
  have hu₂_eq : c'.penultimate = par w := by
    rcases (fromRel_adj _ _ _).mp hadj₂ with ⟨-, ⟨hnr, hpar⟩ | ⟨_, hpar⟩⟩
    · have := hpar_lt c'.penultimate hnr; rw [← hpar] at this; omega
    · exact hpar
  exact hc'.snd_ne_penultimate (hu₁_eq.trans hu₂_eq.symm)

/-- **Bonato--Janssen--Roshanbin Spanning-Tree Burning Reduction**: every finite connected simple
graph `G` contains a spanning tree `T ≤ G` with `T.burningNumber = G.burningNumber`. -/
theorem Connected.exists_isTree_le_burningNumber_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ T.burningNumber = G.burningNumber := by
  classical
  have : Nonempty V := hG.nonempty
  obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero G.burningNumber_pos.ne'
  have hmem := hb ▸ G.exists_isBurningSeq_burningNumber
  obtain ⟨x, hx⟩ := hmem
  let f : V → Fin (b + 1) → ℕ := fun v k ↦ k.val + G.dist (x k) v
  let τ : V → ℕ := fun v ↦ Finset.univ.inf' Finset.univ_nonempty (f v)
  have hτ_le : ∀ v k, τ v ≤ k.val + G.dist (x k) v := fun v k ↦
    Finset.inf'_le (f v) (Finset.mem_univ k)
  have hτ_att : ∀ v, ∃ k : Fin (b + 1), k.val + G.dist (x k) v = τ v := fun v ↦ by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (f v); exact ⟨k, hk.symm⟩
  have hτ_le_b : ∀ v, τ v ≤ b := fun v ↦ by
    obtain ⟨k, hk⟩ := hG.isBurningSeq_succ_iff.mp hx v; have hle := hτ_le v k; omega
  let isRoot : V → Prop := fun v ↦ ∃ k : Fin (b + 1), x k = v ∧ k.val = τ v
  have hex_par : ∀ v, ¬ isRoot v → ∃ u : V, G.Adj u v ∧ τ u + 1 ≤ τ v := fun v hv ↦
    exists_pred_adj_of_not_root hG x τ hτ_le hτ_att hv
  let par : V → V := fun v ↦ if hv : isRoot v then v else Classical.choose (hex_par v hv)
  have hpar_adj : ∀ v, ¬ isRoot v → G.Adj (par v) v := fun v hv ↦ by
    simp only [par, hv, ↓reduceDIte]; exact (Classical.choose_spec (hex_par v hv)).1
  have hpar_lt : ∀ v, ¬ isRoot v → τ (par v) + 1 ≤ τ v := fun v hv ↦ by
    simp only [par, hv, ↓reduceDIte]; exact (Classical.choose_spec (hex_par v hv)).2
  let F : SimpleGraph V := SimpleGraph.fromRel fun u v ↦ ¬ isRoot v ∧ u = par v
  have hFG : F ≤ G := by
    intro u v huv
    rcases (fromRel_adj _ _ _).mp huv with ⟨-, ⟨hnr, rfl⟩ | ⟨hnr, rfl⟩⟩
    · exact hpar_adj v hnr
    · exact (hpar_adj u hnr).symm
  have hF_acyc : F.IsAcyclic := isAcyclic_parentForest τ isRoot par hpar_lt
  have hF_burn_aux : ∀ n : ℕ, ∀ v : V, τ v = n →
      ∃ k : Fin (b + 1), k.val ≤ τ v ∧ F.edist (x k) v ≤ (τ v - k.val : ℕ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v hvn
      by_cases hrv : isRoot v
      · obtain ⟨k, rfl, hk⟩ := hrv; exact ⟨k, hk.le, by simp⟩
      · have hlt := hpar_lt v hrv
        obtain ⟨k, hk_le, hk_ed⟩ := ih (τ (par v)) (by omega) (par v) rfl
        have hadjF : F.Adj (par v) v :=
          (fromRel_adj _ _ _).mpr ⟨(hpar_adj v hrv).ne, .inl ⟨hrv, rfl⟩⟩
        have hed1 : F.edist (par v) v ≤ 1 := edist_le_one_iff_adj_or_eq.mpr (.inl hadjF)
        refine ⟨k, by omega, ?_⟩
        calc
          F.edist (x k) v ≤ F.edist (x k) (par v) + F.edist (par v) v := F.edist_triangle
          _ ≤ (τ (par v) - k.val : ℕ) + 1 := add_le_add hk_ed hed1
          _ ≤ (τ v - k.val : ℕ) := by
            exact_mod_cast (show τ (par v) - k.val + 1 ≤ τ v - k.val by omega)
  have hF_seq : F.IsBurningSeq (b + 1) x := by
    rw [SimpleGraph.isBurningSeq_succ_iff]
    intro v
    obtain ⟨k, hk_le, hk_ed⟩ := hF_burn_aux (τ v) v rfl
    have hvb := hτ_le_b v
    exact ⟨k, hk_ed.trans (Nat.cast_le.mpr (by omega : τ v - k.val ≤ b - k.val))⟩
  obtain ⟨T, hFT, hTG, hT⟩ := hG.exists_isTree_le_of_le_of_isAcyclic hFG hF_acyc
  have hT_le : T.burningNumber ≤ G.burningNumber :=
    hb ▸ T.burningNumber_le_of_isBurningSeq (hF_seq.mono_graph hFT)
  exact ⟨T, hTG, hT, le_antisymm hT_le (burningNumber_anti hTG)⟩

end BurningTreeReduction

end SpanningTreeReduction

/-! ### 2. Jordan Geodesic Center and Rooted Sector--Bridge Complementation -/

section JordanCenterAndSectors
variable {V : Type*} {T : SimpleGraph V}

private lemma dist_getVert_le_sub_of_connected (hT : T.Connected) {u v : V} (p : T.Walk u v)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ p.length) :
    T.dist (p.getVert a) (p.getVert b) ≤ b - a := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    simp
  | succ b ih =>
    by_cases hba : a = b + 1
    · subst hba; simp
    · have hadj : T.Adj (p.getVert b) (p.getVert (b + 1)) := p.adj_getVert_succ (by omega)
      have h1 := ih (by omega) (by omega)
      have h2 : T.dist (p.getVert b) (p.getVert (b + 1)) = 1 := dist_eq_one_iff_adj.mpr hadj
      have htri : T.dist (p.getVert a) (p.getVert (b + 1)) ≤
          T.dist (p.getVert a) (p.getVert b) + T.dist (p.getVert b) (p.getVert (b + 1)) :=
        hT.dist_triangle
      omega

private lemma IsTree.dist_uniquePath_getVert_eq_sub (hT : T.IsTree) {u v : V} {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ T.dist u v) :
    T.dist ((hT.uniquePath u v).getVert a) ((hT.uniquePath u v).getVert b) = b - a := by
  set p := hT.uniquePath u v
  have hlen : p.length = T.dist u v := hT.uniquePath_length_eq_dist u v
  have hb' : b ≤ p.length := hlen.symm ▸ hb
  have h1 : T.dist u (p.getVert a) ≤ a := by
    simpa using dist_getVert_le_sub_of_connected hT.connected p (Nat.zero_le a) (hab.trans hb')
  have h2 : T.dist (p.getVert a) (p.getVert b) ≤ b - a :=
    dist_getVert_le_sub_of_connected hT.connected p hab hb'
  have h3 : T.dist (p.getVert b) v ≤ p.length - b := by
    simpa [Walk.getVert_length] using dist_getVert_le_sub_of_connected hT.connected p hb' le_rfl
  have htri₁ : T.dist u v ≤ T.dist u (p.getVert b) + T.dist (p.getVert b) v :=
    hT.connected.dist_triangle
  have htri₂ : T.dist u (p.getVert b) ≤
      T.dist u (p.getVert a) + T.dist (p.getVert a) (p.getVert b) :=
    hT.connected.dist_triangle
  omega

/-- **Jordan Geodesic Center Bound**: if `(u₀, v₀)` maximizes pairwise distance in a tree `T`, then
the midpoint `(hT.uniquePath u₀ v₀).getVert (T.dist u₀ v₀ / 2)` lies within distance
`T.dist u₀ v₀ - T.dist u₀ v₀ / 2` of every vertex `z : V`. -/
theorem IsTree.dist_uniquePath_getVert_half_le (hT : T.IsTree) {u₀ v₀ : V}
    (hd : ∀ a b : V, T.dist a b ≤ T.dist u₀ v₀) (z : V) :
    T.dist ((hT.uniquePath u₀ v₀).getVert (T.dist u₀ v₀ / 2)) z ≤
      T.dist u₀ v₀ - T.dist u₀ v₀ / 2 := by
  classical
  set d : ℕ := T.dist u₀ v₀
  set p : T.Walk u₀ v₀ := hT.uniquePath u₀ v₀
  have hp_len : p.length = d := hT.uniquePath_length_eq_dist u₀ v₀
  set c₀ : V := p.getVert (d / 2)
  let q : T.Walk z c₀ := hT.uniquePath z c₀
  let I : Finset V := p.support.toFinset ∩ q.support.toFinset
  have hc₀_I : c₀ ∈ I := Finset.mem_inter.mpr
    ⟨List.mem_toFinset.mpr (p.getVert_mem_support (d / 2)),
      List.mem_toFinset.mpr q.end_mem_support⟩
  obtain ⟨w, hwI, hw_min⟩ := Finset.exists_min_image I (fun y ↦ T.dist z y) ⟨c₀, hc₀_I⟩
  have hwp : w ∈ p.support := List.mem_toFinset.mp (Finset.mem_inter.mp hwI).1
  have hwq : w ∈ q.support := List.mem_toFinset.mp (Finset.mem_inter.mp hwI).2
  let q₁ : T.Walk z w := hT.uniquePath z w
  have hq₁_eq : q.takeUntil w hwq = q₁ :=
    hT.uniquePath_eq_of_isPath ((hT.uniquePath_isPath z c₀).takeUntil hwq)
  have hq₁_only : ∀ y ∈ q₁.support, y ∈ p.support → y = w := by
    intro y hy₁ hyp
    have hyq : y ∈ q.support := Walk.support_takeUntil_subset_support q hwq (hq₁_eq.symm ▸ hy₁)
    have hyI : y ∈ I := Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hyp, List.mem_toFinset.mpr hyq⟩
    have hmin := hw_min y hyI
    have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support hy₁
    have h0 : T.dist y w = 0 := by omega
    exact hT.connected.dist_eq_zero_iff.mp h0
  have hp_split := hT.uniquePath_append_of_mem_support hwp
  have hsub_u : ∀ y ∈ (hT.uniquePath w u₀).support, y ∈ p.support := by
    intro y hy
    rw [← hT.uniquePath_reverse u₀ w, Walk.support_reverse, List.mem_reverse] at hy
    change y ∈ (hT.uniquePath u₀ v₀).support
    rw [← hp_split]
    exact (Walk.mem_support_append_iff _ _).mpr (.inl hy)
  have hsub_v : ∀ y ∈ (hT.uniquePath w v₀).support, y ∈ p.support := by
    intro y hy
    change y ∈ (hT.uniquePath u₀ v₀).support
    rw [← hp_split]
    exact (Walk.mem_support_append_iff _ _).mpr (.inr hy)
  have hpath_append : ∀ {x : V} (r : T.Walk w x), r.IsPath →
      (∀ y ∈ r.support, y ∈ p.support) → (q₁.append r).IsPath := by
    intro x r hr hsub
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
    have hr_nodup := r.isPath_def.mp hr
    refine ⟨(hT.uniquePath_isPath z w).support_nodup, hr_nodup.tail, fun y hy₁ z' hyr hyz' ↦ ?_⟩
    subst hyz'
    have hyw : y = w := hq₁_only y hy₁ (hsub y (List.mem_of_mem_tail hyr))
    cases r with
    | nil => simp at hyr
    | cons _ _ =>
      rw [Walk.support_cons, List.nodup_cons] at hr_nodup
      exact hr_nodup.1 (hyw ▸ hyr)
  have hlen_u : T.dist z w + T.dist w u₀ ≤ d := by
    have hp_zu := hpath_append (hT.uniquePath w u₀) (hT.uniquePath_isPath w u₀) hsub_u
    have heq := hT.uniquePath_eq_of_isPath hp_zu
    have hlen := congrArg Walk.length heq
    rw [Walk.length_append, hT.uniquePath_length_eq_dist, hT.uniquePath_length_eq_dist,
      hT.uniquePath_length_eq_dist] at hlen
    exact hlen.trans_le (hd z u₀)
  have hlen_v : T.dist z w + T.dist w v₀ ≤ d := by
    have hp_zv := hpath_append (hT.uniquePath w v₀) (hT.uniquePath_isPath w v₀) hsub_v
    have heq := hT.uniquePath_eq_of_isPath hp_zv
    have hlen := congrArg Walk.length heq
    rw [Walk.length_append, hT.uniquePath_length_eq_dist, hT.uniquePath_length_eq_dist,
      hT.uniquePath_length_eq_dist] at hlen
    exact hlen.trans_le (hd z v₀)
  obtain ⟨k, hkw, hk_le⟩ := Walk.mem_support_iff_exists_getVert.mp hwp
  rw [hp_len] at hk_le
  have hduw : T.dist w u₀ = k := by
    rw [dist_comm, ← hkw]
    simpa using hT.dist_uniquePath_getVert_eq_sub (Nat.zero_le k) hk_le
  have hdwv : T.dist w v₀ = d - k := by
    rw [← hkw]
    have h := hT.dist_uniquePath_getVert_eq_sub hk_le (le_refl d)
    have hvend : p.getVert d = v₀ := by rw [← hp_len, Walk.getVert_length]
    rwa [hvend] at h
  rw [dist_comm]
  have htri : T.dist z c₀ ≤ T.dist z w + T.dist w c₀ := hT.connected.dist_triangle
  rcases le_total k (d / 2) with hkd | hdk
  · have hdwc : T.dist w c₀ = d / 2 - k := by
      rw [← hkw]
      exact hT.dist_uniquePath_getVert_eq_sub hkd (Nat.div_le_self d 2)
    omega
  · have hdwc : T.dist w c₀ = k - d / 2 := by
      rw [dist_comm, ← hkw]
      exact hT.dist_uniquePath_getVert_eq_sub hdk hk_le
    omega

/-- In a tree `T` rooted at `o`, the sector below any non-root vertex `a ≠ o` coincides with the
bridge reachability set `T.bridgeReachSet a (hT.treeParent o a)`. -/
theorem IsTree.sector_eq_bridgeReachSet_treeParent (hT : T.IsTree) {o a : V} (ha : a ≠ o) :
    hT.sector o a = T.bridgeReachSet a (hT.treeParent o a) := by
  let pa := hT.treeParent o a
  have hchild : hT.IsChild o pa a := hT.isChild_treeParent ha
  have hadj : T.Adj pa a := hchild.adj
  have hbr : T.IsBridge s(pa, a) := hT.isBridge_of_adj hadj
  have hdist_oa : T.dist o a = T.dist o pa + 1 := (hT.isChild_iff_adj_and_dist_eq.mp hchild).2
  have ho_pa : o ∈ T.bridgeReachSet pa a := by
    by_contra ho_not
    have ho_a : o ∈ T.bridgeReachSet a pa :=
      (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr o).mpr ho_not
    have ho_sec : o ∈ hT.sector pa a := hT.bridgeReachSet_eq_sector hadj ▸ ho_a
    have hadd := hT.isAncestor_iff_dist_add_dist_eq.mp ho_sec
    rw [dist_eq_one_iff_adj.mpr hadj, dist_comm (u := a), dist_comm (u := pa)] at hadd
    omega
  ext z
  rw [IsTree.mem_sector_iff, hT.isAncestor_iff_dist_add_dist_eq]
  constructor
  · intro hadd
    by_contra hz_not
    have hz_pa : z ∈ T.bridgeReachSet pa a :=
      (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem
        (by rwa [Sym2.eq_swap]) z).mpr hz_not
    have hbr_swap : T.IsBridge s(a, pa) := by rwa [Sym2.eq_swap]
    have hd_az := hbr_swap.dist_eq_add_one_add_of_adj hadj.symm
      (T.self_mem_bridgeReachSet a pa) hz_pa
    rw [dist_self, zero_add] at hd_az
    have htri : T.dist o z ≤ T.dist o pa + T.dist pa z := hT.connected.dist_triangle
    omega
  · intro hz_a
    have hd_oz := hbr.dist_eq_add_one_add_of_adj hadj ho_pa hz_a
    omega

/-- In a tree `T` rooted at `o`, the complement of the sector below any non-root vertex `a ≠ o`
equals `T.bridgeReachSet (hT.treeParent o a) a`. -/
theorem IsTree.compl_sector_eq_bridgeReachSet_treeParent (hT : T.IsTree) {o a : V} (ha : a ≠ o) :
    (hT.sector o a)ᶜ = T.bridgeReachSet (hT.treeParent o a) a := by
  have hadj : T.Adj (hT.treeParent o a) a := hT.adj_treeParent ha
  have hbr : T.IsBridge s(a, hT.treeParent o a) := hT.isBridge_of_adj hadj.symm
  rw [hT.sector_eq_bridgeReachSet_treeParent ha, hT.connected.preconnected.compl_bridgeReachSet hbr]

private lemma isTree_induce_compl_sector (hT : T.IsTree) {o a : V} (ha : a ≠ o) :
    (T.induce (hT.sector o a)ᶜ).IsTree := by
  rw [hT.compl_sector_eq_bridgeReachSet_treeParent ha]
  exact hT.isTree_induce_bridgeReachSet (hT.treeParent o a) a

end JordanCenterAndSectors

/-! ### 3. `[BBJRR18]` Tree Ball-Cover Theorem and Connected Burning Number Bound -/

section TreeBallCoverAndBound
universe u

private lemma one_add_sum_erase_max'_le :
    ∀ (n : ℕ) {S : Finset ℕ} (hS : S.Nonempty), S.card = n →
      (∀ x ∈ S, 1 ≤ x) → (∀ r ∈ S, ∀ s ∈ S, r < s → 2 * r + 1 ≤ s) →
      1 + ∑ x ∈ S.erase (S.max' hS), (x + 1) ≤ S.max' hS
  | 0, _, hS, hcard, _, _ => (Finset.card_ne_zero.mpr hS hcard).elim
  | 1, S, hS, hcard, hpos, _ => by
    obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp hcard
    simp only [Finset.max'_singleton, Finset.erase_singleton, Finset.sum_empty, add_zero]
    exact hpos m (Finset.mem_singleton_self m)
  | n + 2, S, hS, hcard, hpos, hgap => by
    set m := S.max' hS
    have hm : m ∈ S := Finset.max'_mem S hS
    set S' := S.erase m
    have hcard' : S'.card = n + 1 := by
      rw [Finset.card_erase_of_mem hm, hcard]
      omega
    have hS' : S'.Nonempty := Finset.card_pos.mp (by omega)
    set m' := S'.max' hS'
    have hm'_S' : m' ∈ S' := Finset.max'_mem S' hS'
    have hm'_S : m' ∈ S := Finset.mem_of_mem_erase hm'_S'
    have hm'_ne : m' ≠ m := Finset.ne_of_mem_erase hm'_S'
    have hm'_le : m' ≤ m := Finset.le_max' S m' hm'_S
    have hm'_gap : 2 * m' + 1 ≤ m := hgap m' hm'_S m hm (lt_of_le_of_ne hm'_le hm'_ne)
    have hih : 1 + ∑ x ∈ S'.erase m', (x + 1) ≤ m' :=
      one_add_sum_erase_max'_le (n + 1) hS' hcard'
        (fun x hx ↦ hpos x (Finset.mem_of_mem_erase hx))
        (fun r hr s hs hrs ↦
          hgap r (Finset.mem_of_mem_erase hr) s (Finset.mem_of_mem_erase hs) hrs)
    have hsplit : ∑ x ∈ S', (x + 1) = (m' + 1) + ∑ x ∈ S'.erase m', (x + 1) :=
      (Finset.add_sum_erase S' (fun x ↦ x + 1) hm'_S').symm
    rw [hsplit]
    omega

private lemma sum_two_mul_add_three_le_of_sparse {R : Finset ℕ} (hR : R.Nonempty)
    (hcard2 : 2 ≤ R.card) (hsparse : ∀ r ∈ R, ∀ s ∈ R, 1 ≤ r → r < s → 2 * r + 1 ≤ s) :
    ∑ x ∈ R, (2 * x + 3) ≤ 2 * ((2 * R.max' hR + 1) + (R.card - 1)) := by
  set s_max := R.max' hR
  have hs_max_mem : s_max ∈ R := Finset.max'_mem R hR
  have hs_max_pos : 1 ≤ s_max := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < R.card)
    have ha_le : a ≤ s_max := Finset.le_max' R a ha
    have hb_le : b ≤ s_max := Finset.le_max' R b hb
    omega
  have hlin : ∀ A : Finset ℕ, ∑ x ∈ A, (2 * x + 3) = 2 * (∑ x ∈ A, (x + 1)) + A.card := by
    intro A
    calc
      ∑ x ∈ A, (2 * x + 3) = ∑ x ∈ A, (2 * (x + 1) + 1) :=
        Finset.sum_congr rfl fun x _ ↦ by ring
      _ = (∑ x ∈ A, 2 * (x + 1)) + ∑ _x ∈ A, 1 := Finset.sum_add_distrib
      _ = 2 * (∑ x ∈ A, (x + 1)) + A.card := by rw [← Finset.mul_sum]; simp
  by_cases h0 : 0 ∈ R
  · set S := R.erase 0
    have hs_S : s_max ∈ S := Finset.mem_erase.mpr ⟨by omega, hs_max_mem⟩
    have hS : S.Nonempty := ⟨s_max, hs_S⟩
    have hmax_S : S.max' hS = s_max := le_antisymm
      (Finset.max'_le S hS s_max fun x hx ↦ Finset.le_max' R x (Finset.mem_of_mem_erase hx))
      (Finset.le_max' S s_max hs_S)
    have hpos_S : ∀ x ∈ S, 1 ≤ x := fun x hx ↦ by
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      omega
    have hgap_S : ∀ r ∈ S, ∀ s ∈ S, r < s → 2 * r + 1 ≤ s := fun r hr s hs hrs ↦
      hsparse r (Finset.mem_of_mem_erase hr) s (Finset.mem_of_mem_erase hs) (hpos_S r hr) hrs
    have hbound := one_add_sum_erase_max'_le S.card hS rfl hpos_S hgap_S
    rw [hmax_S] at hbound
    have hp0 : ∑ x ∈ R, (2 * x + 3) = 3 + ∑ x ∈ S, (2 * x + 3) :=
      (Finset.add_sum_erase R (fun x ↦ 2 * x + 3) h0).symm
    have hps : ∑ x ∈ S, (2 * x + 3) = (2 * s_max + 3) + ∑ x ∈ S.erase s_max, (2 * x + 3) :=
      (Finset.add_sum_erase S (fun x ↦ 2 * x + 3) hs_S).symm
    have hcard_S : S.card = R.card - 1 := Finset.card_erase_of_mem h0
    have hcard_Se : (S.erase s_max).card = S.card - 1 := Finset.card_erase_of_mem hs_S
    rw [hp0, hps, hlin (S.erase s_max), hcard_Se, hcard_S]
    omega
  · have hpos_R : ∀ x ∈ R, 1 ≤ x := fun x hx ↦ by
      have hx0 : x ≠ 0 := fun h ↦ h0 (h ▸ hx)
      omega
    have hgap_R : ∀ r ∈ R, ∀ s ∈ R, r < s → 2 * r + 1 ≤ s := fun r hr s hs hrs ↦
      hsparse r hr s hs (hpos_R r hr) hrs
    have hbound : 1 + ∑ x ∈ R.erase s_max, (x + 1) ≤ s_max :=
      one_add_sum_erase_max'_le R.card hR rfl hpos_R hgap_R
    have hpr : ∑ x ∈ R, (2 * x + 3) = (2 * s_max + 3) + ∑ x ∈ R.erase s_max, (2 * x + 3) :=
      (Finset.add_sum_erase R (fun x ↦ 2 * x + 3) hs_max_mem).symm
    have hcard_Re : (R.erase s_max).card = R.card - 1 := Finset.card_erase_of_mem hs_max_mem
    rw [hpr, hlin (R.erase s_max), hcard_Re]
    omega

private lemma dist_val_le_induce {V : Type u} {T : SimpleGraph V} {S : Set V}
    (hS : (T.induce S).Connected) (u v : S) :
    T.dist u.1 v.1 ≤ (T.induce S).dist u v := by
  obtain ⟨q, -, hq_len⟩ := hS.exists_path_of_dist u v
  rw [← hq_len]
  exact (dist_le (q.map (Embedding.induce S).toHom)).trans_eq (q.length_map _)

private lemma peel_sector_cover {V : Type u} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {R : Finset ℕ} (hcard2 : 2 ≤ R.card) (hcard : 2 * Fintype.card V ≤ ∑ x ∈ R, (2 * x + 3))
    {u₀ a c_a : V} (ha : a ≠ u₀) {t : ℕ} (ht_mem : t ∈ R)
    (hcov_sec : ∀ z ∈ hT.sector u₀ a, T.dist c_a z ≤ t)
    (hsize : 2 * t + 3 ≤ 2 * (hT.sector u₀ a).ncard)
    (ih : ∀ {W : Type u} [Fintype W] {T' : SimpleGraph W}, T'.IsTree →
      ∀ {R' : Finset ℕ}, R'.card = R.card - 1 → R'.Nonempty →
      2 * Fintype.card W ≤ ∑ x ∈ R', (2 * x + 3) →
      ∃ c' : ℕ → W, ∀ z : W, ∃ x ∈ R', T'.dist (c' x) z ≤ x) :
    ∃ c : ℕ → V, ∀ z : V, ∃ x ∈ R, T.dist (c x) z ≤ x := by
  classical
  set D : Set V := hT.sector u₀ a
  set S : Set V := Dᶜ
  have hS_tree : (T.induce S).IsTree := isTree_induce_compl_sector hT ha
  set R' : Finset ℕ := R.erase t
  have hR'_card : R'.card = R.card - 1 := Finset.card_erase_of_mem ht_mem
  have hR'_ne : R'.Nonempty := Finset.card_pos.mp (by omega)
  have hpart : S.ncard + D.ncard = Fintype.card V := by
    have h : D.ncard + S.ncard = Nat.card V := Set.ncard_add_ncard_compl D
    rw [Nat.card_eq_fintype_card] at h
    omega
  have hcard_S_eq : Fintype.card S = S.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hsum_split : ∑ x ∈ R, (2 * x + 3) = (2 * t + 3) + ∑ x ∈ R', (2 * x + 3) :=
    (Finset.add_sum_erase R (fun x ↦ 2 * x + 3) ht_mem).symm
  have hcard_S : 2 * Fintype.card S ≤ ∑ x ∈ R', (2 * x + 3) := by omega
  obtain ⟨c', hc'⟩ := ih hS_tree hR'_card hR'_ne hcard_S
  refine ⟨fun x ↦ if x = t then c_a else (c' x).1, fun z ↦ ?_⟩
  by_cases hz : z ∈ D
  · exact ⟨t, ht_mem, by simp [hcov_sec z hz]⟩
  · obtain ⟨x, hxR', hdist⟩ := hc' ⟨z, hz⟩
    have hxt : x ≠ t := Finset.ne_of_mem_erase hxR'
    have hxR : x ∈ R := Finset.mem_of_mem_erase hxR'
    refine ⟨x, hxR, ?_⟩
    simp only [hxt, ↓reduceIte]
    exact (dist_val_le_induce hS_tree.connected (c' x) ⟨z, hz⟩).trans hdist

private lemma sparse_path_cover {V : Type u} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {R : Finset ℕ} (hR : R.Nonempty) {u₀ v₀ : V} (hd : 2 * R.max' hR + 1 ≤ T.dist u₀ v₀)
    (hv_card : Fintype.card V ≤ (2 * R.max' hR + 1) + (R.card - 1)) :
    ∃ c : ℕ → V, ∀ z : V, ∃ x ∈ R, T.dist (c x) z ≤ x := by
  classical
  set s_max := R.max' hR
  have hs_max_mem : s_max ∈ R := Finset.max'_mem R hR
  set d := T.dist u₀ v₀
  set p := hT.uniquePath u₀ v₀
  set c_max : V := p.getVert s_max
  let B : Finset V := (Finset.range (2 * s_max + 1)).image fun k ↦ p.getVert k
  have hinj_B : Set.InjOn (fun k ↦ p.getVert k) (Finset.range (2 * s_max + 1) : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    dsimp only at heq
    rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
    rcases le_total k₁ k₂ with hle | hle
    · have h0 : T.dist (p.getVert k₁) (p.getVert k₂) = k₂ - k₁ :=
        hT.dist_uniquePath_getVert_eq_sub hle (by omega : k₂ ≤ d)
      rw [heq, dist_self] at h0; omega
    · have h0 : T.dist (p.getVert k₂) (p.getVert k₁) = k₁ - k₂ :=
        hT.dist_uniquePath_getVert_eq_sub hle (by omega : k₁ ≤ d)
      rw [heq, dist_self] at h0; omega
  have hB_card : B.card = 2 * s_max + 1 := by
    rw [Finset.card_image_of_injOn hinj_B, Finset.card_range]
  have hB_cov : ∀ y ∈ B, T.dist c_max y ≤ s_max := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_range] at hk
    rcases le_total k s_max with hks | hsk
    · rw [dist_comm]
      have h : T.dist (p.getVert k) c_max = s_max - k :=
        hT.dist_uniquePath_getVert_eq_sub hks (by omega : s_max ≤ d)
      omega
    · have h : T.dist c_max (p.getVert k) = k - s_max :=
        hT.dist_uniquePath_getVert_eq_sub hsk (by omega : k ≤ d)
      omega
  let U : Finset V := Finset.univ \ B
  have hU_card : U.card ≤ (R.erase s_max).card := by
    have h1 : U.card + B.card = Fintype.card V := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B)
      rwa [Finset.card_univ] at h
    have h2 : (R.erase s_max).card = R.card - 1 := Finset.card_erase_of_mem hs_max_mem
    omega
  let R' : Finset ℕ := R.erase s_max
  let eU : U ≃ Fin U.card := U.equivFin
  let eR : R' ≃ Fin R'.card := R'.equivFin
  let c : ℕ → V := fun r ↦
    if hr : r ∈ R' then
      if hj : (eR ⟨r, hr⟩).val < U.card then (eU.symm ⟨(eR ⟨r, hr⟩).val, hj⟩).1 else c_max
    else c_max
  refine ⟨c, fun z ↦ ?_⟩
  by_cases hzB : z ∈ B
  · refine ⟨s_max, hs_max_mem, ?_⟩
    have hnot : s_max ∉ R' := Finset.notMem_erase s_max R
    simp only [c, hnot, ↓reduceDIte]
    exact hB_cov z hzB
  · have hzU : z ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzB⟩
    let j : Fin U.card := eU ⟨z, hzU⟩
    let r_sub : R' := eR.symm ⟨j.val, j.isLt.trans_le hU_card⟩
    have hr_mem : r_sub.1 ∈ R := Finset.mem_of_mem_erase r_sub.2
    refine ⟨r_sub.1, hr_mem, ?_⟩
    have her : eR ⟨r_sub.1, r_sub.2⟩ = ⟨j.val, j.isLt.trans_le hU_card⟩ :=
      eR.apply_symm_apply _
    have hcz : c r_sub.1 = z := by
      simp only [c, r_sub.2, ↓reduceDIte, her, j.isLt]
      exact congrArg Subtype.val (eU.symm_apply_apply ⟨z, hzU⟩)
    rw [hcz, dist_self]
    exact Nat.zero_le _

private lemma dense_pair_cover {V : Type u} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {R : Finset ℕ} (hcard2 : 2 ≤ R.card) (hcard : 2 * Fintype.card V ≤ ∑ x ∈ R, (2 * x + 3))
    {u₀ v₀ : V} (hd_max : ∀ a b : V, T.dist a b ≤ T.dist u₀ v₀) {r s : ℕ}
    (hr_mem : r ∈ R) (hs_mem : s ∈ R) (hr1 : 1 ≤ r) (hrs : r < s) (hs2r : s ≤ 2 * r)
    (hd_2r3 : 2 * r + 3 ≤ T.dist u₀ v₀)
    (ih : ∀ {W : Type u} [Fintype W] {T' : SimpleGraph W}, T'.IsTree →
      ∀ {R' : Finset ℕ}, R'.card = R.card - 1 → R'.Nonempty →
      2 * Fintype.card W ≤ ∑ x ∈ R', (2 * x + 3) →
      ∃ c' : ℕ → W, ∀ z : W, ∃ x ∈ R', T'.dist (c' x) z ≤ x) :
    ∃ c : ℕ → V, ∀ z : V, ∃ x ∈ R, T.dist (c x) z ≤ x := by
  classical
  set d := T.dist u₀ v₀
  set p := hT.uniquePath u₀ v₀
  set w : V := p.getVert (d - r)
  set w' : V := p.getVert (d - r - 1)
  have hduw : T.dist u₀ w = d - r := by
    simpa using hT.dist_uniquePath_getVert_eq_sub (Nat.zero_le (d - r)) (by omega : d - r ≤ d)
  have hduw' : T.dist u₀ w' = d - r - 1 := by
    simpa using hT.dist_uniquePath_getVert_eq_sub (Nat.zero_le (d - r - 1))
      (by omega : d - r - 1 ≤ d)
  have hw_ne : w ≠ u₀ := fun h ↦ by rw [h, dist_self] at hduw; omega
  have hw'_ne : w' ≠ u₀ := fun h ↦ by rw [h, dist_self] at hduw'; omega
  have hadj_w'w : T.Adj w' w := by
    have hp_len : p.length = d := hT.uniquePath_length_eq_dist u₀ v₀
    have h := p.adj_getVert_succ (i := d - r - 1) (by omega)
    rwa [show d - r - 1 + 1 = d - r by omega] at h
  have hchild_w'w : hT.IsChild u₀ w' w := hT.isChild_iff_adj_and_dist_eq.mpr ⟨hadj_w'w, by omega⟩
  set Dw : Set V := hT.sector u₀ w
  set Dw' : Set V := hT.sector u₀ w'
  have hDw_sub : Dw ⊆ Dw' := fun z hz ↦ hT.isAncestor_trans hchild_w'w.isAncestor hz
  have hw'_not_Dw : w' ∉ Dw := hT.notMem_sector_of_isChild hchild_w'w
  have hcov_Dw : ∀ z ∈ Dw, T.dist w z ≤ r := fun z hz ↦ by
    have := hT.isAncestor_iff_dist_add_dist_eq.mp hz; have : T.dist u₀ z ≤ d := hd_max u₀ z; omega
  have hcov_Dw'_s : ∀ z ∈ Dw', T.dist w' z ≤ s := fun z hz ↦ by
    have := hT.isAncestor_iff_dist_add_dist_eq.mp hz; have : T.dist u₀ z ≤ d := hd_max u₀ z; omega
  have hDw_card : r + 1 ≤ Dw.ncard := by
    let Ptail : Finset V := (Finset.range (r + 1)).image fun j ↦ p.getVert (d - r + j)
    have hinj_tail :
        Set.InjOn (fun j ↦ p.getVert (d - r + j)) (Finset.range (r + 1) : Set ℕ) := by
      intro j₁ hj₁ j₂ hj₂ heq
      dsimp only at heq
      rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
      rcases le_total j₁ j₂ with hle | hle
      · have h0 : T.dist (p.getVert (d - r + j₁)) (p.getVert (d - r + j₂)) =
            (d - r + j₂) - (d - r + j₁) :=
          hT.dist_uniquePath_getVert_eq_sub (by omega) (by omega : d - r + j₂ ≤ d)
        rw [heq, dist_self] at h0; omega
      · have h0 : T.dist (p.getVert (d - r + j₂)) (p.getVert (d - r + j₁)) =
            (d - r + j₁) - (d - r + j₂) :=
          hT.dist_uniquePath_getVert_eq_sub (by omega) (by omega : d - r + j₁ ≤ d)
        rw [heq, dist_self] at h0; omega
    have htail_sub : (Ptail : Set V) ⊆ Dw := by
      intro y hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      rw [Finset.mem_range] at hj
      rw [IsTree.mem_sector_iff, hT.isAncestor_iff_dist_add_dist_eq]
      have h1 : T.dist w (p.getVert (d - r + j)) = d - r + j - (d - r) :=
        hT.dist_uniquePath_getVert_eq_sub (by omega) (by omega : d - r + j ≤ d)
      have h2 : T.dist u₀ (p.getVert (d - r + j)) = d - r + j := by
        simpa using hT.dist_uniquePath_getVert_eq_sub
          (Nat.zero_le (d - r + j)) (by omega : d - r + j ≤ d)
      omega
    calc
      r + 1 = Ptail.card := by rw [Finset.card_image_of_injOn hinj_tail, Finset.card_range]
      _ = (Ptail : Set V).ncard := (Set.ncard_coe_finset Ptail).symm
      _ ≤ Dw.ncard := Set.ncard_le_ncard htail_sub (Set.toFinite Dw)
  by_cases hDw_big : r + 2 ≤ Dw.ncard
  · exact peel_sector_cover hT hcard2 hcard hw_ne hr_mem hcov_Dw
      (by change 2 * r + 3 ≤ 2 * Dw.ncard; omega) ih
  · by_cases hshort : ∀ z ∈ Dw' \ Dw, T.dist w' z ≤ r - 1
    · have hcov_w_Dw' : ∀ z ∈ Dw', T.dist w z ≤ r := fun z hz ↦ by
        by_cases hzw : z ∈ Dw
        · exact hcov_Dw z hzw
        · have := hshort z ⟨hz, hzw⟩
          have : T.dist w w' = 1 := dist_eq_one_iff_adj.mpr hadj_w'w.symm
          have : T.dist w z ≤ T.dist w w' + T.dist w' z := hT.connected.dist_triangle
          omega
      have hDw'_card : r + 2 ≤ Dw'.ncard := by
        have hins_sub : insert w' Dw ⊆ Dw' :=
          Set.insert_subset (hT.self_mem_sector u₀ w') hDw_sub
        have hins_card : (insert w' Dw).ncard = Dw.ncard + 1 :=
          Set.ncard_insert_of_notMem hw'_not_Dw (Set.toFinite Dw)
        have hle := Set.ncard_le_ncard hins_sub (Set.toFinite Dw')
        omega
      exact peel_sector_cover hT hcard2 hcard hw'_ne hr_mem hcov_w_Dw'
        (by change 2 * r + 3 ≤ 2 * Dw'.ncard; omega) ih
    · push Not at hshort
      obtain ⟨z₀, ⟨hz₀_Dw', hz₀_not_Dw⟩, hz₀_dist⟩ := hshort
      let q := hT.uniquePath w' z₀
      let Q : Finset V := q.support.toFinset
      have hQ_sub : (Q : Set V) ⊆ Dw' \ Dw := by
        intro y hy
        have hy_supp : y ∈ q.support := List.mem_toFinset.mp (Finset.mem_coe.mp hy)
        have hd_w'z₀ := hT.dist_add_dist_eq_of_mem_uniquePath_support hy_supp
        have hd_u₀z₀ := hT.isAncestor_iff_dist_add_dist_eq.mp hz₀_Dw'
        have htri₁ : T.dist u₀ y ≤ T.dist u₀ w' + T.dist w' y := hT.connected.dist_triangle
        have htri₂ : T.dist u₀ z₀ ≤ T.dist u₀ y + T.dist y z₀ := hT.connected.dist_triangle
        have hy_Dw' : y ∈ Dw' := hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
        have hy_anc_z₀ : hT.IsAncestor u₀ y z₀ :=
          hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
        exact ⟨hy_Dw', fun hy_Dw ↦ hz₀_not_Dw (hT.isAncestor_trans hy_Dw hy_anc_z₀)⟩
      have hQ_card : r + 1 ≤ (Q : Set V).ncard := by
        rw [Set.ncard_coe_finset,
          List.toFinset_card_of_nodup (hT.uniquePath_isPath w' z₀).support_nodup,
          Walk.length_support, hT.uniquePath_length_eq_dist]
        omega
      have hdisj_Q : Disjoint Dw (Q : Set V) :=
        Set.disjoint_left.mpr fun y hyDw hyQ ↦ (hQ_sub hyQ).2 hyDw
      have hDw'_big : 2 * r + 2 ≤ Dw'.ncard := by
        have hle := Set.ncard_le_ncard
          (Set.union_subset hDw_sub fun y hyQ ↦ (hQ_sub hyQ).1) (Set.toFinite Dw')
        rw [Set.ncard_union_eq hdisj_Q (Set.toFinite Dw) (Set.toFinite _)] at hle
        omega
      exact peel_sector_cover hT hcard2 hcard hw'_ne hs_mem hcov_Dw'_s
        (by change 2 * s + 3 ≤ 2 * Dw'.ncard; omega) ih

private lemma isTree_exists_dist_cover (n : ℕ) :
    ∀ {V : Type u} [Fintype V] {T : SimpleGraph V}, T.IsTree →
      ∀ {R : Finset ℕ}, R.card = n → R.Nonempty →
      2 * Fintype.card V ≤ ∑ x ∈ R, (2 * x + 3) →
      ∃ c : ℕ → V, ∀ z : V, ∃ x ∈ R, T.dist (c x) z ≤ x := by
  induction n with
  | zero =>
    intro _ _ _ _ _ hR_card hR _
    exact (Finset.card_ne_zero.mpr hR hR_card).elim
  | succ m ihm =>
    cases m with
    | zero =>
      intro V _ T hT R hR_card _ hcard
      obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hR_card
      simp only [Finset.sum_singleton] at hcard
      obtain ⟨v₀⟩ := hT.connected.nonempty
      refine ⟨fun _ ↦ v₀, fun z ↦ ⟨s, Finset.mem_singleton_self s, ?_⟩⟩
      dsimp only
      have hnodup := (hT.uniquePath_isPath v₀ z).support_nodup.length_le_card
      rw [Walk.length_support, hT.uniquePath_length_eq_dist] at hnodup
      omega
    | succ n =>
      intro V _ T hT R hR_card hR hcard
      classical
      have huniv : (Finset.univ : Finset V).Nonempty :=
        Finset.univ_nonempty_iff.mpr hT.connected.nonempty
      obtain ⟨⟨u₀, v₀⟩, -, huv_max⟩ := Finset.exists_max_image (Finset.univ ×ˢ Finset.univ)
        (fun p : V × V ↦ T.dist p.1 p.2) (huniv.product huniv)
      have hd_max : ∀ a b : V, T.dist a b ≤ T.dist u₀ v₀ := fun a b ↦
        huv_max (a, b) (Finset.mem_product.mpr ⟨Finset.mem_univ a, Finset.mem_univ b⟩)
      set d := T.dist u₀ v₀
      set s_max := R.max' hR
      have hs_max_mem : s_max ∈ R := Finset.max'_mem R hR
      by_cases hd_small : d ≤ 2 * s_max
      · set c₀ := (hT.uniquePath u₀ v₀).getVert (d / 2)
        refine ⟨fun _ ↦ c₀, fun z ↦ ⟨s_max, hs_max_mem, ?_⟩⟩
        dsimp only
        have hj : T.dist c₀ z ≤ d - d / 2 := hT.dist_uniquePath_getVert_half_le hd_max z
        omega
      · have hd_ge : 2 * s_max + 1 ≤ d := by omega
        have hcard2 : 2 ≤ R.card := by omega
        by_cases hpair : ∃ r ∈ R, ∃ s ∈ R, 1 ≤ r ∧ r < s ∧ s ≤ 2 * r
        · obtain ⟨r, hr_mem, s, hs_mem, hr1, hrs, hs2r⟩ := hpair
          have hs_le_max : s ≤ s_max := Finset.le_max' R s hs_mem
          exact dense_pair_cover hT hcard2 hcard hd_max hr_mem hs_mem hr1 hrs hs2r (by omega)
            (by intro W _ T' hT' R' hR'c hR'ne hWcard; exact ihm hT' (by omega) hR'ne hWcard)
        · push Not at hpair
          have hsparse : ∀ r ∈ R, ∀ s ∈ R, 1 ≤ r → r < s → 2 * r + 1 ≤ s := fun r hr s hs hr1 hrs ↦
            by have := hpair r hr s hs hr1 hrs; omega
          have hsum_le : ∑ x ∈ R, (2 * x + 3) ≤ 2 * ((2 * s_max + 1) + (R.card - 1)) :=
            sum_two_mul_add_three_le_of_sparse hR hcard2 hsparse
          exact sparse_path_cover hT hR hd_ge (by omega)

section TreeCoverPublic

/-- **`[BBJRR18]` Tree Ball-Cover Theorem (`Set.iUnion` form)**: for any finite tree `T` and any
nonempty finite set `R : Finset ℕ` of distinct radii satisfying
`2 * Fintype.card V ≤ ∑ x ∈ R, (2 * x + 3)`, there exist centers `c : ℕ → V` whose closed balls of
radii `x ∈ R` cover `Set.univ`. -/
theorem IsTree.exists_iUnion_closedBallFinset_eq_univ_of_two_mul_card_le {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {R : Finset ℕ} (hR : R.Nonempty)
    (hcard : 2 * Fintype.card V ≤ ∑ x ∈ R, (2 * x + 3)) :
    ∃ c : ℕ → V, (⋃ x ∈ R, (T.closedBallFinset (c x) x : Set V)) = Set.univ := by
  obtain ⟨c, hc⟩ := isTree_exists_dist_cover R.card hT rfl hR hcard
  refine ⟨c, Set.eq_univ_iff_forall.mpr fun z ↦ ?_⟩
  obtain ⟨x, hxR, hdist⟩ := hc z
  exact Set.mem_biUnion hxR (Finset.mem_coe.mpr (hT.connected.mem_closedBallFinset_iff.mpr hdist))

/-- **`[BBJRR18]` Tree Ball-Cover Theorem (`Finset.biUnion` form)**: for any finite tree `T` and
any nonempty finite set `R : Finset ℕ` of distinct radii satisfying
`2 * Fintype.card V ≤ ∑ x ∈ R, (2 * x + 3)`, there exist centers `c : ℕ → V` with
`R.biUnion (fun x ↦ T.closedBallFinset (c x) x) = Finset.univ`. -/
theorem IsTree.exists_biUnion_closedBallFinset_eq_univ_of_two_mul_card_le {V : Type*} [Fintype V]
    [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree) {R : Finset ℕ} (hR : R.Nonempty)
    (hcard : 2 * Fintype.card V ≤ ∑ x ∈ R, (2 * x + 3)) :
    ∃ c : ℕ → V, R.biUnion (fun x ↦ T.closedBallFinset (c x) x) = Finset.univ := by
  obtain ⟨c, hc⟩ := isTree_exists_dist_cover R.card hT rfl hR hcard
  refine ⟨c, Finset.eq_univ_iff_forall.mpr fun z ↦ ?_⟩
  obtain ⟨x, hxR, hdist⟩ := hc z
  exact Finset.mem_biUnion.mpr ⟨x, hxR, hT.connected.mem_closedBallFinset_iff.mpr hdist⟩

end TreeCoverPublic

section ConnectedBurningBound
variable {V : Type*} [Fintype V] {G T : SimpleGraph V}

private lemma sum_range_two_mul_add_three (k : ℕ) :
    ∑ x ∈ Finset.range k, (2 * x + 3) = (k + 1) ^ 2 - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hpos : 1 ≤ (k + 1) ^ 2 := Nat.one_le_pow 2 (k + 1) (by omega)
    have hsq : (k + 1 + 1) ^ 2 = (k + 1) ^ 2 + 2 * k + 3 := by ring
    omega

/-- **`[BBJRR18]` Tree Burning Number Bound (squared form)**: every finite tree `T` satisfies
`T.burningNumber ^ 2 ≤ 2 * Fintype.card V`. -/
theorem IsTree.burningNumber_sq_le_two_mul_card (hT : T.IsTree) :
    T.burningNumber ^ 2 ≤ 2 * Fintype.card V := by
  classical
  have : Nonempty V := hT.connected.nonempty
  set b := T.burningNumber
  rcases le_or_gt b 1 with hb1 | hb2
  · have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
    have hb_sq : b ^ 2 ≤ 1 := by
      have : b = 0 ∨ b = 1 := by omega
      rcases this with h | h <;> simp [h]
    omega
  · by_contra! hlt
    set k := b - 1
    have hk_pos : 1 ≤ k := by omega
    have hbk : k + 1 = b := by omega
    have hR : (Finset.range k).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
    have hsum : 2 * Fintype.card V ≤ ∑ x ∈ Finset.range k, (2 * x + 3) := by
      rw [sum_range_two_mul_add_three, hbk]
      omega
    obtain ⟨c, hcov⟩ := hT.exists_biUnion_closedBallFinset_eq_univ_of_two_mul_card_le hR hsum
    have hseq : T.IsBurningSeq k (fun i : Fin k ↦ c (k - 1 - i.val)) := by
      rw [isBurningSeq_iff]
      intro y
      have hy : y ∈ (Finset.range k).biUnion (fun x ↦ T.closedBallFinset (c x) x) := by
        rw [hcov]; exact Finset.mem_univ y
      obtain ⟨x, hx_mem, hxy⟩ := Finset.mem_biUnion.mp hy
      rw [Finset.mem_range] at hx_mem
      refine ⟨⟨k - 1 - x, by omega⟩, ?_⟩
      have hsub : k - 1 - (k - 1 - x) = x := by omega
      simp only [hsub]
      exact mem_closedBallFinset.mp hxy
    have hle : b ≤ k := T.burningNumber_le_of_isBurningSeq hseq
    omega

/-- **`[BBJRR18]` Connected Graph Burning Bound (squared form)**: every finite connected simple
graph `G` satisfies `G.burningNumber ^ 2 ≤ 2 * Fintype.card V`. -/
theorem Connected.burningNumber_sq_le_two_mul_card (hG : G.Connected) :
    G.burningNumber ^ 2 ≤ 2 * Fintype.card V := by
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  exact (Nat.pow_le_pow_left (burningNumber_anti hTG) 2).trans hT.burningNumber_sq_le_two_mul_card

/-- **`[BBJRR18]` Tree Burning Number Bound (square-root form)**: every finite tree `T` satisfies
`(T.burningNumber : ℝ) ≤ Real.sqrt (2 * Fintype.card V)`. -/
theorem IsTree.burningNumber_le_sqrt_two_mul_card (hT : T.IsTree) :
    (T.burningNumber : ℝ) ≤ Real.sqrt (2 * Fintype.card V) :=
  Real.le_sqrt_of_sq_le (by exact_mod_cast hT.burningNumber_sq_le_two_mul_card)

/-- **`[BBJRR18]` Connected Graph Burning Bound (square-root form)**: every finite connected simple
graph `G` satisfies `(G.burningNumber : ℝ) ≤ Real.sqrt (2 * Fintype.card V)`. -/
theorem Connected.burningNumber_le_sqrt_two_mul_card (hG : G.Connected) :
    (G.burningNumber : ℝ) ≤ Real.sqrt (2 * Fintype.card V) :=
  Real.le_sqrt_of_sq_le (by exact_mod_cast hG.burningNumber_sq_le_two_mul_card)

end ConnectedBurningBound

end TreeBallCoverAndBound

/-! ### 4. Concrete `[Nontrivial]` Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- On any finite `[Nontrivial V]` vertex type, the star graph `starGraph r` centered at `r : V`
has burning number `2`. -/
@[simp] theorem burningNumber_starGraph_of_nontrivial {V : Type*} [Fintype V] [Nontrivial V]
    (r : V) : (starGraph r).burningNumber = 2 := by
  refine le_antisymm ?_ (two_le_burningNumber _)
  refine burningNumber_le_succ_of_forall_edist_le (x := r) (b := 1) fun y ↦ ?_
  by_cases hry : r = y
  · subst hry; simp
  · exact edist_le_one_iff_adj_or_eq.mpr (.inl (starGraph_center_adj hry))

/-- Non-path tree witness on `Fin 4`: the $4$-vertex claw `(starGraph (0 : Fin 4))` has burning
number `2`. -/
theorem burningNumber_starGraph_fin_four : (starGraph (0 : Fin 4)).burningNumber = 2 :=
  burningNumber_starGraph_of_nontrivial (0 : Fin 4)

/-- Exact burning number of `pathGraph 2`: `(pathGraph 2).burningNumber = 2`. -/
theorem burningNumber_pathGraph_two : (pathGraph 2).burningNumber = 2 :=
  le_antisymm ((burningNumber_le_card _).trans_eq (Fintype.card_fin 2)) (two_le_burningNumber _)

/-- Equality witness for `Connected.burningNumber_sq_le_two_mul_card` on `Fin 2`: the connected
nontrivial graph `pathGraph 2` attains `(pathGraph 2).burningNumber ^ 2 = 2 * Fintype.card (Fin 2)`.
-/
theorem burningNumber_sq_pathGraph_two_eq_two_mul_card :
    (pathGraph 2).burningNumber ^ 2 = 2 * Fintype.card (Fin 2) := by
  rw [burningNumber_pathGraph_two, Fintype.card_fin]
  decide

/-- Sharpness counterexample to dropping `G.Connected` in
`Connected.burningNumber_sq_le_two_mul_card`: the disconnected edgeless graph on `Fin 3` violates
`G.burningNumber ^ 2 ≤ 2 * Fintype.card (Fin 3)`. -/
theorem not_burningNumber_sq_le_two_mul_card_bot_fin_three :
    ¬ ((⊥ : SimpleGraph (Fin 3)).burningNumber ^ 2 ≤ 2 * Fintype.card (Fin 3)) := by
  rw [burningNumber_bot, Fintype.card_fin]
  decide

/-- Sharpness counterexample to dropping `G.Connected` in
`Connected.burningNumber_le_sqrt_two_mul_card`: the disconnected edgeless graph on `Fin 3` violates
`(G.burningNumber : ℝ) ≤ Real.sqrt (2 * Fintype.card (Fin 3))`. -/
theorem not_burningNumber_le_sqrt_two_mul_card_bot_fin_three :
    ¬ (((⊥ : SimpleGraph (Fin 3)).burningNumber : ℝ) ≤
        Real.sqrt (2 * Fintype.card (Fin 3))) := by
  rw [burningNumber_bot, Fintype.card_fin, Real.le_sqrt (by positivity) (by positivity)]
  norm_num

end Witnesses

end SimpleGraph
