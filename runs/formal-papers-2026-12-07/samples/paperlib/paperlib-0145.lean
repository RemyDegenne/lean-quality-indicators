public section

namespace AbstractSimplicialComplex

section CornerSplitTheorems

variable {ι : Type*} {K : AbstractSimplicialComplex ι}

theorem IsClosedSurfaceTriangulation.isClosedSurfaceTriangulation_cornerSplit
    (hK : K.IsClosedSurfaceTriangulation) {u v w : ι} {E₁ : Set (Finset ι)}
    (harc : IsLinkArc (K.vertexLink v) u w E₁) :
    (K.cornerSplit u v w E₁).IsClosedSurfaceTriangulation := by
  classical
  have _ : Finite ι := hK.isSurfaceTriangulation.finite
  obtain ⟨huw, hvu, hvw⟩ := isCorner_iff.mp harc.isCorner
  have huv : u ≠ v := (oneSkeleton_adj.mp hvu).1.symm
  have hwv : w ≠ v := (oneSkeleton_adj.mp hvw).1.symm
  have hSv : ∀ t ∈ ({u, w} : Set ι), t ≠ v := fun t ht ↦ ht.elim (· ▸ huv) (· ▸ hwv)
  rw [cornerSplit_eq_splitComplex]
  let K' := splitComplex K v E₁ {u, w}
  obtain ⟨L₁, L₂, hP₁, hP₂, hinter, _, hend₁, hend₂, _, h1, h2, hV⟩ := linkArc_unpack harc
  have hpure_lk : ∀ a : Option ι, (K'.vertexLink a).IsPure 1 :=
    splitComplex_vertexLink_isPure_one hSv
  have hnone_lk : (K'.vertexLink none).IsLinkCycle := by
    have hP₁p := (PreAbstractSimplicialComplex.isLinkPath_iff.mp hP₁).2.1
    have hcore₁ := emb_core Function.Embedding.some hP₁p (embL_pure hP₁p) (embL_adj L₁)
    refine isLinkCycle_closeLinkPath (z := some v)
      (isLinkPath_of_emb Function.Embedding.some (embL_pure hP₁p) (embL_adj L₁) hP₁)
      (fun h ↦ huw (Option.some_injective _ h)) (by
        rw [hcore₁.1]; rintro ⟨a, ha, hav⟩
        simp only [Function.Embedding.some_apply, Option.some.injEq] at hav; subst a
        exact K.oneSkeleton.loopless.irrefl v
          (mem_vertices_vertexLink_iff.mp ((hV v).mpr (Or.inl ha))))
      (by rw [embL_endpoints hP₁ hend₁, Set.image_pair]) (hpure_lk none) fun x y ↦ ?_
    rw [splitComplex_none_link_adj hSv, embL_adj]
    constructor
    · rintro (⟨a, b, rfl, rfl, he1, hlk⟩ | ⟨rfl, t, rfl | rfl, rfl⟩ | ⟨rfl, t, rfl | rfl, rfl⟩)
      · exact Or.inl ⟨a, b, rfl, rfl, (h1 a b).mp ⟨he1, hlk⟩⟩
      · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
      · exact Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩)
    · rintro (⟨a, b, rfl, rfl, hab⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩)
      · exact Or.inl ⟨a, b, rfl, rfl, (h1 a b).mpr hab⟩
      · exact Or.inr (Or.inl ⟨rfl, u, Or.inl rfl, rfl⟩)
      · exact Or.inr (Or.inl ⟨rfl, w, Or.inr rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, u, Or.inl rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, w, Or.inr rfl, rfl⟩)
  have hv_lk : (K'.vertexLink (some v)).IsLinkCycle := by
    have hP₂p := (PreAbstractSimplicialComplex.isLinkPath_iff.mp hP₂).2.1
    have hcore₂ := emb_core Function.Embedding.some hP₂p (embL_pure hP₂p) (embL_adj L₂)
    refine isLinkCycle_closeLinkPath (z := none)
      (isLinkPath_of_emb Function.Embedding.some (embL_pure hP₂p) (embL_adj L₂) hP₂)
      (fun h ↦ huw (Option.some_injective _ h))
      (by rw [hcore₂.1]; rintro ⟨_, _, h⟩; simp [Function.Embedding.some_apply] at h)
      (by rw [embL_endpoints hP₂ hend₂, Set.image_pair]) (hpure_lk (some v)) fun x y ↦ ?_
    rw [splitComplex_v_link_adj hSv, embL_adj]
    constructor
    · rintro (⟨a, b, rfl, rfl, he1, hlk⟩ | ⟨rfl, t, rfl | rfl, rfl⟩ | ⟨rfl, t, rfl | rfl, rfl⟩)
      · exact Or.inl ⟨a, b, rfl, rfl, (h2 a b).mp ⟨he1, hlk⟩⟩
      · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
      · exact Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩)
    · rintro (⟨a, b, rfl, rfl, hab⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩)
      · exact Or.inl ⟨a, b, rfl, rfl, (h2 a b).mpr hab⟩
      · exact Or.inr (Or.inl ⟨rfl, u, Or.inl rfl, rfl⟩)
      · exact Or.inr (Or.inl ⟨rfl, w, Or.inr rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, u, Or.inl rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, w, Or.inr rfl, rfl⟩)
  have hother_lk : ∀ x : ι, x ≠ v → (K'.vertexLink (some x)).IsLinkCycle := fun x hx ↦ by
    have hKcyc := isInteriorVertex_iff.mp (hK.isInteriorVertex x)
    have hKcycp := (PreAbstractSimplicialComplex.isLinkCycle_iff.mp hKcyc).2.1
    let Lx := K.vertexLink x
    by_cases hvLx : v ∈ Lx.vertices
    · obtain ⟨y₁, y₂, hyne, hnb⟩ := Set.ncard_eq_two.mp
        ((PreAbstractSimplicialComplex.isLinkCycle_iff.mp hKcyc).2.2.2.2 v hvLx)
      have hy_vk : ∀ y, Lx.oneSkeleton.Adj v y → (K.vertexLink v).oneSkeleton.Adj x y :=
        fun y h ↦ by
          obtain ⟨hne, hxv, hxy, hm⟩ := oneSkeleton_vertexLink_adj_iff.mp h
          exact oneSkeleton_vertexLink_adj_iff.mpr ⟨hxy, hxv.symm, hne, triple_comm12 x v y ▸ hm⟩
      have hvy₁ : Lx.oneSkeleton.Adj v y₁ :=
        show y₁ ∈ {w | Lx.oneSkeleton.Adj v w} from hnb ▸ Set.mem_insert y₁ {y₂}
      have hvy₂ : Lx.oneSkeleton.Adj v y₂ :=
        show y₂ ∈ {w | Lx.oneSkeleton.Adj v w} from
          hnb ▸ Set.mem_insert_of_mem y₁ (Set.mem_singleton y₂)
      have hsplit : ∀ yA yB, yA ≠ yB → {w | Lx.oneSkeleton.Adj v w} = {yA, yB} →
          ({x, yA} : Finset ι) ∈ E₁ → ({x, yB} : Finset ι) ∉ E₁ →
          (K'.vertexLink (some x)).IsLinkCycle := fun yA yB hneAB hnbAB heA heB ↦ by
        have hxS : x ∈ ({u, w} : Set ι) := hinter ▸
          ⟨PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj
              ((h1 x yA).mp ⟨heA, hy_vk yA (show yA ∈ {w | Lx.oneSkeleton.Adj v w} from
                hnbAB ▸ Set.mem_insert _ _)⟩).symm,
           PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj
              ((h2 x yB).mp ⟨heB, hy_vk yB (show yB ∈ {w | Lx.oneSkeleton.Adj v w} from
                hnbAB ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩).symm⟩
        have hcorex := emb_core Function.Embedding.some hKcycp (embL_pure hKcycp) (embL_adj Lx)
        refine isLinkCycle_splitVertex
          (isLinkCycle_of_emb Function.Embedding.some (embL_pure hKcycp) (embL_adj Lx) hKcyc)
          (hcorex.1 ▸ ⟨v, hvLx, rfl⟩)
          (by rw [hcorex.1]; rintro ⟨_, _, h⟩; simp [Function.Embedding.some_apply] at h)
          (fun h ↦ hneAB (Option.some_injective _ h)) (by
            have hnb' := hcorex.2.1 v; simp only [Function.Embedding.some_apply] at hnb'
            rw [hnb', hnbAB, Set.image_pair]) (hpure_lk (some x))
          (splitComplex_other_link_split_adj hSv hx hxS hneAB hnbAB heA heB)
      have hsame_lk : (({x, y₁} : Finset ι) ∈ E₁ ↔ ({x, y₂} : Finset ι) ∈ E₁) →
          (K'.vertexLink (some x)).IsLinkCycle := fun hiff ↦ by
        have hxnot : x ∉ ({u, w} : Set ι) := fun hxS ↦ by
          by_cases h1e : ({x, y₁} : Finset ι) ∈ E₁
          · have hdeg := (hend₁.symm ▸ hxS).2
            have hle := Set.ncard_le_ncard
              (show ({y₁, y₂} : Set ι) ⊆ {y | L₁.oneSkeleton.Adj x y} from
                fun z hz ↦ hz.elim (fun h ↦ h ▸ (h1 x y₁).mp ⟨h1e, hy_vk y₁ hvy₁⟩)
                  (fun h ↦ h ▸ (h1 x y₂).mp ⟨hiff.mp h1e, hy_vk y₂ hvy₂⟩))
              (PreAbstractSimplicialComplex.finite_oneSkeleton_neighborSet
                (PreAbstractSimplicialComplex.isLinkPath_iff.mp hP₁).1 x)
            rw [Set.ncard_pair hyne, hdeg] at hle; omega
          · have hdeg := (hend₂.symm ▸ hxS).2
            have hle := Set.ncard_le_ncard
              (show ({y₁, y₂} : Set ι) ⊆ {y | L₂.oneSkeleton.Adj x y} from
                fun z hz ↦ hz.elim (fun h ↦ h ▸ (h2 x y₁).mp ⟨h1e, hy_vk y₁ hvy₁⟩)
                  (fun h ↦ h ▸ (h2 x y₂).mp ⟨mt hiff.mpr h1e, hy_vk y₂ hvy₂⟩))
              (PreAbstractSimplicialComplex.finite_oneSkeleton_neighborSet
                (PreAbstractSimplicialComplex.isLinkPath_iff.mp hP₂).1 x)
            rw [Set.ncard_pair hyne, hdeg] at hle; omega
        obtain ⟨φ, hφ⟩ := splitComplex_other_link_same (K := K) (E₁ := E₁) hSv hx hxnot
          fun a b ha hb ↦ by
            have ha' : a = y₁ ∨ a = y₂ := by simpa using (show a ∈ ({y₁, y₂} : Set ι) from hnb ▸ ha)
            have hb' : b = y₁ ∨ b = y₂ := by simpa using (show b ∈ ({y₁, y₂} : Set ι) from hnb ▸ hb)
            rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
            · rfl
            · exact hiff
            · exact hiff.symm
            · rfl
        exact isLinkCycle_of_emb φ (hpure_lk (some x)) hφ hKcyc
      by_cases h1e : ({x, y₁} : Finset ι) ∈ E₁ <;> by_cases h2e : ({x, y₂} : Finset ι) ∈ E₁
      · exact hsame_lk (iff_of_true h1e h2e)
      · exact hsplit y₁ y₂ hyne hnb h1e h2e
      · exact hsplit y₂ y₁ hyne.symm (hnb.trans (Set.pair_comm _ _)) h2e h1e
      · exact hsame_lk (iff_of_false h1e h2e)
    · have hxnot : x ∉ ({u, w} : Set ι) := fun hxS ↦ hvLx (mem_vertices_vertexLink_iff.mpr
        (by rcases hxS with rfl | rfl <;> [exact hvu.symm; exact hvw.symm]))
      obtain ⟨φ, hφ⟩ := splitComplex_other_link_same (K := K) (E₁ := E₁) hSv hx hxnot
        fun a _ ha _ ↦
          (hvLx (PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj ha.symm)).elim
      exact isLinkCycle_of_emb φ (hpure_lk (some x)) hφ hKcyc
  refine isClosedSurfaceTriangulation_iff.mpr ⟨isSurfaceTriangulation_iff.mpr
    ⟨inferInstance, splitComplex_connected hK.isSurfaceTriangulation ⟨u, Set.mem_insert u _⟩,
      fun a ↦ ?_⟩, fun a ↦ isInteriorVertex_iff.mpr ?_⟩
  · rcases a with _ | x
    · exact Or.inl hnone_lk
    · by_cases hx : x = v
      · subst hx; exact Or.inl hv_lk
      · exact Or.inl (hother_lk x hx)
  · rcases a with _ | x
    · exact hnone_lk
    · by_cases hx : x = v
      · subst hx; exact hv_lk
      · exact hother_lk x hx

end CornerSplitTheorems
end AbstractSimplicialComplex
end
