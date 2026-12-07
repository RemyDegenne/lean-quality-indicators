@[expose] public section

namespace Papers.arxiv_2602_04984

open scoped BigOperators

section ZigBaseStarCounterexamples

theorem zigStarCe_counterexample :
    zigStarCeGraph.Connected ∧
    (∀ v : Fin 15, 0 < zigStarCeCost v) ∧
    (∃ V₀ : Finset (Fin 15), IsKVertexCut zigStarCeGraph 6 V₀) ∧
    (∀ V₀ : Finset (Fin 15), IsKVertexCut zigStarCeGraph 6 V₀ → 100 ≤ cutCost zigStarCeCost V₀) ∧
    IsZigBaseStarSol (allCliques zigStarCeGraph) 6 zigStarCeX zigStarCeLam ∧
    ∑ v : Fin 15, zigStarCeCost v * zigStarCeX v = 12 ∧
    ¬ IsKVertexCut zigStarCeGraph 6 (Finset.univ.filter fun v ↦ zigStarCeX v = 1) := by
  have hconn : zigStarCeGraph.Connected := by
    have h14 : zigStarCeGraph.Reachable 14 12 :=
      (SimpleGraph.Adj.reachable (by decide : zigStarCeGraph.Adj 14 13)).trans
        (SimpleGraph.Adj.reachable (by decide))
    have h10 : zigStarCeGraph.Reachable 10 12 := SimpleGraph.Adj.reachable (by decide)
    have h11 : zigStarCeGraph.Reachable 11 12 :=
      (SimpleGraph.Adj.reachable (by decide : zigStarCeGraph.Adj 11 14)).trans h14
    have h04 : ∀ w : Fin 15, w.1 < 5 → zigStarCeGraph.Adj w 10 := by decide
    have h59 : ∀ w : Fin 15, 5 ≤ w.1 → w.1 < 10 → zigStarCeGraph.Adj w 11 := by decide
    have hreach12 : ∀ w : Fin 15, zigStarCeGraph.Reachable w 12 := fun w ↦ by
      by_cases hw5 : w.1 < 5
      · exact (SimpleGraph.Adj.reachable (h04 w hw5)).trans h10
      · by_cases hw10 : w.1 < 10
        · exact (SimpleGraph.Adj.reachable (h59 w (by omega) hw10)).trans h11
        · have hcases : w = 10 ∨ w = 11 ∨ w = 12 ∨ w = 13 ∨ w = 14 := by
            rcases (by omega : w.1 = 10 ∨ w.1 = 11 ∨ w.1 = 12 ∨ w.1 = 13 ∨ w.1 = 14) with
              h | h | h | h | h
            · exact .inl (Fin.ext h)
            · exact .inr (.inl (Fin.ext h))
            · exact .inr (.inr (.inl (Fin.ext h)))
            · exact .inr (.inr (.inr (.inl (Fin.ext h))))
            · exact .inr (.inr (.inr (.inr (Fin.ext h))))
          rcases hcases with rfl | rfl | rfl | rfl | rfl
          · exact h10
          · exact h11
          · exact .refl _
          · exact SimpleGraph.Adj.reachable (by decide)
          · exact h14
    exact ⟨fun u v ↦ (hreach12 u).trans (hreach12 v).symm⟩
  let cutFeas : Finset (Fin 15) := {1, 3, 4, 10, 6, 8, 9, 11, 13}
  have hfeas_cut : IsKVertexCut zigStarCeGraph 6 cutFeas := by
    rw [isKVertexCut_iff, remainingComponents_eq_compRootsList zigStarCeNbrs_iff zigStarCePrio
      (cut := fun u ↦ decide (u ∈ cutFeas)) (by simp) 0 (by decide)]
    decide
  have hcost_pos : ∀ v : Fin 15, 0 < zigStarCeCost v := fun v ↦ by
    rw [zigStarCeCost_apply]; split_ifs <;> norm_num
  have hmin_cut : ∀ V₀ : Finset (Fin 15), IsKVertexCut zigStarCeGraph 6 V₀ →
      100 ≤ cutCost zigStarCeCost V₀ := by
    intro V₀ hcut
    by_cases hpath : (12 : Fin 15) ∈ V₀ ∨ (13 : Fin 15) ∈ V₀ ∨ (14 : Fin 15) ∈ V₀
    · rcases hpath with h12 | h13 | h14
      · exact (by simp [zigStarCeCost_apply] : (100 : ℝ) ≤ zigStarCeCost 12).trans
          (Finset.single_le_sum (fun v _ ↦ (hcost_pos v).le) h12)
      · exact (by simp [zigStarCeCost_apply] : (100 : ℝ) ≤ zigStarCeCost 13).trans
          (Finset.single_le_sum (fun v _ ↦ (hcost_pos v).le) h13)
      · exact (by simp [zigStarCeCost_apply] : (100 : ℝ) ≤ zigStarCeCost 14).trans
          (Finset.single_le_sum (fun v _ ↦ (hcost_pos v).le) h14)
    · exfalso; push Not at hpath; obtain ⟨h12, h13, h14⟩ := hpath
      classical
      let H := remainingGraph zigStarCeGraph V₀
      have : Finite H.ConnectedComponent := Finite.of_surjective _ fun C ↦ C.exists_rep
      let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
      rw [isKVertexCut_iff, remainingComponents_def, Nat.card_eq_fintype_card] at hcut
      let pick : H.ConnectedComponent → Fin 15 := fun C ↦ C.exists_rep.choose.1
      have hpick_spec : ∀ C : H.ConnectedComponent,
          H.connectedComponentMk C.exists_rep.choose = C := fun C ↦ C.exists_rep.choose_spec
      have hpick_inj : Function.Injective pick := fun C₁ C₂ hEq ↦ by
        rw [← hpick_spec C₁, ← hpick_spec C₂, Subtype.ext hEq]
      let S : Finset (Fin 15) := Finset.univ.image pick
      have hScard : 6 ≤ S.card := by
        simpa [S, Finset.card_image_of_injective _ hpick_inj] using hcut
      have hSind : zigStarCeGraph.IsIndepSet (S : Set (Fin 15)) := by
        intro u hu v hv huv hadj
        obtain ⟨C₁, _, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨C₂, _, rfl⟩ := Finset.mem_image.mp hv
        have hadjH : H.Adj C₁.exists_rep.choose C₂.exists_rep.choose := hadj
        have hCeq : C₁ = C₂ := by
          rw [← hpick_spec C₁, ← hpick_spec C₂]
          exact SimpleGraph.ConnectedComponent.eq.mpr hadjH.reachable
        exact huv (congrArg pick hCeq)
      have hleft : (S ∩ ({0, 1, 2, 3, 4} : Finset (Fin 15))).card ≤ 2 :=
        five_cycle_indep_card_le_two hSind (by decide) (by decide) (by decide) (by decide)
          (by decide)
      have hright : (S ∩ ({5, 6, 7, 8, 9} : Finset (Fin 15))).card ≤ 2 :=
        five_cycle_indep_card_le_two hSind (by decide) (by decide) (by decide) (by decide)
          (by decide)
      have htail : (S ∩ ({10, 11, 12, 13, 14} : Finset (Fin 15))).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun u hu v hv ↦ ?_
        obtain ⟨huS, huT⟩ := Finset.mem_inter.mp hu
        obtain ⟨hvS, hvT⟩ := Finset.mem_inter.mp hv
        obtain ⟨C₁, _, hC₁⟩ := Finset.mem_image.mp huS
        obtain ⟨C₂, _, hC₂⟩ := Finset.mem_image.mp hvS
        have hreach12 : ∀ z : ↑((V₀ : Set (Fin 15))ᶜ),
            z.1 ∈ ({10, 11, 12, 13, 14} : Finset (Fin 15)) → H.Reachable z ⟨12, h12⟩ := by
          intro ⟨z, hz⟩ hzT
          have hz13 : H.Reachable ⟨13, h13⟩ ⟨12, h12⟩ := SimpleGraph.Adj.reachable
            (show H.Adj ⟨13, h13⟩ ⟨12, h12⟩ from (by decide : zigStarCeGraph.Adj 13 12))
          have hz14 : H.Reachable ⟨14, h14⟩ ⟨12, h12⟩ := (SimpleGraph.Adj.reachable
            (show H.Adj ⟨14, h14⟩ ⟨13, h13⟩ from (by decide : zigStarCeGraph.Adj 14 13))).trans hz13
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzT
          rcases hzT with rfl | rfl | rfl | rfl | rfl
          · exact SimpleGraph.Adj.reachable
              (show H.Adj ⟨10, hz⟩ ⟨12, h12⟩ from (by decide : zigStarCeGraph.Adj 10 12))
          · exact (SimpleGraph.Adj.reachable
              (show H.Adj ⟨11, hz⟩ ⟨14, h14⟩ from (by decide : zigStarCeGraph.Adj 11 14))).trans
              hz14
          · exact .refl _
          · exact hz13
          · exact hz14
        have h1 := hreach12 C₁.exists_rep.choose (by dsimp [pick] at hC₁; rwa [hC₁])
        have h2 := hreach12 C₂.exists_rep.choose (by dsimp [pick] at hC₂; rwa [hC₂])
        have hCeq : C₁ = C₂ := by
          rw [← hpick_spec C₁, ← hpick_spec C₂]
          exact SimpleGraph.ConnectedComponent.sound (h1.trans h2.symm)
        rw [← hC₁, ← hC₂, hCeq]
      have hpart : ∀ w : Fin 15, w ∈ ({0, 1, 2, 3, 4} : Finset (Fin 15)) ∨
          w ∈ ({5, 6, 7, 8, 9} : Finset (Fin 15)) ∨
          w ∈ ({10, 11, 12, 13, 14} : Finset (Fin 15)) := by decide
      have hunion : S ⊆ (S ∩ {0, 1, 2, 3, 4}) ∪ (S ∩ {5, 6, 7, 8, 9}) ∪
          (S ∩ {10, 11, 12, 13, 14}) := fun w hw ↦ by
        rcases hpart w with h | h | h
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, h⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, h⟩))
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, h⟩)
      have hle5 := (Finset.card_le_card hunion).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add hleft hright)) htail))
      omega
  have hsol : IsZigBaseStarSol (allCliques zigStarCeGraph) 6 zigStarCeX zigStarCeLam := by
    let sings : Finset (Finset (Fin 15)) :=
      (Finset.univ.filter fun i : Fin 15 ↦ i.1 < 10).image fun i ↦ ({i} : Finset (Fin 15))
    let supp : Finset (Finset (Fin 15)) := insert {12, 13, 14} sings
    have h12_not_sings : ({12, 13, 14} : Finset (Fin 15)) ∉ sings := fun hm ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
      have := congrArg Finset.card hi; simp at this
    have hsings_val : ∀ S ∈ sings, zigStarCeLam S = 1 / 2 := fun S hS ↦ by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hS
      have hne : ({i} : Finset (Fin 15)) ≠ {12, 13, 14} := fun h ↦ by
        have := congrArg Finset.card h; simp at this
      have hex : ∃ j : Fin 15, j.1 < 10 ∧ ({i} : Finset (Fin 15)) = {j} :=
        ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩
      rw [zigStarCeLam_apply, ite_eq_right_iff.mpr fun h ↦ (hne h).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hex).elim]
    refine isZigBaseStarSol_of_support supp
      (fun S hS ↦ (Finset.mem_insert.mp hS).elim (fun h ↦ by simp [h])
        fun hS' ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS'; simp)
      (fun S hS ↦ by
        rw [zigStarCeLam_apply]; split_ifs with h1 h2
        · exact absurd (h1 ▸ Finset.mem_insert_self _ _) hS
        · obtain ⟨i, hi, rfl⟩ := h2
          exact absurd (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩)) hS
        · rfl)
      (fun v ↦ by rw [zigStarCeX_apply]; split_ifs <;> simp)
      (fun S hS ↦ (Finset.mem_insert.mp hS).elim (fun h ↦ by simp [h, zigStarCeLam_apply])
        fun hS' ↦ by rw [hsings_val S hS']; norm_num)
      (?_) (?_) (?_)
    · rw [Finset.sum_insert h12_not_sings, Finset.sum_congr rfl fun S hS ↦ hsings_val S hS,
        Finset.sum_const]
      have hcard_sings : sings.card = 10 := by
        rw [Finset.card_image_of_injective _ fun _ _ h ↦ Finset.singleton_injective h]; decide
      rw [hcard_sings]; simp [zigStarCeLam_apply]; norm_num
    · intro v
      have hnn_f : ∀ S ∈ supp.filter (v ∈ ·), 0 ≤ zigStarCeLam S := fun S hS ↦
        (Finset.mem_insert.mp (Finset.mem_filter.mp hS).1).elim
          (fun h ↦ by simp [h, zigStarCeLam_apply])
          fun hS' ↦ by rw [hsings_val S hS']; norm_num
      by_cases hv12 : v.1 < 12
      · have hsum_nn := Finset.sum_nonneg hnn_f
        simp only [zigStarCeX_apply, hv12, ↓reduceIte]; linarith
      · have hv_mem : v ∈ ({12, 13, 14} : Finset (Fin 15)) := by fin_cases v <;> simp_all
        have hge1 := Finset.single_le_sum hnn_f
          (Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hv_mem⟩)
        simp only [zigStarCeLam_apply, ↓reduceIte, zigStarCeX_apply, hv12] at hge1 ⊢; linarith
    · intro C hCmem
      have hC := mem_allCliques_iff.mp hCmem
      have hnadj12 : ∀ u ∈ ({12, 13, 14} : Finset (Fin 15)), ∀ i : Fin 15,
          i.1 < 10 → u ≠ i ∧ ¬ zigStarCeGraph.Adj u i := by decide
      by_cases hhit : (({12, 13, 14} : Finset (Fin 15)) ∩ C).Nonempty
      · obtain ⟨u, hu⟩ := hhit
        obtain ⟨hu12, huC⟩ := Finset.mem_inter.mp hu
        have hsub : supp.filter (fun S ↦ (S ∩ C).Nonempty) ⊆ {{12, 13, 14}} := fun S hS ↦ by
          obtain ⟨hSs, w, hw⟩ := Finset.mem_filter.mp hS
          rcases Finset.mem_insert.mp hSs with rfl | hS'
          · exact Finset.mem_singleton_self _
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hS'
            obtain ⟨hw_i, hwC⟩ := Finset.mem_inter.mp hw
            rw [Finset.mem_singleton.mp hw_i] at hwC
            have hn := hnadj12 u hu12 i (Finset.mem_filter.mp hi).2
            exact absurd (hC huC hwC hn.1) hn.2
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun S hS _ ↦ ?_).trans
          (by simp [zigStarCeLam_apply])
        rw [Finset.mem_singleton.mp hS]; simp [zigStarCeLam_apply]
      · have hsub : supp.filter (fun S ↦ (S ∩ C).Nonempty) ⊆
            (C.filter fun i : Fin 15 ↦ i.1 < 10).image fun i ↦ ({i} : Finset (Fin 15)) := by
          intro S hS
          obtain ⟨hSs, w, hw⟩ := Finset.mem_filter.mp hS
          rcases Finset.mem_insert.mp hSs with rfl | hS'
          · exact absurd ⟨w, hw⟩ hhit
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hS'
            obtain ⟨hw_i, hwC⟩ := Finset.mem_inter.mp hw
            rw [Finset.mem_singleton.mp hw_i] at hwC
            exact Finset.mem_image.mpr
              ⟨i, Finset.mem_filter.mpr ⟨hwC, (Finset.mem_filter.mp hi).2⟩, rfl⟩
        have hle_img := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := zigStarCeLam)
          fun S hS _ ↦ by
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hS
            rw [hsings_val {i} (Finset.mem_image.mpr
              ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩, rfl⟩)]
            norm_num
        have heq_img : ∑ S ∈ (C.filter fun i : Fin 15 ↦ i.1 < 10).image
              (fun i ↦ ({i} : Finset _)), zigStarCeLam S =
            ((C.filter fun i : Fin 15 ↦ i.1 < 10).card : ℝ) * (1 / 2) := by
          rw [Finset.sum_image fun _ _ _ _ h ↦ Finset.singleton_injective h,
            Finset.sum_congr rfl fun i hi ↦ hsings_val {i} (Finset.mem_image.mpr
              ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩, rfl⟩),
            Finset.sum_const, nsmul_eq_mul]
        have hcard2 : ((C.filter fun i : Fin 15 ↦ i.1 < 10).card : ℝ) ≤ 2 := by
          exact_mod_cast clique_card_le_two_of_two_blocks (by omega)
            (fun u ↦ by fin_cases u <;> decide) (fun a ↦ by fin_cases a <;> decide)
            (fun a ↦ by fin_cases a <;> decide) hC
        linarith
  have hobj : ∑ v : Fin 15, zigStarCeCost v * zigStarCeX v = 12 := by
    have hterm : ∀ v : Fin 15, zigStarCeCost v * zigStarCeX v = if v.1 < 12 then 1 else 0 :=
      fun v ↦ by rw [zigStarCeCost_apply, zigStarCeX_apply]; split_ifs <;> norm_num
    simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const]
    rw [show (Finset.univ.filter fun v : Fin 15 ↦ v.1 < 12).card = 12 by decide]; norm_num
  have hnot_cut : ¬ IsKVertexCut zigStarCeGraph 6
      (Finset.univ.filter fun v : Fin 15 ↦ zigStarCeX v = 1) := by
    let cut12 : Finset (Fin 15) := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11}
    have hfilt : (Finset.univ.filter fun v : Fin 15 ↦ zigStarCeX v = 1) = cut12 := by
      have h2 : ∀ v : Fin 15, v.1 < 12 ↔ v ∈ cut12 := by decide
      ext v
      have h1 : zigStarCeX v = 1 ↔ v.1 < 12 := by
        rw [zigStarCeX_apply]; split_ifs with h <;> simp [h]
      rw [Finset.mem_filter, and_iff_right (Finset.mem_univ v), h1, h2 v]
    have hle1 : remainingComponents zigStarCeGraph cut12 ≤ 1 := by
      have h12 : (12 : Fin 15) ∉ cut12 := by decide
      have h13 : (13 : Fin 15) ∉ cut12 := by decide
      have h14 : (14 : Fin 15) ∉ cut12 := by decide
      have hcov : ∀ u : Fin 15, (hu : u ∉ cut12) →
          ∃ r ∈ ({12} : Finset (Fin 15)), ∃ hr : r ∉ cut12,
            (remainingGraph zigStarCeGraph cut12).Reachable ⟨u, hu⟩ ⟨r, hr⟩ := by
        intro u hu
        have hu12 : ¬ u.1 < 12 := fun h ↦ hu (by revert u h; decide)
        refine ⟨12, Finset.mem_singleton_self _, h12, ?_⟩
        have hr13 : (remainingGraph zigStarCeGraph cut12).Reachable ⟨13, h13⟩ ⟨12, h12⟩ :=
          SimpleGraph.Adj.reachable
            (show (remainingGraph zigStarCeGraph cut12).Adj ⟨13, h13⟩ ⟨12, h12⟩ from
              (by decide : zigStarCeGraph.Adj 13 12))
        fin_cases u <;> try (exfalso; exact hu12 (by decide))
        · exact .refl _
        · exact hr13
        · exact (SimpleGraph.Adj.reachable
            (show (remainingGraph zigStarCeGraph cut12).Adj ⟨14, h14⟩ ⟨13, h13⟩ from
              (by decide : zigStarCeGraph.Adj 14 13))).trans hr13
      exact (remainingComponents_le_of_hubCover hcov).trans (Finset.card_singleton _).le
    rw [hfilt, isKVertexCut_iff]; omega
  exact ⟨hconn, hcost_pos, ⟨_, hfeas_cut⟩, hmin_cut, hsol, hobj, hnot_cut⟩

end ZigBaseStarCounterexamples
end Papers.arxiv_2602_04984
end
