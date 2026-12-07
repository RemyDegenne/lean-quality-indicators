public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti

open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2011_10521

theorem map_uStep_eq_unifKernel {K : ℕ} (Q : MultiServerFCFS K) (u : List (Fin K)) :
    (volume.restrict (Set.Ioc (0 : ℝ) 1)).map (uStep Q u) =
      unifKernel (qRate Q) Q.unifRate u := by
  let _ := isProbabilityMeasure_unitIoc
  let μ₀ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hu_m : Measurable (uStep Q u) :=
    (measurable_uStep Q).comp (measurable_const.prodMk measurable_id)
  have _ : IsProbabilityMeasure (μ₀.map (uStep Q u)) :=
    (Measure.isProbabilityMeasure_map_iff hu_m.aemeasurable).mpr inferInstance
  have _ : IsMarkovKernel (unifKernel (qRate Q) Q.unifRate) :=
    isMarkovKernel_unifKernel (isUniformizableRate_qRate Q)
  change μ₀.map (uStep Q u) = unifKernel (qRate Q) Q.unifRate u
  rw [Measure.ext_iff_singleton]
  have hne : ∀ v : List (Fin K), v ≠ u →
      (μ₀.map (uStep Q u)) {v} = unifKernel (qRate Q) Q.unifRate u {v} := by
    intro v hvu
    rw [Measure.map_apply hu_m (measurableSet_singleton v), unifKernel_apply_singleton,
      unifMatrix_of_ne (qRate Q) Q.unifRate hvu, qRate_apply, add_div, Finset.sum_div,
      Finset.sum_div]
    have hpre_eq : (uStep Q u) ⁻¹' {v} =
        (⋃ i ∈ Finset.univ.filter (fun i : Fin K ↦ v = u ++ [i]),
          Set.Ioc (arrLo Q i) (arrHi Q i)) ∪
        (⋃ p ∈ (Finset.univ : Finset (Σ i : Fin K, Fin (inServiceIndices Q u i).length)).filter
            (fun p ↦ v = u.eraseIdx ((inServiceIndices Q u p.1)[p.2].1)),
          Set.Ioc (depLo Q p.1 + (p.2.1 : ℝ) * (Q.mu p.1 / Q.unifRate))
            (depLo Q p.1 + ((p.2.1 : ℝ) + 1) * (Q.mu p.1 / Q.unifRate))) := by
      ext θ
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iUnion,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hstep
        by_cases harr : ∃ i : Fin K, θ ∈ Set.Ioc (arrLo Q i) (arrHi Q i)
        · obtain ⟨i, hi⟩ := harr
          rw [uStep_of_mem_arr Q u hi] at hstep
          exact Or.inl ⟨i, hstep.symm, hi⟩
        · push Not at harr
          by_cases hdep : ∃ i : Fin K, θ ∈ Set.Ioc (depLo Q i)
              (depLo Q i + (inServiceCount Q u i : ℝ) * (Q.mu i / Q.unifRate))
          · obtain ⟨i, hi⟩ := hdep
            rw [← inServiceIndices_length Q u i, mem_Ioc_add_mul_iff
              (div_pos (Q.mu_pos i) Q.unifRate_pos)] at hi
            obtain ⟨r, hr⟩ := hi
            rw [uStep_of_mem_depSlice Q u r hr] at hstep
            exact Or.inr ⟨⟨i, r⟩, hstep.symm, hr⟩
          · push Not at hdep
            rw [uStep_eq_self_of_outside Q u harr hdep] at hstep
            exact absurd hstep.symm hvu
      · rintro (⟨i, hvi, hi⟩ | ⟨⟨i, r⟩, hvi, hr⟩)
        · rw [uStep_of_mem_arr Q u hi, hvi]
        · rw [uStep_of_mem_depSlice Q u r hr, hvi]
    have hdisj_arr : PairwiseDisjoint
        (↑(Finset.univ.filter (fun i : Fin K ↦ v = u ++ [i])) : Set (Fin K))
        (fun i ↦ Set.Ioc (arrLo Q i) (arrHi Q i)) :=
      fun _ _ _ _ hij ↦ Ioc_arr_disjoint Q hij
    have hslice_sub : ∀ (i : Fin K) (r : Fin (inServiceIndices Q u i).length),
        Set.Ioc (depLo Q i + (r.1 : ℝ) * (Q.mu i / Q.unifRate))
          (depLo Q i + ((r.1 : ℝ) + 1) * (Q.mu i / Q.unifRate)) ⊆
        Set.Ioc (depLo Q i) (depHi Q i) := fun i r ↦ by
      refine Set.Ioc_subset_Ioc (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
        (div_nonneg (Q.mu_pos i).le Q.unifRate_pos.le))) ?_
      have h1 : ((r.1 : ℝ) + 1) * (Q.mu i / Q.unifRate) ≤
            (inServiceCount Q u i : ℝ) * (Q.mu i / Q.unifRate) := by
        rw [← inServiceIndices_length Q u i]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast r.2)
          (div_nonneg (Q.mu_pos i).le Q.unifRate_pos.le)
      exact (add_le_add_right h1 _).trans (depLo_add_inService_le_depHi Q u i)
    have hdisj_dep : PairwiseDisjoint
        (↑((Finset.univ : Finset (Σ i : Fin K, Fin (inServiceIndices Q u i).length)).filter
          (fun p ↦ v = u.eraseIdx ((inServiceIndices Q u p.1)[p.2].1))) :
          Set (Σ i : Fin K, Fin (inServiceIndices Q u i).length))
        (fun p ↦ Set.Ioc (depLo Q p.1 + (p.2.1 : ℝ) * (Q.mu p.1 / Q.unifRate))
          (depLo Q p.1 + ((p.2.1 : ℝ) + 1) * (Q.mu p.1 / Q.unifRate))) := by
      rintro ⟨i₁, r₁⟩ _ ⟨i₂, r₂⟩ _ hne
      by_cases hi : i₁ = i₂
      · subst hi
        have hr_ne : r₁ ≠ r₂ := fun h ↦ hne (congrArg (Sigma.mk i₁) h)
        exact Ioc_slice_disjoint (div_pos (Q.mu_pos i₁) Q.unifRate_pos) hr_ne
      · exact (Ioc_dep_disjoint Q hi).mono (hslice_sub i₁ r₁) (hslice_sub i₂ r₂)
    have hdisj_ad : Disjoint
        (⋃ i ∈ Finset.univ.filter (fun i : Fin K ↦ v = u ++ [i]),
          Set.Ioc (arrLo Q i) (arrHi Q i))
        (⋃ p ∈ (Finset.univ : Finset (Σ i : Fin K, Fin (inServiceIndices Q u i).length)).filter
            (fun p ↦ v = u.eraseIdx ((inServiceIndices Q u p.1)[p.2].1)),
          Set.Ioc (depLo Q p.1 + (p.2.1 : ℝ) * (Q.mu p.1 / Q.unifRate))
            (depLo Q p.1 + ((p.2.1 : ℝ) + 1) * (Q.mu p.1 / Q.unifRate))) := by
      simp only [Set.disjoint_iUnion_left, Set.disjoint_iUnion_right]
      intro ⟨i₂, r⟩ _ i₁ _
      exact (Ioc_arr_disjoint_dep Q i₁ i₂).mono_right (hslice_sub i₂ r)
    rw [hpre_eq,
      measure_union hdisj_ad (Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Ioc),
      measure_biUnion_finset hdisj_arr (fun _ _ ↦ measurableSet_Ioc),
      measure_biUnion_finset hdisj_dep (fun _ _ ↦ measurableSet_Ioc)]
    have harr_meas : ∀ i : Fin K,
        μ₀ (Set.Ioc (arrLo Q i) (arrHi Q i)) = ENNReal.ofReal (Q.arrivalRate i / Q.unifRate) := by
      intro i
      rw [Measure.restrict_apply measurableSet_Ioc,
        Set.inter_eq_left.mpr (Ioc_arr_subset_Ioc_unit Q i), Real.volume_Ioc, arrHi,
        add_sub_cancel_left]
    have hdep_meas : ∀ p : Σ i : Fin K, Fin (inServiceIndices Q u i).length,
        μ₀ (Set.Ioc (depLo Q p.1 + (p.2.1 : ℝ) * (Q.mu p.1 / Q.unifRate))
          (depLo Q p.1 + ((p.2.1 : ℝ) + 1) * (Q.mu p.1 / Q.unifRate))) =
          ENNReal.ofReal (Q.mu p.1 / Q.unifRate) := by
      rintro ⟨i, r⟩
      rw [Measure.restrict_apply measurableSet_Ioc,
        Set.inter_eq_left.mpr ((hslice_sub i r).trans (Ioc_dep_subset_Ioc_unit Q i)),
        Real.volume_Ioc]
      congr 1
      ring
    simp_rw [harr_meas, hdep_meas]
    have harr_nn : ∀ i : Fin K,
        0 ≤ (if v = u ++ [i] then Q.arrivalRate i else 0) / Q.unifRate := fun i ↦ by
      split_ifs
      · exact div_nonneg (Q.arrivalRate_nonneg i) Q.unifRate_pos.le
      · simp
    have hdep_nn : ∀ k : Fin (servicePrefix Q u).length,
        0 ≤ (if v = u.eraseIdx k.1 then Q.mu ((servicePrefix Q u)[k]) else 0) / Q.unifRate :=
      fun k ↦ by
        split_ifs
        · exact div_nonneg (Q.mu_pos _).le Q.unifRate_pos.le
        · simp
    have hsum_arr : ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ v = u ++ [i]),
        ENNReal.ofReal (Q.arrivalRate i / Q.unifRate) =
        ENNReal.ofReal
          (∑ i : Fin K, (if v = u ++ [i] then Q.arrivalRate i else 0) / Q.unifRate) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ harr_nn i, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp
    have hsum_dep :
        ∑ p ∈ (Finset.univ : Finset (Σ i : Fin K, Fin (inServiceIndices Q u i).length)).filter
          (fun p ↦ v = u.eraseIdx ((inServiceIndices Q u p.1)[p.2].1)),
          ENNReal.ofReal (Q.mu p.1 / Q.unifRate) =
        ENNReal.ofReal (∑ k : Fin (servicePrefix Q u).length,
          (if v = u.eraseIdx k.1 then Q.mu ((servicePrefix Q u)[k]) else 0) / Q.unifRate) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hdep_nn k, Finset.sum_filter]
      let toFun : (Σ i : Fin K, Fin (inServiceIndices Q u i).length) →
          Fin (servicePrefix Q u).length := fun p ↦ (inServiceIndices Q u p.1)[p.2]
      have hto_inj : Function.Injective toFun := by
        rintro ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ heq
        have hget1 := getElem_inServiceIndices_get Q u i₁ r₁
        have hget2 := getElem_inServiceIndices_get Q u i₂ r₂
        have hi : i₁ = i₂ := by
          rw [← hget1, ← hget2]
          congr 1
        subst hi
        congr 1
        have hval := (inServiceIndices_nodup Q u i₁).getElem_inj_iff.mp heq
        exact Fin.ext hval
      have hto_surj : Function.Surjective toFun := fun k ↦ by
        let i := (servicePrefix Q u)[k]
        have hmem : k ∈ inServiceIndices Q u i := (mem_inServiceIndices_iff Q u i k).mpr rfl
        obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp hmem
        exact ⟨⟨i, ⟨r, hr⟩⟩, hget⟩
      let e := Equiv.ofBijective toFun ⟨hto_inj, hto_surj⟩
      have he_eq : ∀ p, e p = (inServiceIndices Q u p.1)[p.2] ∧ (servicePrefix Q u)[e p] = p.1 :=
        fun p ↦ ⟨rfl, getElem_inServiceIndices_get Q u p.1 p.2⟩
      rw [← Equiv.sum_comp e (fun k : Fin (servicePrefix Q u).length ↦ ENNReal.ofReal
        ((if v = u.eraseIdx k.1 then Q.mu (servicePrefix Q u)[k] else 0) / Q.unifRate))]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [(he_eq p).2, (he_eq p).1]
      split_ifs with h
      · rfl
      · simp
    rw [hsum_arr, hsum_dep, ← ENNReal.ofReal_add
      (Finset.sum_nonneg fun i _ ↦ harr_nn i) (Finset.sum_nonneg fun k _ ↦ hdep_nn k)]
  intro v
  rcases ne_or_eq v u with hvu | rfl
  · exact hne v hvu
  · have hsum_compl : ∀ (ν : Measure (List (Fin K))) [IsProbabilityMeasure ν],
        ν {v} + ∑' w : {w : List (Fin K) // w ≠ v}, ν {w.1} = 1 := fun ν _ ↦ by
      have htot := Measure.tsum_indicator_apply_singleton ν ({v}ᶜ : Set _)
        (measurableSet_singleton v).compl
      have hcompl : ν {v} + ν ({v}ᶜ) = 1 := by
        rw [← measure_union disjoint_compl_right (measurableSet_singleton v).compl,
          Set.union_compl_self, measure_univ]
      rw [← hcompl]
      congr 1
      have hsub : (∑' w : {w : List (Fin K) // w ≠ v}, ν {w.1}) =
          ∑' x : List (Fin K), ({v}ᶜ : Set (List (Fin K))).indicator (fun y ↦ ν {y}) x := by
        rw [← tsum_subtype ({v}ᶜ : Set (List (Fin K))) (fun y ↦ ν {y})]
        rfl
      exact hsub.trans htot
    have hsum1 := hsum_compl (μ₀.map (uStep Q v))
    have hsum2 := hsum_compl (unifKernel (qRate Q) Q.unifRate v)
    have heq_sum :
        ∑' w : {w : List (Fin K) // w ≠ v}, (μ₀.map (uStep Q v)) {w.1} =
        ∑' w : {w : List (Fin K) // w ≠ v}, unifKernel (qRate Q) Q.unifRate v {w.1} :=
      tsum_congr fun w ↦ hne w.1 w.2
    have hfin : ∑' w : {w : List (Fin K) // w ≠ v}, unifKernel (qRate Q) Q.unifRate v {w.1} ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (le_of_le_of_eq le_add_self hsum2)
    rw [heq_sum] at hsum1
    exact (ENNReal.add_left_inj hfin).mp (hsum1.trans hsum2.symm)

end Papers.arxiv_2011_10521
end
end
