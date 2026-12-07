@[expose] public section

open MeasureTheory Set

open scoped ENNReal NNReal

namespace EuclideanGeometry

section NoncrossingPathsAndTours

theorem measurable_worstNoncrossingTourLength (n : ℕ) :
    Measurable (worstNoncrossingTourLength (n := n)) := by
  classical
  refine measurable_of_Ioi fun c ↦ ?_
  by_cases hc : c < 0
  · have heq : worstNoncrossingTourLength (n := n) ⁻¹' Set.Ioi c = Set.univ := by
      ext x; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_univ, iff_true]
      exact hc.trans_le (worstNoncrossingTourLength_nonneg x)
    rw [heq]; exact MeasurableSet.univ
  · push Not at hc
    have heq : worstNoncrossingTourLength (n := n) ⁻¹' Set.Ioi c =
        ⋃ σ : Equiv.Perm (Fin n),
          ({x | IsNoncrossingTour x σ} ∩ {x | c < ProbabilityTheory.cycleTourLength x σ}) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_ofPred_eq]
      constructor
      · intro hlt
        let S : Finset (Equiv.Perm (Fin n)) :=
          Finset.univ.filter (fun σ ↦ IsNoncrossingTour x σ)
        have hSne : S.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          have himg_emp : {σ | IsNoncrossingTour x σ} = ∅ := by
            ext σ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            intro h
            have hmem : σ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ σ, h⟩
            rw [hemp] at hmem; exact Finset.notMem_empty σ hmem
          rw [worstNoncrossingTourLength_def, himg_emp, Set.image_empty, Real.sSup_empty] at hlt
          linarith
        obtain ⟨σ, hσS, hmax⟩ :=
          Finset.exists_max_image S (ProbabilityTheory.cycleTourLength x) hSne
        have hσ : IsNoncrossingTour x σ := (Finset.mem_filter.mp hσS).2
        refine ⟨σ, hσ, hlt.trans_le ?_⟩
        rw [worstNoncrossingTourLength_def]
        refine csSup_le (Set.Nonempty.image _ ⟨σ, hσ⟩) ?_
        rintro _ ⟨τ, hτ, rfl⟩
        exact hmax τ (Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hτ⟩)
      · rintro ⟨σ, hσ, hlt⟩
        exact hlt.trans_le (cycleTourLength_le_worstNoncrossingTourLength hσ)
    rw [heq]
    refine MeasurableSet.iUnion fun σ ↦ (measurableSet_isNoncrossingTour n σ).inter ?_
    have hcont : Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin 2) ↦
        ProbabilityTheory.cycleTourLength x σ) := by
      simp_rw [ProbabilityTheory.cycleTourLength_def]
      exact continuous_sum_univ fun i ↦
        Continuous.dist (continuous_apply (σ i)) (continuous_apply _)
    exact (isOpen_lt continuous_const hcont).measurableSet

end NoncrossingPathsAndTours
end EuclideanGeometry
end
