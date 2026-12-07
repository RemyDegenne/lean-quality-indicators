public section

noncomputable section

open MeasureTheory Filter Set Topology Function

open scoped ENNReal NNReal ContDiff

namespace Papers.arxiv_2406_08209

section CubicBranches

theorem measurable_example1Inv₂ (h : ℝ) : Measurable (example1Inv₂ h) := by
  by_cases hh : 0 < h
  · let raw : ℝ → ℝ := fun y ↦
      if y ≤ -example1CritVal h then -example1CritPoint h
      else if example1CritVal h ≤ y then example1CritPoint h
      else example1Inv₂ h y
    have hraw_mono : Monotone raw := by
      have hc : 0 < example1CritPoint h := example1CritPoint_pos hh
      have hv : 0 < example1CritVal h := example1CritVal_pos hh
      intro y₁ y₂ hy; dsimp only [raw]; split_ifs
      all_goals try exact le_rfl
      all_goals try linarith
      · exact le_of_lt (example1Inv₂_mem_and_apply hh
          (⟨by linarith, by linarith⟩ : y₂ ∈ Ioo (-example1CritVal h) (example1CritVal h))).1.1
      · exact le_of_lt (example1Inv₂_mem_and_apply hh
          (⟨by linarith, by linarith⟩ : y₁ ∈ Ioo (-example1CritVal h) (example1CritVal h))).1.2
      · obtain ⟨hx1, heq1⟩ := example1Inv₂_mem_and_apply hh
          (⟨by linarith, by linarith⟩ : y₁ ∈ Ioo (-example1CritVal h) (example1CritVal h))
        obtain ⟨hx2, heq2⟩ := example1Inv₂_mem_and_apply hh
          (⟨by linarith, by linarith⟩ : y₂ ∈ Ioo (-example1CritVal h) (example1CritVal h))
        by_contra hlt; push Not at hlt
        have hgt := cubic_strictMonoOn_Icc hh ⟨le_of_lt hx2.1, le_of_lt hx2.2⟩
          ⟨le_of_lt hx1.1, le_of_lt hx1.2⟩ hlt; linarith
    have hind : example1Inv₂ h = (Ioo (-example1CritVal h) (example1CritVal h)).indicator raw := by
      ext y; by_cases hy : y ∈ Ioo (-example1CritVal h) (example1CritVal h)
      · rw [indicator_of_mem hy]; dsimp only [raw]
        rw [ite_eq_right_iff.mpr (fun h' ↦ absurd hy.1 (not_lt.2 h')),
          ite_eq_right_iff.mpr (fun h' ↦ absurd hy.2 (not_lt.2 h'))]
      · rw [indicator_of_notMem hy]; exact dite_eq_right_iff.mpr fun h' ↦ absurd h'.2 hy
    rw [hind]; exact hraw_mono.measurable.indicator measurableSet_Ioo
  · have hzero : example1Inv₂ h = 0 := by
      ext y; exact dite_eq_right_iff.mpr fun h' ↦ absurd h'.1 hh
    rw [hzero]; exact measurable_const

end CubicBranches
end Papers.arxiv_2406_08209
end
end
