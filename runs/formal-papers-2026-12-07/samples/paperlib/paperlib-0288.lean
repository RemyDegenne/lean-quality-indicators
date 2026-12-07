@[expose] public section

open Filter MeasureTheory Set

open scoped Topology

namespace Real

theorem indicator_Ici_dini_sharpness :
    let f := Set.indicator (Set.Ici (0 : ℝ)) (fun _ ↦ (1 : ℝ))
    UpperSemicontinuous f ∧
      (∀ x : ℝ, ContinuousWithinAt f (Set.Ici x) x) ∧
      (∀ x : ℝ, upperRightDini f x = 0) ∧
      ¬ LowerSemicontinuousOn f (Set.Icc (-1) 1) ∧
      ¬ (f 1 ≤ f (-1)) := by
  refine ⟨isClosed_Ici.upperSemicontinuous_indicator zero_le_one,
    fun x ↦ (hasDerivWithinAt_Ioi_iff_Ici.mp
      (hasDerivWithinAt_Ioi_indicator_Ici x)).continuousWithinAt,
    upperRightDini_indicator_Ici, fun hlsc ↦ ?_, ?_⟩
  · apply not_lowerSemicontinuousAt_indicator_Ici_zero
    have h0 : (0 : ℝ) ∈ Set.Icc (-1) 1 := by norm_num
    have hnhds : Set.Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
    intro y hy
    simpa [nhdsWithin_eq_nhds.mpr hnhds] using hlsc 0 h0 y hy
  · simp [Set.indicator_of_mem, Set.indicator_of_notMem]

end Real
end
