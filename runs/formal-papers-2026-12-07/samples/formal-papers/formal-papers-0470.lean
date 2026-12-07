public section

noncomputable section

namespace Papers.arxiv_2412_20934

open Filter Finset MeasureTheory Polynomial ProbabilityTheory Set

open scoped ContDiff ENNReal NNReal Nat Topology

section Row5Student

theorem isReversibleDiffusionOn_studentDiffusion {α : ℝ} (hα : 1 < α) :
    IsReversibleDiffusionOn ⊥ ⊤ (studentDiffusionDrift α) studentDiffusionVolatility
      (studentDiffusionDensity α) := by
  have hπ := isStationaryDensityOn_studentDiffusionDensity hα
  have hint_var : IntegrableOn (fun x ↦ (1 / 2 : ℝ) * studentDiffusionVolatility x ^ 2 *
      studentDiffusionDensity α x) (openInterval ⊥ ⊤) := by
    have heq : (fun x ↦ (1 / 2 : ℝ) * studentDiffusionVolatility x ^ 2 *
        studentDiffusionDensity α x) =
        fun x ↦ studentDiffusionDensity α x + x ^ 2 * studentDiffusionDensity α x := by
      ext x; rw [half_sq_studentVolatility]; ring
    rw [heq]; exact hπ.integrableOn_pi.add hπ.integrableOn_sq_mul_pi
  have hint_flux' : IntegrableOn (fun x ↦ studentDiffusionDrift α x *
      studentDiffusionDensity α x) (openInterval ⊥ ⊤) := by
    have heq : (fun x ↦ studentDiffusionDrift α x * studentDiffusionDensity α x) =
        fun x ↦ (1 - 2 * α) * (x * studentDiffusionDensity α x) := by
      ext x; rw [studentDiffusionDrift_apply]; ring
    rw [heq]; exact (integrableOn_id_mul_density hπ).const_mul (1 - 2 * α)
  rw [openInterval_bot_top] at hint_var hint_flux'
  refine ⟨hπ, Continuous.continuousOn (Real.continuous_sqrt.comp
    (continuous_const.mul (continuous_const.add (continuous_pow 2)))),
    by rwa [openInterval_bot_top], fun x _ ↦ hasDerivAt_studentVarianceMulDensity α x, ?_, ?_⟩
  · exact tendsto_zero_rightFilter_bot_of_hasDerivAt_integrable (b := 0)
      (fun x _ ↦ hasDerivAt_studentVarianceMulDensity α x)
      (hint_var.mono_set (Set.subset_univ _)) (hint_flux'.mono_set (Set.subset_univ _))
  · exact tendsto_zero_leftFilter_top_of_hasDerivAt_integrable (a := 0)
      (fun x _ ↦ hasDerivAt_studentVarianceMulDensity α x)
      (hint_var.mono_set (Set.subset_univ _)) (hint_flux'.mono_set (Set.subset_univ _))

end Row5Student
end Papers.arxiv_2412_20934
end
end
