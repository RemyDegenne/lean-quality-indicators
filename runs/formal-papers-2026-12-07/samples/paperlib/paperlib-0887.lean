public section

noncomputable section

namespace ConservationLaw

open MeasureTheory Set Filter Topology Function

open scoped Convolution

theorem memW3InftyLocReal_of_contDiff_three {V : ℝ → ℝ} (hV : ContDiff ℝ 3 V) :
    MemW3InftyLocReal V where
  contDiff := hV.of_le (by norm_num)
  locallyLipschitz_deriv2 := fun a b ↦ by
    have hd2 : ContDiff ℝ 1 (deriv (deriv V)) := by
      have hd1 : ContDiff ℝ 2 (deriv V) := hV.deriv' (n := 2)
      exact hd1.deriv' (n := 1)
    have hd3_cont : Continuous (deriv (deriv (deriv V))) := hd2.continuous_deriv le_rfl
    have hd2_diff : Differentiable ℝ (deriv (deriv V)) := hd2.differentiable one_ne_zero
    by_cases hab : a ≤ b
    · have hne : (Icc a b).Nonempty := ⟨a, left_mem_Icc.mpr hab⟩
      obtain ⟨ξ₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne
        (continuous_abs.comp hd3_cont).continuousOn
      refine ⟨|deriv (deriv (deriv V)) ξ₀|, abs_nonneg _, fun ξ hξ ξ' hξ' ↦ ?_⟩
      simpa [Real.norm_eq_abs, abs_sub_comm] using
        Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := deriv (deriv V)) (f' := deriv (deriv (deriv V)))
          (fun z _ ↦ hd2_diff.differentiableAt.hasDerivAt.hasDerivWithinAt)
          (fun z hz ↦ by rw [Real.norm_eq_abs]; exact hmax hz)
          (convex_Icc a b) hξ' hξ
    · refine ⟨0, le_rfl, fun ξ hξ ↦ ?_⟩
      exact absurd (hξ.1.trans hξ.2) hab

end ConservationLaw
end
end
