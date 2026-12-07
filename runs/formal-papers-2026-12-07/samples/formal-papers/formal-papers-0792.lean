@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_09137

open MeasureTheory Set intervalIntegral

open scoped ContDiff Real

theorem ae_eq_zero_of_forall_integral_mul_squireMode_eq_zero {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Ioc (-1 : ℝ) 1)))
    (h : ∀ k : ℕ, 0 < k → ∫ y in (-1 : ℝ)..1, g y * squireMode k y = 0) :
    g =ᵐ[volume.restrict (Set.Ioc (-1 : ℝ) 1)] 0 := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (-1 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  refine TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero
    (hg.integrable (by norm_num)) fun k hk ↦ ?_
  have heq : ∀ x : ℝ, (k : ℝ) * Real.pi * (x - (-1 : ℝ)) / (1 - (-1 : ℝ)) =
      (k : ℝ) * Real.pi / 2 * (x + 1) := fun x ↦ by ring
  simpa only [squireMode_def, heq] using h k hk

end Papers.arxiv_2602_09137
end
end
