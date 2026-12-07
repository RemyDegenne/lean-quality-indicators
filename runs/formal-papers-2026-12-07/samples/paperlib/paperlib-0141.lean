@[expose] public section

open scoped ENNReal

namespace Dynamics

section SignalSpaces

theorem IsL2Signal.add {y₁ y₂ : ℝ → ℝ} (hy₁ : IsL2Signal y₁) (hy₂ : IsL2Signal y₂) :
    IsL2Signal (y₁ + y₂) := by
  refine ⟨hy₁.1.add hy₂.1, ?_⟩
  have hmeas : AEMeasurable (fun t ↦ (2 : ℝ≥0∞) * ENNReal.ofReal ((y₁ t) ^ 2))
      (MeasureTheory.volume.restrict (Set.Ici 0)) :=
    ((hy₁.1.pow 2).aemeasurable.ennreal_ofReal).const_mul 2
  have hmul : ∀ y : ℝ → ℝ, (∫⁻ t in Set.Ici (0 : ℝ), 2 * ENNReal.ofReal ((y t) ^ 2)) =
      2 * l2EnergySq y := fun _ ↦ MeasureTheory.lintegral_const_mul' _ _ (by simp)
  have hle : l2EnergySq (y₁ + y₂) ≤ 2 * l2EnergySq y₁ + 2 * l2EnergySq y₂ := by
    rw [← hmul y₁, ← hmul y₂, ← MeasureTheory.lintegral_add_left' hmeas]
    refine MeasureTheory.lintegral_mono fun t ↦ ?_
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [Pi.add_apply]; nlinarith [sq_nonneg (y₁ t - y₂ t)]
  exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (by simp) hy₁.2, ENNReal.mul_lt_top (by simp) hy₂.2⟩)

end SignalSpaces
end Dynamics
end
