public section

open MeasureTheory ProbabilityTheory Set Filter

open scoped ENNReal NNReal Topology

namespace InformationTheory

section ENNRealGibbs

variable {Ω : Type*} [MeasurableSpace Ω]

theorem gibbsMeasureENNReal_const (π : Measure Ω) [IsProbabilityMeasure π]
    {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    gibbsMeasureENNReal π (fun _ ↦ c) = π := by
  have hpos : (-(c : EReal)).exp ≠ 0 :=
    (EReal.zero_lt_exp_iff.mpr (by
      rw [← EReal.coe_ennreal_toReal hc, ← EReal.coe_neg]
      exact EReal.bot_lt_coe _)).ne'
  have htop : (-(c : EReal)).exp ≠ ⊤ :=
    (EReal.exp_lt_top_iff.mpr (by
      rw [← EReal.coe_ennreal_toReal hc, ← EReal.coe_neg]
      exact EReal.coe_lt_top _)).ne
  rw [gibbsMeasureENNReal_def, lintegral_const, measure_univ, mul_one,
    ENNReal.div_self hpos htop]
  exact withDensity_one

end ENNRealGibbs
end InformationTheory
end
