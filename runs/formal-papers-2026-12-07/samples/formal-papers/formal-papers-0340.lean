public section

namespace Papers.arxiv_2309_14890

noncomputable section

open Filter Topology MeasureTheory

open scoped Real

theorem summable_beamTermII (t x : ℝ) : Summable (beamTermII t x) :=
  Summable.of_norm_bounded (summable_four_div_pi_odd_pow (by decide : 1 < 3)) fun n ↦ by
    rw [beamTermII_apply, Real.norm_eq_abs]
    exact abs_four_div_pi_mul_trig_div_pow_le (Real.abs_sin_le_one _) (Real.abs_sin_le_one _) n 3

end
end Papers.arxiv_2309_14890
end
