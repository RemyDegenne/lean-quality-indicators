public section

open scoped AbstractMeasure Polynomial PowerSeries Topology

open Finset Filter

namespace PaperLib.NumberTheory.Iwasawa.PAdicMeasureInterp

section PadicIntegration

variable {p : ℕ} [hp : Fact p.Prime]

theorem PAdicMeasure.integral_twist (φ : C(ℤ_[p], ℤ_[p])) (μ : PAdicMeasure p ℤ_[p])
    (f : C(ℤ_[p], ℤ_[p])) : (μ.twist φ).integral f = μ.integral (φ * f) := by
  refine (μ.twist φ).integral_eq_of_tendsto f ?_
  have hcont : Continuous (fun h : C(ℤ_[p], ℤ_[p]) ↦ μ.integral (φ * h)) :=
    μ.integralCLM.continuous.comp (continuous_const.mul continuous_id)
  refine ((hcont.tendsto f).comp (tendsto_indicator_approx f)).congr fun n ↦ ?_
  dsimp only [Function.comp_apply]; rw [Finset.mul_sum, μ.integral_sum, riemannSum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [show φ * (f (a : ℤ_[p]) • indicatorBall n (a : ZMod (p ^ n))) =
    f (a : ℤ_[p]) • (φ * indicatorBall n (a : ZMod (p ^ n))) by ext x; simp, μ.integral_smul]; rfl

end PadicIntegration
end PaperLib.NumberTheory.Iwasawa.PAdicMeasureInterp
end
