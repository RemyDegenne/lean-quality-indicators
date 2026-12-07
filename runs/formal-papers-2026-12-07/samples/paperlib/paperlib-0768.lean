public section

namespace Dynamics

open Filter Function Metric Set Topology

section ParabolicRenormalization

theorem differentiableOn_insert_zero_parabolicRenormalizationOf
    {H R : ℂ → ℂ} {V : Set ℂ} {M : ℝ} {τ : ℂ}
    (hR : IsParabolicRenormalizationOf H R V) (hV_open : IsOpen V)
    (hV_uhp : {w : ℂ | M < w.im} ⊆ V) (hH : DifferentiableOn ℂ H V)
    (hlim : Tendsto (fun w : ℂ ↦ H w - w) (comap Complex.im atTop) (𝓝 τ)) :
    DifferentiableOn ℂ R (insert 0 (fatouCylProj '' V)) := by
  rintro u (rfl | hu)
  · exact (hasDerivAt_zero_parabolicRenormalizationOf hR hV_uhp hlim).differentiableAt
      |>.differentiableWithinAt
  · exact (differentiableAt_parabolicRenormalizationOf hR hV_open hH hu).differentiableWithinAt

end ParabolicRenormalization
end Dynamics
end
