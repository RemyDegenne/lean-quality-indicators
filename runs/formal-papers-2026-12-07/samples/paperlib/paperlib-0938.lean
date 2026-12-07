public section

namespace PaperLib.DirichletBeta

section RightHalfPlaneContinuation

open Complex Filter Set

open scoped Topology

theorem differentiableOn_tsum_dirichletBetaPairTerm :
    DifferentiableOn ℂ (fun s : ℂ ↦ ∑' k : ℕ, dirichletBetaPairTerm s k)
      {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  change 0 < s₀.re at hs₀
  let σ₀ : ℝ := s₀.re / 2
  have hσ₀ : 0 < σ₀ := half_pos hs₀
  let U : Set ℂ := {w : ℂ | σ₀ < w.re ∧ ‖w‖ < ‖s₀‖ + 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_norm continuous_const)
  have hs₀U : s₀ ∈ U := ⟨half_lt_self hs₀, lt_add_one ‖s₀‖⟩
  have hdiffU : DifferentiableOn ℂ (fun w : ℂ ↦ ∑' k : ℕ, dirichletBetaPairTerm w k) U := by
    refine differentiableOn_tsum_of_summable_norm
      ((summable_one_div_four_mul_add_one_rpow hσ₀).mul_left (2 * (‖s₀‖ + 1)))
      (fun k ↦ (differentiable_dirichletBetaPairTerm k).differentiableOn) hU_open ?_
    intro k w hw
    have hw_re : 0 < w.re := hσ₀.trans hw.1
    refine (norm_dirichletBetaPairTerm_le hw_re k).trans ?_
    have hmul : 2 * ‖w‖ * (1 / (4 * k + 1 : ℝ) ^ (w.re + 1)) ≤
        2 * (‖s₀‖ + 1) * (1 / (4 * k + 1 : ℝ) ^ (σ₀ + 1)) := by
      gcongr
      · exact hw.2.le
      · exact (by norm_cast; linarith : (1 : ℝ) ≤ 4 * k + 1)
      · exact hw.1.le
    exact hmul
  exact (hdiffU.differentiableAt (hU_open.mem_nhds hs₀U)).differentiableWithinAt

end RightHalfPlaneContinuation
end PaperLib.DirichletBeta
end
