public section

open MeasureTheory ProbabilityTheory Filter Set

open scoped Topology

namespace PaperLib.ProbabilityTheory

section DupireForwardPDE

theorem satisfiesDupireForwardPDE_dupireLocalVolSq {C : ℝ → ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (h_time : ∀ p ∈ D, DifferentiableAt ℝ (fun s ↦ C s p.2) p.1)
    (h_strike : ∀ p ∈ D, ∀ᶠ u in 𝓝 p.2, DifferentiableAt ℝ (C p.1) u)
    (h_strike2 : ∀ p ∈ D, DifferentiableAt ℝ (deriv (C p.1)) p.2)
    (h_curv : ∀ p ∈ D, deriv (deriv (C p.1)) p.2 ≠ 0) :
    SatisfiesDupireForwardPDE (dupireLocalVolSq C) C D := by
  refine ⟨h_time, h_strike, h_strike2, fun p hp ↦ ?_⟩
  have hne := h_curv p hp
  rw [dupireLocalVolSq_apply]
  field_simp [hne]

end DupireForwardPDE
end PaperLib.ProbabilityTheory
end
