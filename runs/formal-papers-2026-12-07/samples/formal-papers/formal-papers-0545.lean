public section

open Filter Set Topology

namespace Papers.arxiv_2106_03935

@[simp, grind =]
theorem reflectedInS_iff {θ : ℝ} {f : ℂ → ℂ} :
    ReflectedInS θ f ↔ Differentiable ℂ f ∧
      ∀ φ : ℝ, |φ| < θ →
        MeasureTheory.IntegrableOn (fun t : ℝ ↦ f (-rayPoint φ t)) (Set.Ioi 0) := by rfl

end Papers.arxiv_2106_03935
end
