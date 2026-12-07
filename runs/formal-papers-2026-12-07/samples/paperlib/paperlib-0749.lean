public section

open scoped Topology Matrix

namespace ButcherTableau

section ProtheroRobinson

variable {s : ℕ}

lemma protheroRobinsonDefect_def (T : ButcherTableau s) (g g' : ℝ → ℂ) (t₀ h : ℝ) (lam : ℂ) :
    T.protheroRobinsonDefect g g' t₀ h lam =
      have := Classical.propDecidable ((T.stabilityPencil ((h : ℂ) * lam)).det = 0)
      if (T.stabilityPencil ((h : ℂ) * lam)).det = 0 then 0
      else -T.protheroRobinsonStepResidual g g' t₀ h -
        ((h : ℂ) * lam) * dotProduct T.complexWeights
          ((T.stabilityPencil ((h : ℂ) * lam))⁻¹ *ᵥ
            T.protheroRobinsonStageResidual g g' t₀ h) := by rfl

end ProtheroRobinson
end ButcherTableau
end
