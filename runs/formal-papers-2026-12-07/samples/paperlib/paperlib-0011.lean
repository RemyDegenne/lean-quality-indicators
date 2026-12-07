@[expose] public section

open Real Filter Set

open scoped ENNReal ContDiff RealInnerProductSpace Topology

namespace MeasureTheory

section CutoffAndBilinear

lemma guoGammaWith_self (d : ℕ) (γ : ℝ) (b : ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin d) → ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    guoGammaWith d γ b θ h h v = guoGammaRawWith d γ b θ h h v := by
  simp only [guoGammaWith]; ring

end CutoffAndBilinear
end MeasureTheory
end
