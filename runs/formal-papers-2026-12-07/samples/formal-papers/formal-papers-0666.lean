@[expose] public section

namespace Papers.arxiv_2403_04863

open Finset Filter

open scoped InnerProductSpace Topology NNReal

section VectorBeckmann

variable {E : Type*}

@[simp, grind =] theorem bprTravelTime_zero (tBar fBar : E → ℝ) (ρ : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    bprTravelTime tBar fBar ρ μ 0 = (WithLp.equiv 2 (E → ℝ)).symm tBar := by ext e; simp [hμ]

end VectorBeckmann
end Papers.arxiv_2403_04863
end
