@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal

open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2412_08222

section Architecture

variable {Ω α E : Type*} [AddCommGroup E] [Module ℝ E]

@[simp, grind =] lemma sibDropoutFeature_apply {K : ℕ} (w₀ : ℝ) (w : Fin K → ℝ)
    (active : Finset (Fin K)) (Z : Ω → E) (Zaux : Fin K → Ω → E) (ω : Ω) :
    sibDropoutFeature w₀ w active Z Zaux ω = w₀ • Z ω + ∑ i ∈ active, w i • Zaux i ω := rfl

end Architecture
end Papers.arxiv_2412_08222
end
end
