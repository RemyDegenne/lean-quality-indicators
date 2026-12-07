public section

namespace Papers.arxiv_2211_16411

open Matrix

theorem minkowskiInner_def :
    minkowskiInner = fun p x ↦ ∑ μ : Fin 4, minkowskiDiag μ * p μ * x μ := by rfl

end Papers.arxiv_2211_16411
end
