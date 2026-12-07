public section

noncomputable section

open InnerProductSpace Laplacian MeasureTheory

open scoped InnerProductSpace NNReal

namespace PaperLib.MeasureTheory

namespace IsWaveInitialData

variable {γ₁ γ₂ : ℝ≥0} {v₀ v₀Tilde : EuclideanSpace ℝ (Fin 3) → ℝ}

theorem exists_holderWith_laplacian (h : IsWaveInitialData γ₁ γ₂ v₀ v₀Tilde) :
    ∃ K₁ : ℝ≥0, HolderWith K₁ γ₁ (Δ v₀) := h.2.2.2.2.2.1

end IsWaveInitialData
end PaperLib.MeasureTheory
end
end
