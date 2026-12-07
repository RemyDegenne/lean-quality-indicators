@[expose] public section

open ENNReal Function Set

namespace Papers.arxiv_2203_10394

section MorphismsAndConnections

section Morphisms

variable {C₁ C₂ C₃ : Type*} [Preorder C₁] [CoverMeet C₁] [Preorder C₂] [CoverMeet C₂]
  [Preorder C₃] [CoverMeet C₃]

theorem IsLowerMorphism.toIsCoverMorphism {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞} {f : C₁ → C₂}
    (hf : IsLowerMorphism h₁ h₂ f) : IsCoverMorphism f := ⟨hf.1, hf.2.1⟩

end Morphisms
end MorphismsAndConnections
end Papers.arxiv_2203_10394
end
