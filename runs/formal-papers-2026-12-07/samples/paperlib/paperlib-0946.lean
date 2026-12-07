public section

noncomputable section

open MeasureTheory Set Filter Topology

open scoped Manifold ContDiff Matrix

namespace MeasureTheory

namespace TorusCurrent

@[ext]
theorem ext {n k : ℕ} {c₁ c₂ : TorusCurrent n k} (h : ∀ φ, c₁ φ = c₂ φ) : c₁ = c₂ :=
  DFunLike.ext c₁ c₂ h

end TorusCurrent
end MeasureTheory
end
end
