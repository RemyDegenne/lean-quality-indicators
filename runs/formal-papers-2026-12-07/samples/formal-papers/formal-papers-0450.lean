@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_17644

open Laplacian MeasureTheory PaperLib.Analysis.PDE Set

open scoped ContDiff InnerProductSpace Matrix Pointwise RealInnerProductSpace

section FluidParameters

variable {d : ℕ}

theorem hasDerivAt_phaseDensity (ρ₁ ρ₂ u : ℝ) : HasDerivAt (phaseDensity ρ₁ ρ₂) (ρ₁ - ρ₂) u :=
  hasDerivAt_linearInterp ρ₁ ρ₂ u

end FluidParameters
end Papers.arxiv_2306_17644
end
end
