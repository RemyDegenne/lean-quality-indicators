public section

open scoped Kronecker Matrix

namespace Papers.arxiv_2403_05144

open ButcherTableau NumericalAnalysis.RungeKutta MultirateButcherTableau

open PaperLib.NumericalAnalysis.RungeKutta

section DGLocalTimescaleAndScaling

@[simp, grind =] theorem diffusiveSpectralScale_apply (dcoeff h : ℝ) :
    diffusiveSpectralScale dcoeff h = |dcoeff| / h ^ 2 := by rfl

end DGLocalTimescaleAndScaling
end Papers.arxiv_2403_05144
end
