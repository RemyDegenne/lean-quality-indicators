public section

namespace PaperLib.NumericalAnalysis.LinearAlgebra

open scoped Matrix InnerProductSpace Polynomial

section EnergyGeometry

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem spdEnergyNorm_eq_energyNorm (A : Matrix I I ℝ) (v : EuclideanSpace ℝ I) :
    spdEnergyNorm A v = A.energyNorm v := by rfl

end EnergyGeometry
end PaperLib.NumericalAnalysis.LinearAlgebra
end
