public section

open MeasureTheory ProbabilityTheory

open scoped PaperLib.AbstractSimplicialComplex.LinialMeshulam Finset

namespace PaperLib.AbstractSimplicialComplex.LinialMeshulam

section DensityInvariants

variable {α : Type*}

theorem densityRatio_def (d : ℕ) (S : PreAbstractSimplicialComplex α) :
    densityRatio d S = (S.faceCount 0 : ℚ) / (S.faceCount d : ℚ) := by rfl

end DensityInvariants
end PaperLib.AbstractSimplicialComplex.LinialMeshulam
end
