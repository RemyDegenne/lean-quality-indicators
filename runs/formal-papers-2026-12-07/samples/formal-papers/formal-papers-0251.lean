public section

open scoped Matrix ComplexConjugate

open PaperLib

namespace Papers.arxiv_2103_11105

theorem isUnitModulusDiag_risPhaseMatrix {M : ℕ} (φ : Fin M → ℝ) :
    IsUnitModulusDiag (risPhaseMatrix φ) :=
  InformationTheory.isUnimodularDiag_phaseShiftDiag φ

end Papers.arxiv_2103_11105
end
