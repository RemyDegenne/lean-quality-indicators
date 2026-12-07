public section

namespace Papers.arxiv_2405_06388

open Matrix

open scoped Matrix.Norms.Frobenius InnerProductSpace

section TransverselyIsotropicModel

theorem posDef_transIsoComplianceVoigt_auxeticParams :
    (transIsoComplianceVoigt auxeticParams).PosDef :=
  posDef_transIsoComplianceVoigt_of_satisfiesStrictPaperConstraint
    hasPositiveModuli_auxeticParams satisfiesStrictPaperConstraint_auxeticParams

end TransverselyIsotropicModel
end Papers.arxiv_2405_06388
end
