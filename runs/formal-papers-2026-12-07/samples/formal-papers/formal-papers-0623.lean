public section

open Filter Set Topology

open scoped OnePoint RealInnerProductSpace

namespace Papers.arxiv_1008_4254

section UnitInversionExample

@[simp, grind =]
theorem onePointUnitInversion_symm (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] :
    (onePointUnitInversion E).symm = onePointUnitInversion E := rfl

end UnitInversionExample
end Papers.arxiv_1008_4254
end
