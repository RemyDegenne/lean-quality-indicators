public section

noncomputable section

open scoped InnerProductSpace RealInnerProductSpace

namespace OctonionHilbert

open NonAssocModule OctonionModule TauCeti TauCeti.CayleyDickson

scoped[OctonionHilbert] notation:max "⟪" u ", " v "⟫ₒ" => OctonionHilbert.OctInner.octInner u v

open scoped OctonionHilbert

section PreHilbertIdentities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [SMul DivisionOctonionReal H] [IsLeftAltModule DivisionOctonionReal H]
  [IsScalarTower ℝ DivisionOctonionReal H] [SMulCommClass ℝ DivisionOctonionReal H]
  [OctInner H] [IsOctPreHilbert H]

theorem octAssoc_neg_left (p : DivisionOctonionReal) (u v : H) :
    octAssoc (-p) u v = -octAssoc p u v := by simpa using octAssoc_smul_real_left (-1) p u v

end PreHilbertIdentities
end OctonionHilbert
end
end
