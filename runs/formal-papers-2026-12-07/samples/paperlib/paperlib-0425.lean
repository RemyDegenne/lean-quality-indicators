public section

universe u v w

open CategoryTheory Limits Opposite Condensed

open PaperLib.Condensed.AbExactness Condensed.SolidStability

open scoped MonoidalCategory TensorProduct ZeroObject

namespace Condensed.NuclearLiquidSolid

noncomputable section

section SolidCompletedTensor

open OnePoint

section LightSolidWitnesses

open LightProfinite

theorem isSolid_unit : IsSolid (𝟙_ LightCondAb) :=
  isSolid_of_iso lightDiscreteIntIsoUnit isSolid_lightDiscreteInt

end LightSolidWitnesses
end SolidCompletedTensor
end
end Condensed.NuclearLiquidSolid
end
