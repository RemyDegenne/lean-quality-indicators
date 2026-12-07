@[expose] public section

section IrrelevantSaturation

namespace HomogeneousIdeal

variable {ι σ A : Type*} [CommSemiring A] [DecidableEq ι] [AddCommMonoid ι] [PartialOrder ι]
  [CanonicallyOrderedAdd ι] [IsCancelAdd ι] [SetLike σ A] [AddSubmonoidClass σ A]
  {𝒜 : ι → σ} [GradedRing 𝒜]

@[simp, grind =]
theorem irrelevantSaturation_idem [IsNoetherianRing A] (J : HomogeneousIdeal 𝒜) :
    J.irrelevantSaturation.irrelevantSaturation = J.irrelevantSaturation :=
  J.irrelevantSaturation_idem_of_fg (IsNoetherian.noetherian _)

end HomogeneousIdeal
end IrrelevantSaturation
end
