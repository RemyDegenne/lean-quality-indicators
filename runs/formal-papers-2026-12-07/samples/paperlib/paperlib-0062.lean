public section

namespace PaperLib.RingTheory.PrimeSpectrum

open AlgebraicGeometry (IsGroupWeightStable IsTorusWeightStable)

section WeightStabilityOrbit

theorem isInvariantSet_groupStableLocus {G H ΛG k : Type*} [Group G] [MulAction G H]
    [MulAction G ΛG] [Zero k] [LT k] (adm : H → Set ΛG) (w : H → ΛG → k)
    (hadm : ∀ (g : G) (h : H) (φ : ΛG), g • φ ∈ adm (g • h) ↔ φ ∈ adm h)
    (hw : ∀ (g : G) (h : H) (φ : ΛG), w (g • h) (g • φ) = w h φ) :
    MulAction.IsInvariantSet G {h : H | IsGroupWeightStable adm w h} :=
  fun g _ hh ↦ (isGroupWeightStable_smul_iff hadm hw g _).mpr hh

end WeightStabilityOrbit
end PaperLib.RingTheory.PrimeSpectrum
end
