public section

open AlgebraicGeometry Filter

open PaperLib.AlgebraicGeometry.LineBundleClass
  (FiniteCohomology HasBoundedSectionGrowth IsBig cohomologyFinrank cohomologyFinrank_mk
    ennrealVolume ennrealVolume_def finiteCohomology_mk hasBoundedSectionGrowth_iff
    isBig_iff_volume_pos projTwistingClass projTwistingClass_def projTwistingClass_pow volume
    volume_def volume_nonneg)

open scoped ENNReal NNReal Topology

universe u

namespace AlgebraicGeometry

open TauCeti.AlgebraicGeometry

section StandardAxiomsWitnesses

theorem tendsto_partialSumVolumeRatio_one_spec_self (k : Type u) [Field k] :
    Tendsto ((1 : LineBundleClass (Spec (.of k))).partialSumVolumeRatio k 0) atTop (𝓝 1) :=
  LineBundleClass.tendsto_partialSumVolumeRatio_of_tendsto_volumeRatio
    (tendsto_volumeRatio_one_spec_self k)

end StandardAxiomsWitnesses
end AlgebraicGeometry
end
