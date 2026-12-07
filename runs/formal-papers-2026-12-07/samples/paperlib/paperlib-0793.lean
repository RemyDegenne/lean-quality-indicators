public section

open Filter Set Topology

open PaperLib.TopologicalSpace (ContinuousPseudometric)

open scoped Uniformity

universe u

namespace TopologicalSpace

section FamilyTopology

variable {E F ι : Type*}

theorem pseudometricFamilyTopology_le (d : ι → PseudoMetricSpace E) (i : ι) :
    pseudometricFamilyTopology d ≤ (d i).toUniformSpace.toTopologicalSpace :=
  iInf_le _ i

end FamilyTopology
end TopologicalSpace
end
