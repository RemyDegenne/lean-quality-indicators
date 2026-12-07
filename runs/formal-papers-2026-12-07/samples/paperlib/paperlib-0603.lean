public section

namespace PaperLib.Topology.BitopologicalSpace

open _root_.Topology

section RegularCoverFamilies

variable {X : Type*} {b : BitopologicalSpace X} {𝒰 𝒱 : Set (Set X)}

@[grind =] lemma mem_omegaOpenCovers₁_iff :
    𝒰 ∈ b.omegaOpenCovers₁ ↔ (∀ U ∈ 𝒰, b.IsOpen₁ U) ∧ IsOmegaCover 𝒰 := by rfl

end RegularCoverFamilies
end PaperLib.Topology.BitopologicalSpace
end
