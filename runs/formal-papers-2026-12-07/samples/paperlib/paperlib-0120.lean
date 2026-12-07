public section

open Filter Function Set Topology

universe u v

namespace TopologicalSpace

section OmegaLimitPointCompactSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem omegaLimitPointCompactSpace_congr (e : X ≃ₜ Y) :
    OmegaLimitPointCompactSpace X ↔ OmegaLimitPointCompactSpace Y :=
  ⟨fun _ ↦ OmegaLimitPointCompactSpace.of_surjective e.surjective e.continuous,
    fun _ ↦ OmegaLimitPointCompactSpace.of_surjective e.symm.surjective e.symm.continuous⟩

end OmegaLimitPointCompactSpace
end TopologicalSpace
end
