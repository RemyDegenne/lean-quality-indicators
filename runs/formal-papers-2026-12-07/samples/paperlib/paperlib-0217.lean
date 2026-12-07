public section

open Bundle CategoryTheory CategoryTheory.Limits Function Set

open scoped Topology

namespace Bundle

namespace ContSection

section CoreBridge

variable {𝕜 B : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]

@[simp] theorem mapCoreHom_zero (A D : TauCeti.FiniteRankBundleCore 𝕜 B) :
    mapCoreHom (0 : A ⟶ D) = 0 := by
  ext s x; rw [mapCoreHom_apply, VectorBundleCore.CoordinateHom.fiberMap_zero]; rfl

end CoreBridge
end ContSection
end Bundle
end
