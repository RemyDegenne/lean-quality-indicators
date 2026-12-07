public section

open scoped unitInterval Topology Topology.Homotopy

open Topology.Homotopy

namespace ZerothHomotopy

section TopologicalGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem topologicalMul_def (a b : ZerothHomotopy G) :
    topologicalMul a b =
      Quotient.map₂ (· * ·) (fun {_ _} (h₁ : Joined _ _) {_ _} (h₂ : Joined _ _) ↦ h₁.mul h₂) a b :=
  by rw [topologicalMul]

end TopologicalGroup
end ZerothHomotopy
end
