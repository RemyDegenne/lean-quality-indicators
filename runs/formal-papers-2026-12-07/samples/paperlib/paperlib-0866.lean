public section

open CategoryTheory Filter Set Topology

universe u v w

namespace Flow

section IndexPair

variable {X : Type u} [TopologicalSpace X] (φ : Flow ℝ X)

theorem isPosInvariantIn_self (N : Set X) : φ.IsPosInvariantIn N N :=
  fun _ _ t ht h ↦ h t ⟨ht, le_rfl⟩

end IndexPair
end Flow
end
