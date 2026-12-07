public section

namespace LieAlgebra

namespace SymplecticHeisenbergLie

section Instances

variable {R : Type*} {n : ℕ} [CommRing R]

theorem sympForm_add_left (u₁ u₂ v : Fin (2 * n) → R) :
    sympForm (u₁ + u₂) v = sympForm u₁ v + sympForm u₂ v := by
  simp only [sympForm_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

end Instances
end SymplecticHeisenbergLie
end LieAlgebra
end
