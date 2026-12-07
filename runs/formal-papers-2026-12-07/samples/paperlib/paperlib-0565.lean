@[expose] public section

open scoped commutatorElement

namespace FreeGroup

section GerstenTransvections

@[simp, grind =] lemma rhoTransvection_symm_of_ne {n : ℕ} {i j k : Fin n} (hij : i ≠ j)
    (hki : k ≠ i) : (rhoTransvection hij).1.symm (of k) = of k := by
  change ((rhoTransvection hij)⁻¹).1 (of k) = _
  rw [Subgroup.coe_inv, coe_rhoTransvection]; simp [hki]

end GerstenTransvections
end FreeGroup
end
