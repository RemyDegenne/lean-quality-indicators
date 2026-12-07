public section

open scoped MatrixGroups

namespace Representation

section SpeiserCocycleTheorem

variable {k G V : Type*} (L : Type*) [Field k] [Group G] [Field L] [Algebra k L]
  [MulSemiringAction G L] [IsGaloisGroup G k L] [Finite G]
  [AddCommGroup V] [Module k V] [Module L V] [IsScalarTower k L V]

variable {L} in
theorem exists_aut_conj_symm_of_isTwistedSemilinearCocycle {ρ₀ : Representation k G V}
    [IsSemilinear L ρ₀] {c : G → (V ≃ₗ[L] V)} (hc : IsTwistedSemilinearCocycle L ρ₀ c) :
    ∃ C : V ≃ₗ[L] V, ∀ (g : G) (v : V), c g v = C (ρ₀ g (C.symm (ρ₀ g⁻¹ v))) := by
  obtain ⟨B, hB⟩ := exists_aut_conj_inv_of_isTwistedSemilinearCocycle hc
  exact ⟨B.symm, hB⟩

end SpeiserCocycleTheorem
end Representation
end
