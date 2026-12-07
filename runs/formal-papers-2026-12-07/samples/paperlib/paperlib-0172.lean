public section

namespace MvPolynomial

open scoped LinearAlgebra.Projectivization

open PaperLib.Projectivization (hyperplane hyperplane_mk)

section VanishingOrder

variable {K σ : Type*} [Field K]

theorem vanishingOrderSubspace_top_of_ne_zero [Fintype σ] {f : MvPolynomial σ K}
    (hf : f ≠ 0) : vanishingOrderSubspace (⊤ : Submodule K (σ → K)) f = 0 := by
  rw [← nonpos_iff_eq_zero]; by_contra! hpos
  have h1 : ((1 : ℕ) : ℕ∞) ≤ vanishingOrderSubspace (⊤ : Submodule K (σ → K)) f := by
    simpa using Order.one_le_iff_pos.mpr hpos
  rw [le_vanishingOrderSubspace_iff, subspaceVanishingIdeal_top, pow_one, Ideal.mem_bot] at h1
  exact hf h1

end VanishingOrder
end MvPolynomial
end
