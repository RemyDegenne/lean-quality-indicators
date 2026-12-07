public section

open Algebra AlgebraicGeometry CategoryTheory Limits Multiplicative

open scoped TensorProduct

open TauCeti.AlgebraicGeometry

namespace TauCeti.Toric

open PaperLib.Toric

section RegularSmoothness

theorem IsRegularCone.smooth_monoidAlgebra_dualSemigroup (R : Type*) [CommRing R]
    {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
    {σ : PointedCone ℝ V} (hi : IsIntegralLattice i) (hσ : IsRegularCone i σ) :
    Algebra.Smooth R (MonoidAlgebra R (Multiplicative (dualSemigroup hi σ))) := by
  obtain ⟨e⟩ := hσ.nonempty_dualSemigroup_addEquiv hi
  have : Finite (ToricRay σ) := ToricRay.finite_of_fg hσ.fg
  have _ := smooth_monoidAlgebra_finsupp_prod R (ToricRay σ)
    (Fin (Module.finrank ℤ N - Nat.card (ToricRay σ)))
  exact Algebra.Smooth.of_equiv (MonoidAlgebra.domCongr R R e.symm.toMultiplicative)

end RegularSmoothness
end TauCeti.Toric
end
