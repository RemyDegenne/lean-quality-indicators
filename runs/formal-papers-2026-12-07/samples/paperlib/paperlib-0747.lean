public section

open CategoryTheory MonoidalCategory

open scoped TensorProduct

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

section TildeInvertible

variable {R : CommRingCat.{u}}

namespace InvertibleSheaf

@[simp, grind =]
lemma tildeCongr_inv_hom {M N : Type u} [AddCommGroup M] [Module R M] [Module.Invertible R M]
    [AddCommGroup N] [Module R N] [Module.Invertible R N] (e : M ≃ₗ[R] N) :
    (tildeCongr e).inv.hom =
      (_root_.AlgebraicGeometry.tilde.functor R).map e.toModuleIso.inv := by rfl

end InvertibleSheaf
end TildeInvertible
end
end TauCeti.AlgebraicGeometry
end
