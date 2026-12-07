@[expose] public section

namespace Algebra

namespace AlgebraIdeal

section Hom

variable {F : Type*} {A : Type*} [CommSemiring F] [NonUnitalNonAssocRing A] [Module F A]

theorem comap_id (I : AlgebraIdeal F A) : I.comap (NonUnitalAlgHom.id F A) = I :=
  ext fun _ ↦ Iff.rfl

end Hom
end AlgebraIdeal
end Algebra
end
