@[expose] public section

namespace Papers.arxiv_2306_06428

universe u v w w₁ w₂ w₃

namespace AbelianExtension

section IsomorphismInvariance

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]

variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]

variable {N : L →ₗ[R] L} {opV : V →ₗ[R] V}

namespace Iso

variable {A₁ : AbelianExtension.{u, v, w, w₁} R L V N opV}

variable {A₂ : AbelianExtension.{u, v, w, w₂} R L V N opV}

@[simp] theorem mapSection_apply (iso : Iso A₁ A₂) (s₁ : A₁.Section) (x : L) :
    iso.mapSection s₁ x = iso.equiv (s₁ x) := rfl

end Iso
end IsomorphismInvariance
end AbelianExtension
end Papers.arxiv_2306_06428
end
