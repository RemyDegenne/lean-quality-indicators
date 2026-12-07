public section

universe u v w

namespace Ring

section QuasiFrobeniusPairingDuality

variable {R : Type u} {M : Type v} {N : Type w} [Ring R] [IsQuasiFrobenius R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module Rᵐᵒᵖ N] {f : M → N → R}

theorem leftOrthogonal_inf (hf : IsNondegeneratePairing R f)
    (hM : IsFiniteLength R M) (hN : IsFiniteLength Rᵐᵒᵖ N) (B₁ B₂ : Submodule Rᵐᵒᵖ N) :
    leftOrthogonal hf.1 ((B₁ ⊓ B₂ : Submodule Rᵐᵒᵖ N) : Set N) =
      leftOrthogonal hf.1 (B₁ : Set N) ⊔ leftOrthogonal hf.1 (B₂ : Set N) :=
  (hf.orthogonalOrderIso hM hN).symm.map_sup
    (OrderDual.toDual B₁) (OrderDual.toDual B₂)

end QuasiFrobeniusPairingDuality
end Ring
end
