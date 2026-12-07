@[expose] public section

noncomputable section

open Finset Matrix

namespace Matrix

section ArrowheadResolvent

@[simp]
theorem arrowheadResolventNumer_zero_zero {R : Type*} [CommRing R] {n : ℕ}
    (γ : R) (v : Fin n → R) : arrowheadResolventNumer γ v 0 0 = γ ^ 2 := rfl

end ArrowheadResolvent
end Matrix
end
end
