@[expose] public section

namespace OpenPartialHomeo

section OppositePseudogroup

open Set InverseSemigroup

variable {X : Type*} [TopologicalSpace X]

@[grind =] theorem naturalLE_mulOpposite_iff_le {e f : (PaperLib.OpenPartialHomeo X)ᵐᵒᵖ} :
    NaturalLE e f ↔ e ≤ f :=
  (Pseudogroup.le_iff_eq_mul_star_self e f).symm

end OppositePseudogroup
end OpenPartialHomeo
end
