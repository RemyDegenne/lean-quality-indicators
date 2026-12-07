public section

universe u v

namespace PaperLib.Order

namespace Polarity

open OrderDual Set

section Separating

variable {O : Type u} {K : Type v} [Preorder O] [Preorder K]

theorem isSeparating_def (P : Polarity O K) :
    P.IsSeparating =
      ((∀ U V : O, P.iotaOpen U ≤ P.iotaOpen V → U ≤ V) ∧
        ∀ A B : K, P.iotaClosed A ≤ P.iotaClosed B → A ≤ B) := rfl

end Separating
end Polarity
end PaperLib.Order
end
