public section

open CategoryTheory

namespace PaperLib.CategoryTheory

universe u

namespace StreetOmegaPlusCat

variable {C : Type*}

lemma PreservesStrictNonId.not_isNCell_comp_left {D : StreetOmegaPlusCat C} {n k : ℕ}
    (hD : PreservesStrictNonId D n) (hk : k ≤ n) {a b : C} (h : D.src k a = D.tgt k b)
    (ha : ¬ D.IsNCell n a) : ¬ D.IsNCell n (D.comp k a b h) := fun hc ↦ ha (hD hk h hc).1

end StreetOmegaPlusCat
end PaperLib.CategoryTheory
end
