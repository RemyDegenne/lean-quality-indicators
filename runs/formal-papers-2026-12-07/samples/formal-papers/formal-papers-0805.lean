@[expose] public section

universe u w w₁ w₂ w₃

namespace Papers.arxiv_2607_20183

namespace PPML

open FirstOrder

section Valuations

variable {A : Type w₁} {B : Type w₂} {C : Type w₃}

@[simp, grind =] theorem valMap_valSnoc (f : A → B) (s : Valuation A) (a : A) :
    valMap f (valSnoc s a) = valSnoc (valMap f s) (f a) := Subtype.ext (by simp [valMap, valSnoc])

end Valuations
end PPML
end Papers.arxiv_2607_20183
end
