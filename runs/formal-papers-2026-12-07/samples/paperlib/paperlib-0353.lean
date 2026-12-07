@[expose] public section

open scoped Matrix InnerProductSpace RealInnerProductSpace

namespace Matrix

section WeightedFrobeniusDefs

variable {m n : Type*} [Fintype m] [Fintype n]

theorem weightedFrobeniusInner_def (Mx : Matrix m m ℝ) (My : Matrix n n ℝ) (Z W : Matrix m n ℝ) :
    weightedFrobeniusInner Mx My Z W = ∑ i : m, ∑ j : n, (Mx * Z * My) i j * W i j := rfl

end WeightedFrobeniusDefs
end Matrix
end
