public section

open MultipleZeta

namespace PaperLib.MultipleZeta

open Filter Set TensorProduct

open scoped Topology

universe u

section Interface

@[megatheorem_corollary]
theorem motivicIterInt_negate (a₀ : LevelTwoLetter) (w : List LevelTwoLetter)
    (a₁ : LevelTwoLetter) :
    motivicIterInt a₀.negate (LevelTwoLetter.negateWord w) a₁.negate = motivicIterInt a₀ w a₁ :=
  isCanonical_motivicEulerSumRing.iterInt_negate a₀ w a₁

end Interface
end PaperLib.MultipleZeta
end
