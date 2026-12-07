public section

universe v u

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory

open MonoidalCategory Limits

open scoped MonObj ComonObj ModObj ZeroObject

section SeparationWitnesses

theorem faithful_endTensorFunctor_ratProd_fgModuleCat :
    (ExactPairing.endTensorFunctor (FGModuleCat.of ℚ (ℚ × ℚ))
      ((FGModuleCat.of ℚ (ℚ × ℚ))ᘁ)).Faithful :=
  have : IsSplitEpi (ε_ (FGModuleCat.of ℚ (ℚ × ℚ)) ((FGModuleCat.of ℚ (ℚ × ℚ))ᘁ)) :=
    isSplitEpi_evaluation_ratProd_fgModuleCat
  ExactPairing.endTensorFunctor_faithful (FGModuleCat.of ℚ (ℚ × ℚ)) ((FGModuleCat.of ℚ (ℚ × ℚ))ᘁ)

end SeparationWitnesses
end PaperLib.CategoryTheory
end
