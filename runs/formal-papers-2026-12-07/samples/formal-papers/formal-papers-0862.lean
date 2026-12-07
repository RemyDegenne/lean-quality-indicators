@[expose] public section

open PseudoMVAlgebra UnitIntervalPseudoMV

universe u v w

namespace Papers.arxiv_2306_06114

section StrictSquareIdealsAndProp10_5

variable {M : Type u} [PseudoMVAlgebra M]

theorem isLeast_booleanIdeal_booleanPrimeNormalInf (hrep : IsRepresentablePseudoMV M) :
    IsLeast {I : PseudoMVIdeal M | IsBooleanIdeal I} (booleanPrimeNormalInf M) :=
  ⟨isBooleanIdeal_booleanPrimeNormalInf M, fun J hJ _ hx ↦ by
    have _ : J.IsNormalClass := ⟨hJ.1⟩
    exact mem_of_forall_primeNormal_ge hrep fun P hP hJP ↦
      (mem_booleanPrimeNormalInf.mp hx) P ⟨hP.1, hJ.of_le hJP hP.2⟩⟩

end StrictSquareIdealsAndProp10_5
end Papers.arxiv_2306_06114
end
