@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2011_09465

section TypeIIErrorBound

variable {Xh Zh : Type*} [Fintype Xh] [Fintype Zh] {M : Type*} {Θ₁ Θ₂ : M → Type*}

lemma isProbDist_mdlPenalizedDnmlDist [Fintype M] [Nonempty M] [Nonempty Xh] [Nonempty Zh]
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂) (modelLen : M → ℝ) :
    ProbabilityTheory.IsProbDist (mdlPenalizedDnmlDist Lfull modelLen) :=
  ⟨mdlPenalizedDnmlDist_nonneg Lfull modelLen, sum_mdlPenalizedDnmlDist_eq_one Lfull modelLen⟩

end TypeIIErrorBound
end Papers.arxiv_2011_09465
end
