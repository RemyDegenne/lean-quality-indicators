public section

namespace Papers.arxiv_2301_08308

open ContinuousMap

section ReductionAlgorithm

section ReductionProperties

variable {A B Ω : Type*} [CommSemiring A] [Semiring B] [Algebra A B]

theorem forestEquivalent_of_normalForm_reductionStep {Υ : Type*} (k h : Ω → C(ℝ, ℝ))
    (hk : ∀ (ω : Ω) (x : ℝ), k ω x ≠ 0) {F₀ F : DecoratedForest (MvPolynomial Υ C(ℝ, ℝ)) Ω}
    (hred : Relation.ReflTransGen
      (ReductionStep (fun ω ↦ separableTwist (k ω) (hk ω))) F₀ F)
    (hnf : ¬ ∃ F', ReductionStep (fun ω ↦ separableTwist (k ω) (hk ω)) F F') :
    (∀ T ∈ F, T.IsBranchless) ∧
      DecoratedForest.ForestEquivalent (fun ω ↦ separableKernel (k ω) (h ω)) F₀ F :=
  ⟨(not_exists_reductionStep_iff (fun ω ↦ separableTwist (k ω) (hk ω)) F).mp hnf,
    forestEquivalent_of_reflTransGen_reductionStep k h hk hred⟩

end ReductionProperties
end ReductionAlgorithm
end Papers.arxiv_2301_08308
end
