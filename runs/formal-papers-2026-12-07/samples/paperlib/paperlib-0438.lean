@[expose] public section

open Filter Set Topology

namespace ProbabilityTheory

section ComplexInvMultiplier

open MeasureTheory

open scoped ENNReal TensorProduct

lemma hasComplexInvMultiplier_def {A : Type*} [CommRing A] [Algebra ℝ A]
    (L : A →ₗ[ℝ] ℝ) (b : A) :
    HasComplexInvMultiplier L b =
      (∃ c : ℕ → ℂ ⊗[ℝ] A,
        Tendsto (fun k ↦ L ((1 - (1 + b ^ 2) * complexTensorNormSq (c k)) ^ 2)) atTop (𝓝 0)) :=
  rfl

end ComplexInvMultiplier
end ProbabilityTheory
end
