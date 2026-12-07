public section

open InformationTheory

namespace PaperLib.InformationTheory.SphereShaping

noncomputable section

open scoped BigOperators ENNReal NNReal

open MeasureTheory ProbabilityTheory

section EnsembleDispersion

theorem finsetVariance_le_sq_of_bounded {ι : Type*} {s : Finset ι} {p X : ι → ℝ} {a b : ℝ}
    (hp_nn : ∀ i ∈ s, 0 ≤ p i) (hp_sum : ∑ i ∈ s, p i = 1)
    (hX : ∀ i ∈ s, X i ∈ Set.Icc a b) :
    finsetVariance s p X ≤ ((b - a) / 2) ^ 2 := by
  rw [finsetVariance_def]
  simp_rw [← finsetExpectation_def]
  exact ProbabilityTheory.finset_variance_le_sq_of_bounded hp_nn hp_sum hX

end EnsembleDispersion
end
end PaperLib.InformationTheory.SphereShaping
end
