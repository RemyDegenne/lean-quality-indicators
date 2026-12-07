public section

noncomputable section

open scoped BigOperators ENNReal NNReal

open MeasureTheory ProbabilityTheory Finset

namespace InformationTheory

section TiltedDistribution

variable {X : Type*} [Fintype X]

@[simp]
theorem support_tiltedPMF (p q : PMF X) (hsupp : (commonSupport p q).Nonempty) (s : ℝ) :
    (tiltedPMF p q hsupp s).support = (commonSupport p q : Set X) := by
  ext x
  rw [PMF.mem_support_iff, Finset.mem_coe, ← tiltedPMF_apply_pos_iff p q hsupp s x]
  constructor
  · intro hne
    exact ENNReal.toReal_pos hne ((tiltedPMF p q hsupp s).apply_ne_top x)
  · intro hpos h0
    simp [h0] at hpos

end TiltedDistribution
end InformationTheory
end
end
