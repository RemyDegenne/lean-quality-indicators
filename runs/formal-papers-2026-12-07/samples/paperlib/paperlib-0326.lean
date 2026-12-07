public section

noncomputable section

namespace TauCeti.PDE

open Set Filter Topology MeasureTheory Asymptotics

open scoped Real

section BaeChoiKwonPotentials

theorem hasDerivAt_bckPotentialNeg (z : ℝ) :
    HasDerivAt bckPotentialNeg (-√(2 * maxwellBoltzmannU z)) z := by
  rw [show bckPotentialNeg = fun x ↦ -bckPotentialPos x from
    funext bckPotentialNeg_eq_neg_bckPotentialPos]
  exact (hasDerivAt_bckPotentialPos z).neg

end BaeChoiKwonPotentials
end TauCeti.PDE
end
end
