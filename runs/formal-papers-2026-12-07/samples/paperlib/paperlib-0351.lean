@[expose] public section

noncomputable section

open Bornology Filter InnerProductSpace Laplacian Metric RealInnerProductSpace Set Topology

open scoped ContDiff

namespace TauCeti.PDE

section ThinAnnulusBarrier

theorem thinAnnulusOpen_def {ι : Type*} [Fintype ι]
    (z : EuclideanSpace ℝ ι) (r ρ : ℝ) :
    thinAnnulusOpen z r ρ =
      {w : EuclideanSpace ℝ ι | r < dist w z ∧ dist w z < Real.sqrt (r ^ 2 + ρ ^ 2)} := rfl

end ThinAnnulusBarrier
end TauCeti.PDE
end
end
