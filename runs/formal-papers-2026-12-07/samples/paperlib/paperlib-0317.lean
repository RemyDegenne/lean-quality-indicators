@[expose] public section

noncomputable section

open TauCeti.SetLike (Face)

universe u v

namespace AbstractSimplicialComplex

section General

variable {ι : Type u} {K : AbstractSimplicialComplex ι} {V : Set K.FacePair}

section Weights

variable [LinearOrder ι]

namespace StepTrajectory

variable {k : ℕ} {σ β : K.RealizationCell (k + 1)} {τ : K.RealizationCell k}

variable (R : Type v) [Ring R]

theorem commute_weight (P : K.StepTrajectory V σ τ) (r : R) : Commute (P.weight R) r := by
  rw [← P.intCast_intWeight R]; exact Int.cast_commute P.intWeight r

end StepTrajectory
end Weights
end General
end AbstractSimplicialComplex
end
end
