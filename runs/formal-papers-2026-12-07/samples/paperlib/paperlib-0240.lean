public section

noncomputable section

open Finset Filter Function MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal Topology unitInterval

namespace SimpleGraph

open TauCeti.DenseGraphLimits

section FiniteInduced

variable {V W : Type*} [Fintype V] [Fintype W]

theorem indHomDensityFin_bot_eq_injHomDensity_top_compl (G : SimpleGraph W) :
    indHomDensityFin (⊥ : SimpleGraph V) G = injHomDensity (⊤ : SimpleGraph V) Gᶜ := by
  rw [← compl_top (α := SimpleGraph V), indHomDensityFin_compl_left, indHomDensityFin_top]

end FiniteInduced
end SimpleGraph
end
end
