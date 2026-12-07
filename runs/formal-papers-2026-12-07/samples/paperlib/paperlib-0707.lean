public section

namespace PaperLib.Dynamics

open _root_.Dynamics

section MetricSpaceAndCylinders

variable {A : Type*} [TopologicalSpace A]

variable [DiscreteTopology A] {T : A → A → Prop}

@[simp, grind =]
lemma dist_symmTwoSidedMarkovSpace_eq (x y : SymmTwoSidedMarkovSpace T) :
    dist x y = symmMarkovDist x y := by
  rfl

end MetricSpaceAndCylinders
end PaperLib.Dynamics
end
