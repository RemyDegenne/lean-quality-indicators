public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace PaperLib Dynamics

open scoped ENNReal NNReal Pointwise Topology InnerProductSpace

namespace PaperLib.Dynamics

section BohrShiftAndAction

variable {N : ℕ} {K : Type*} [AddCommGroup K]

namespace BohrAction

@[simp, grind =]
theorem toK_ofK (τ : (Fin N → ℤ) →+ K) (x : K) : (ofK τ x).toK = x := rfl

end BohrAction
end BohrShiftAndAction
end PaperLib.Dynamics
end
end
