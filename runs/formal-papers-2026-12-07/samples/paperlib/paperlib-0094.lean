public section

open scoped InnerProductSpace BigOperators Matrix

namespace PaperLib.ReducedOrder

section PodEnergy

theorem podCapturedEnergy_def {M : ℕ} (σ : Fin M → ℝ) (d : ℕ) :
    podCapturedEnergy σ d = ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.val < d), σ j := by rfl

end PodEnergy
end PaperLib.ReducedOrder
end
