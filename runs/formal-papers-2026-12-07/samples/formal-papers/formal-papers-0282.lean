open Filter Finset Set Topology

open scoped Matrix InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2601_20697

public section

noncomputable section

section RestrictedProblem

variable {ι γ κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]

@[continuity, fun_prop]
theorem continuous_restrictedGroupLassoObj [Fintype κ] (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) (lam : ℝ)
    (I : Finset γ) :
    Continuous (restrictedGroupLassoObj G w A y lam I) := by
  have h1 : Continuous fun x ↦ (1 / lam) * dataFidelity (restrictedDataOp G A I) y x := by
    simp only [dataFidelity_def]
    fun_prop
  have h2 : Continuous fun x ↦ overlappingGroupNorm G w (coordProj (extCoordSupp G I) x) :=
    (continuous_overlappingGroupNorm G w).comp (coordProj (extCoordSupp G I)).continuous
  rw [show restrictedGroupLassoObj G w A y lam I =
      (fun x ↦ (1 / lam) * dataFidelity (restrictedDataOp G A I) y x) +
        (fun x ↦ overlappingGroupNorm G w (coordProj (extCoordSupp G I) x)) from
    funext fun x ↦ by rw [Pi.add_apply, restrictedGroupLassoObj_def]]
  exact h1.add h2

end RestrictedProblem
end
end
end Papers.arxiv_2601_20697
