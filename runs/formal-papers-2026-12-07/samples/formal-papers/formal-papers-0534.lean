public section

namespace Papers.arxiv_2604_00305

open TopologicalSpace Filter Set

open scoped Topology ENNReal

theorem finiteHorizonValueV_nonneg {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {α : E → ℝ} (hα_nn : ∀ x, 0 ≤ α x)
    (N_s : ℕ) (X : NonemptyCompacts E) :
    0 ≤ finiteHorizonValueV f hf U α N_s X := by
  rw [finiteHorizonValueV_def]
  exact Finset.sum_nonneg (fun k _ ↦ setStageCost_nonneg hα_nn (reachableCompacts f hf U X k))

end Papers.arxiv_2604_00305
end
