public section

namespace Papers.arxiv_2306_12644

open Set

open scoped BigOperators InnerProductSpace Matrix

section CarriersAndFeasibility

theorem isClosed_dispatchCVaRFeasibleSet (M : MarketSpec) (hnS : 0 < M.nS) (hnu : 0 ≤ M.nu)
    {epsInd : Fin M.nMG → ℝ} (heps : ∀ i : Fin M.nMG, epsInd i ∈ Set.Ioc (0 : ℝ) 1) :
    IsClosed (dispatchCVaRFeasibleSet M epsInd) := by
  let L : EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG) → (Fin M.nMG → Fin M.nT → ℝ) :=
    fun v i t ↦ v (.rup i t)
  have heq : dispatchCVaRFeasibleSet M epsInd =
      dispatchFeasibleSet M ∩
        L ⁻¹' {rup : Fin M.nMG → Fin M.nT → ℝ |
          ∃ c : CVaRAux M.nMG M.nS, IsCVaRRepaired M rup epsInd c} := by
    ext v; rfl
  have hL : Continuous L := continuous_pi fun i ↦ continuous_pi fun t ↦
    PiLp.continuous_apply 2 (fun _ : DispatchVar M.nT M.nK M.nMG ↦ ℝ) (.rup i t)
  rw [heq]
  exact (isClosed_dispatchFeasibleSet M).inter
    ((isClosed_setOf_exists_isCVaRRepaired M hnS hnu heps).preimage hL)

end CarriersAndFeasibility
end Papers.arxiv_2306_12644
end
