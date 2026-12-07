public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2608_25169

theorem hasFDerivAt_lcccUpdate_of_zero_error {N : ℕ}
    {lcList : List (Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))}
    {ccList : List (Fin N × Fin N)}
    (hLC_ne : ∀ e ∈ lcList, (e.2 : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    {Xstar : EuclideanSpace ℝ (Fin (3 * N))} (hX_reg : Xstar ∈ lcccRegularSet lcList ccList)
    (hlc : ∀ e ∈ lcList, sysLCError e Xstar = 0)
    (hcc : ∀ e ∈ ccList, sysCCError e Xstar = 0) (q : ℝ) :
    HasFDerivAt (lcccUpdate lcList ccList q)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (3 * N))) -
        (1 - q) • (lcccMatrixM lcList ccList Xstar).toEuclideanLin.toContinuousLinearMap)
      Xstar := by
  rw [lcccUpdate_fun_eq]
  have h1 := hasFDerivAt_list_sum lcList (fun e Y ↦ sysLCError e Y • sysLCGradVec e Y)
    (fun e ↦ rankOneCLM (sysLCGradVec e Xstar) (sysLCGradVec e Xstar)) Xstar fun e he ↦
      hasFDerivAt_zero_err_smul_grad (hasGradientAt_sysLCError (hLC_ne e he) (hX_reg.1 e he))
        (hlc e he) (continuousAt_sysLCGradVec (hLC_ne e he) (hX_reg.1 e he))
  have h2 := hasFDerivAt_list_sum ccList (fun e Y ↦ sysCCError e Y • sysCCGradVec e Y)
    (fun e ↦ rankOneCLM (sysCCGradVec e Xstar) (sysCCGradVec e Xstar)) Xstar fun e he ↦
      hasFDerivAt_zero_err_smul_grad (hasGradientAt_sysCCError (hX_reg.2 e he))
        (hcc e he) (continuousAt_sysCCGradVec (hX_reg.2 e he))
  have htot := (hasFDerivAt_id Xstar).sub
    (((h1.const_smul (1 / 2 : ℝ)).add (h2.const_smul (1 / 4 : ℝ))).const_smul (1 - q))
  refine htot.congr_fderiv ?_
  ext v
  simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply, add_apply,
    LinearMap.coe_toContinuousLinearMap', toEuclideanLin_lcccMatrixM,
    list_sum_rankOneCLM_apply]

end Papers.arxiv_2608_25169
end
