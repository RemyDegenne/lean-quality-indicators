public section

open Bornology Filter Function MeasureTheory Metric Set

open scoped Gradient InnerProductSpace NNReal Topology

namespace Papers.arxiv_2302_02280

section HamiltonianAndAdjoint

theorem hasDerivAt_amrHamiltonian_fst
    (c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar qBar a K : ℝ)
    (X : ℝ × ℝ) (h1 h2 : ℝ) (lam : ℝ × ℝ) :
    HasDerivAt
      (fun S ↦ amrHamiltonian c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar qBar a K
        (S, X.2) h1 h2 lam)
      (-(amrAdjointField c betaS betaR alphaBar Lambda gammaBar qBar a K X h1 h2 lam).1) X.1 := by
  have hc := (hasFDerivAt_amrHamiltonian_state c w1 w2 b1 b2 betaS betaR alphaBar Lambda gammaBar
    qBar a K X h1 h2 lam).comp_hasDerivAt X.1
      ((hasDerivAt_id X.1).prodMk (hasDerivAt_const X.1 X.2))
  simpa only [Function.comp_def, id_eq, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero, add_zero] using hc

end HamiltonianAndAdjoint
end Papers.arxiv_2302_02280
end
