public section

open Filter Finset Function MeasureTheory Set

open scoped Topology

namespace ProbabilityTheory

section DiscreteAgeReplacement

theorem tendsto_ageReplacementCost_atTop {S : ℕ → ℝ} (cP cF : ℝ)
    (hsum : Summable S) (hnn : ∀ n, 0 ≤ S n) (hS0 : 0 < S 0) :
    Tendsto (ageReplacementCost S cP cF) atTop (𝓝 (cF / ∑' n, S n)) := by
  have hS_zero : Tendsto S atTop (𝓝 0) := hsum.tendsto_atTop_zero
  have hnum : Tendsto (ageReplacementCostNum S cP cF) atTop (𝓝 cF) := by
    have h1 : Tendsto (fun n ↦ cP * S n) atTop (𝓝 (cP * 0)) := tendsto_const_nhds.mul hS_zero
    have h2 : Tendsto (fun n ↦ cF * (1 - S n)) atTop (𝓝 (cF * (1 - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub hS_zero)
    have h := h1.add h2
    have hfn : ageReplacementCostNum S cP cF = fun n ↦ cP * S n + cF * (1 - S n) :=
      funext (ageReplacementCostNum_def S cP cF)
    rw [hfn]
    simpa using h
  have hden : Tendsto (discreteTruncMean S) atTop (𝓝 (∑' n, S n)) := by
    have hfn : discreteTruncMean S = fun n ↦ ∑ i ∈ Finset.range n, S i :=
      funext (discreteTruncMean_def S)
    rw [hfn]
    exact hsum.hasSum.tendsto_sum_nat
  have htsum_pos : 0 < ∑' n, S n :=
    hS0.trans_le (hsum.le_tsum 0 fun n _ ↦ hnn n)
  have hdiv : ageReplacementCost S cP cF =
      fun n ↦ ageReplacementCostNum S cP cF n / discreteTruncMean S n :=
    funext (ageReplacementCost_def S cP cF)
  rw [hdiv]
  exact hnum.div hden htsum_pos.ne'

end DiscreteAgeReplacement
end ProbabilityTheory
end
