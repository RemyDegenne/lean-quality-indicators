public section

noncomputable section

open scoped BigOperators ENNReal

open MeasureTheory ProbabilityTheory Set

namespace InformationTheory

section BaseTwoEntropy

variable {Ω α β γ : Type*}

theorem shannonEntropyRVTwo_le_logb_card [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (X : Ω → α) (P : Measure Ω) [IsProbabilityMeasure P] :
    shannonEntropyRVTwo X P ≤ Real.logb 2 (Fintype.card α) := by
  rw [shannonEntropyRVTwo_def, Real.logb]
  exact div_le_div_of_nonneg_right (shannonEntropyReal_le_log_card (P.map X))
    (Real.log_pos one_lt_two).le

end BaseTwoEntropy
end InformationTheory
end
end
