public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set

open scoped ENNReal Topology

namespace Papers.arxiv_1808_07410

variable {α β θ x z : ℝ}

section IPLD

theorem ipldPDFReal_def (α β x : ℝ) : ipldPDFReal α β x =
    if 0 < α ∧ 0 < β ∧ 0 < x then
      (α * β ^ 2 / (1 + β)) * ((1 + x ^ α) / x ^ (2 * α + 1)) * Real.exp (-β / x ^ α)
    else 0 := by rfl

end IPLD
end Papers.arxiv_1808_07410
end
end
