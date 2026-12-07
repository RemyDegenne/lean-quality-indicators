public section

namespace Papers.arxiv_2401_13760

open Filter MeasureTheory ProbabilityTheory Set

open scoped ENNReal NNReal Topology unitInterval

lemma coe_clampUnitInterval_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    (clampUnitInterval θ : ℝ) = θ :=
  coe_clampUnitInterval_of_mem_Icc ⟨hθ.1.le, hθ.2.le⟩

end Papers.arxiv_2401_13760
end
