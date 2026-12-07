public section

namespace Papers.arxiv_2306_10187

open Filter MeasureTheory ProbabilityTheory Set

open scoped ENNReal BigOperators Topology ProbabilityTheory

theorem ssqLindleyKernel_def (μa μs : Measure ℝ) :
    ssqLindleyKernel μa μs =
      (Kernel.id ×ₖ Kernel.const ℝ (μa.prod μs)).map
        (fun x : ℝ × (ℝ × ℝ) ↦ ssqNext x.1 x.2.1 x.2.2) := by
  unfold ssqLindleyKernel; rfl

end Papers.arxiv_2306_10187
end
