@[expose] public section

open Filter MeasureTheory Metric Real Set

open scoped Interval Topology intervalIntegral

namespace Papers.arxiv_2012_15585

theorem qssSol_def (r : TargetCellRates) (y₀ : EuclideanSpace ℝ (Fin 2)) :
    qssSol r y₀ =
      let _ := Classical.propDecidable
      if hy₀ : y₀ ∈ qssStateSet then Classical.choose (existsUnique_qssSol r hy₀)
      else fun _ ↦ y₀ := rfl

end Papers.arxiv_2012_15585
end
