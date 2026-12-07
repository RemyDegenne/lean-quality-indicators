public section

noncomputable section

open Complex Filter Metric Polynomial Set

open scoped Matrix Topology InnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2509_10688

theorem isEntrywiseAnalytic_def {m n : Type*} (M : ℝ → Matrix m n ℂ) :
    IsEntrywiseAnalytic M ↔ ∀ i j, AnalyticOnNhd ℝ (fun t ↦ M t i j) Set.univ :=
  Iff.rfl

end Papers.arxiv_2509_10688
end
end
