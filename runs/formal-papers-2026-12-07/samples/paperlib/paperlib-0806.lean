public section

noncomputable section

open Filter MeasureTheory Set

open scoped Topology Interval

namespace Real

theorem extendedIncompleteGamma_def (α x b β : ℝ) :
    extendedIncompleteGamma α x b β =
      ∫ t in Ioi (max x 0), t ^ (α - 1) * exp (-t - b * t ^ (-β)) := by
  rfl

end Real
end
end
