public section

open Filter Set

open scoped Topology

namespace PaperLib.Analysis.TimeScale

theorem negJumpSet_swap (T : TimeScale) (p : ℝ → ℝ) (t s : ℝ) :
    T.negJumpSet p t s = T.negJumpSet p s t := by
  simp only [negJumpSet_def, min_comm, max_comm]

end PaperLib.Analysis.TimeScale
end
