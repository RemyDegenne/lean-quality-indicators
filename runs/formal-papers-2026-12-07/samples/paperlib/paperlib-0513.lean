public section

open Filter Set Optimization

open scoped Topology

noncomputable section

namespace PaperLib.Optimization

section Witnesses

theorem not_isAmple_singleton_zero : ¬ IsAmple ({0} : Set ℝ) := by
  intro h
  have hmem : (0 : ℝ) ∈ closure (interior ({0} : Set ℝ)) := h (mem_singleton 0)
  rw [interior_singleton, closure_empty] at hmem
  exact hmem

end Witnesses
end PaperLib.Optimization
end
end
