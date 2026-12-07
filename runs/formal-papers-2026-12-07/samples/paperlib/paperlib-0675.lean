public section

noncomputable section

open Bundle Filter MeasureTheory Module PaperLib Set

open scoped ContDiff Manifold InnerProductSpace Topology ENNReal SchwartzMap
  BesselPotentialSpace Real

namespace TauCeti

section SchwartzCutoffs

variable {m k : ℕ}

theorem norm_fiberRe_le (z : FormFiber m k) : ‖fiberRe m k z‖ ≤ ‖z‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg z)]
  intro s
  rw [fiberRe_apply, Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm (z s)).trans (PiLp.norm_apply_le z s)

end SchwartzCutoffs
end TauCeti
end
end
