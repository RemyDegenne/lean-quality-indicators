public section

namespace PaperLib.Matrix

open _root_.Matrix

section IntervalGradientPruning

theorem exists_isMinOn_abs_comp_add_Icc {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ s ∈ Set.Icc (-κ - t) (κ - t),
      IsMinOn (fun s' ↦ |g (t + s')|) (Set.Icc (-κ - t) (κ - t)) s := by
  have hne : (Set.Icc (-κ - t) (κ - t)).Nonempty :=
    ⟨-t, Set.mem_Icc.mpr ⟨by linarith, by linarith⟩⟩
  have hcont : Continuous (fun s' : ℝ ↦ |g (t + s')|) :=
    continuous_abs.comp (hg.comp (continuous_const.add continuous_id))
  exact isCompact_Icc.exists_isMinOn hne hcont.continuousOn

end IntervalGradientPruning
end PaperLib.Matrix
end
