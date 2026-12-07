@[expose] public section

namespace Papers.arxiv_2406_07959

open Multiobjective

open PaperLib.Optimization.Multiobjective (epsilonConstraintSet epsilonConstraintSet_empty
  epsilonConstraintSet_congr_threshold epsilonConstraintSet_mono_of_forall_ne
  exists_isMinOn_epsilonConstraintSet_of_isCompact)

section ConstraintObjective

variable {X Ω W ι : Type*}

theorem maroConstraintInnerVal_ne_bot_of_isCompact [TopologicalSpace W] {Y : X → Ω → Set W}
    {f : X → Ω → W → ι → ℝ} {ε : ι → ℝ} {j : ι} {x : X} {u : Ω} (hY : IsCompact (Y x u))
    (hf : ContinuousOn (fun y ↦ f x u y j) (Y x u)) :
    maroConstraintInnerVal Y f ε j x u ≠ ⊥ := by
  obtain ⟨m, hm⟩ := (hY.image_of_continuousOn hf).bddBelow
  refine ne_bot_of_le_ne_bot (EReal.coe_ne_bot m) (le_maroConstraintInnerVal_iff.mpr fun y hy ↦ ?_)
  exact EReal.coe_le_coe_iff.mpr (hm ⟨y, hy.1, rfl⟩)

end ConstraintObjective
end Papers.arxiv_2406_07959
end
