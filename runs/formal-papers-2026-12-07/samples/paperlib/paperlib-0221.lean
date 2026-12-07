public section

open Set Filter MeasureTheory

open scoped ENNReal symmDiff

namespace PaperLib.MeasureTheory

section WitnessesAndSharpness

theorem isEmpty_lowerDensity_zero (Ω : Type*) [MeasurableSpace Ω] [Nonempty Ω] :
    IsEmpty (LowerDensity (0 : Measure Ω)) := by
  refine ⟨fun θ ↦ ?_⟩
  obtain ⟨t⟩ := ‹Nonempty Ω›
  have hae : (∅ : Set Ω) =ᵐ[(0 : Measure Ω)] Set.univ := by simp
  have heq : θ ∅ = θ Set.univ :=
    θ.eq_of_ae_eq MeasurableSet.empty MeasurableSet.univ hae
  rw [θ.apply_empty, θ.apply_univ] at heq
  exact absurd (heq ▸ Set.mem_univ t) (Set.notMem_empty t)

end WitnessesAndSharpness
end PaperLib.MeasureTheory
end
