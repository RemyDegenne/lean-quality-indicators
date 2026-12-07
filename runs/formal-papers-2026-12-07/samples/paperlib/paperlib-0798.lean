@[expose] public section

open Filter Function Set Topology

open scoped ENNReal NNReal

namespace MeasureTheory

section DefinitionsAndBasic

variable {E : Type*} [NormedAddCommGroup E]

@[simp]
theorem memSuperlevelFiniteOn_empty (f : ℝ → E) (μ : Measure ℝ := by volume_tac) :
    MemSuperlevelFiniteOn f ∅ μ :=
  ⟨by simp, 1, one_pos, by simp⟩

end DefinitionsAndBasic
end MeasureTheory
end
