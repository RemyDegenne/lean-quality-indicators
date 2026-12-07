public section

namespace Papers.arxiv_2209_12294

open scoped ENNReal Real

open MeasureTheory

scoped instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

theorem circleAngle_mem_Ioc (t : AddCircle (2 * Real.pi)) :
    circleAngle t ∈ Set.Ioc (-Real.pi) Real.pi := by
  have h := (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) t).2
  simpa only [circleAngle_def, show -Real.pi + 2 * Real.pi = Real.pi by ring] using h

end Papers.arxiv_2209_12294
end
