@[expose] public section

open MeasureTheory ProbabilityTheory Set

open scoped BigOperators NNReal

namespace InformationTheory

theorem pamNearestIndex_eq_zero_iff {M : ℕ} (hM : 2 ≤ M) (y : ℝ) :
    pamNearestIndex M (by omega) y = ⟨0, by omega⟩ ↔
      y ≤ pamPoint M ⟨0, by omega⟩ + pamSpacing M := by
  have hlt := (lt_pamNearestIndex_iff hM y (by omega : 0 < M - 1)).not
  simp only [not_lt] at hlt
  have hadd : pamPoint M ⟨0, by omega⟩ + pamSpacing M = pamThreshold M 0 :=
    pamPoint_add_pamSpacing M ⟨0, by omega⟩
  rw [Fin.ext_iff, hadd]
  exact (by omega : (pamNearestIndex M (by omega) y).1 = 0 ↔
    (pamNearestIndex M (by omega) y).1 ≤ 0).trans hlt

end InformationTheory
end
