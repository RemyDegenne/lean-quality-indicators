@[expose] public section

namespace Papers.arxiv_2605_19871

open MeasureTheory ProbabilityTheory Finset

section PrefixMax

theorem le_prefixMax {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) {j i : Fin n}
    (hji : j < i) (ω : Ω) : X j ω ≤ prefixMax X i ω := by
  rw [prefixMax_def]
  have hj : j ∈ Finset.Iio i := Finset.mem_Iio.mpr hji
  revert hj
  induction (Finset.Iio i) using Finset.induction_on with
  | empty =>
    intro hj
    simp at hj
  | insert a s ha ih =>
    intro hj
    rw [Finset.fold_insert ha]
    rcases Finset.mem_insert.mp hj with rfl | hjs
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih hjs)

end PrefixMax
end Papers.arxiv_2605_19871
end
