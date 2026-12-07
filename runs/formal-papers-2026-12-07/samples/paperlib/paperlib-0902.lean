public section

namespace ProbabilityTheory

open Filter MeasureTheory Set

open scoped ENNReal NNReal Topology

section BridgesAndLinear

variable {ι R : Type*} {Ω : ι → R → Type*} [∀ i r, MeasurableSpace (Ω i r)]
  {E : Type*} [SeminormedAddCommGroup E]

theorem IsUniformStochasticBigO.const_smul
    [NormedSpace ℝ E] {l : Filter ι} {ℛ : Set R} {P : ∀ i r, Measure (Ω i r)}
    {X : ∀ i r, Ω i r → E} {a : ι → R → ℝ}
    (c : ℝ) (h : IsUniformStochasticBigO l ℛ P X a) :
    IsUniformStochasticBigO l ℛ P (fun i r ω ↦ c • X i r ω) a := by
  by_cases hc : c = 0
  · subst hc
    exact isUniformStochasticBigO_of_norm_le P (C := 0)
      (Eventually.of_forall fun _ _ _ _ ↦ by simp)
  · exact h.of_norm_le_mul (norm_pos_iff.mpr hc)
      (Eventually.of_forall fun _ _ _ _ ↦ by rw [norm_smul])

end BridgesAndLinear
end ProbabilityTheory
end
