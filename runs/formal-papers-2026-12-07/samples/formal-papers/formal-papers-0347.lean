namespace Papers.arxiv_2402_14517

public section

open scoped BigOperators

open MeasureTheory

@[simp]
lemma poissonDerivTorus_coe (ρ a : ℝ) :
    poissonDerivTorus ρ (a : AddCircle (2 * Real.pi)) = poissonDeriv ρ a := by
  exact (poissonDeriv_periodic ρ).lift_coe a

end
end Papers.arxiv_2402_14517
