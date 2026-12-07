public section

noncomputable section

open Filter MeasureTheory Polynomial Set

open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

local notation "γ^[" ι "]" => (Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0))

section MalliavinDerivative

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]

theorem HasIsonormalDeriv.const {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    [IsFiniteMeasure P] (c : ℝ) : HasIsonormalDeriv W P (Lp.const 2 P c) 0 :=
  (IsCylindricalObservable.const c).hasIsonormalDeriv

end MalliavinDerivative
end ProbabilityTheory
end
end
