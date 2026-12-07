@[expose] public section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability

open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

namespace InformationTheory

theorem logb_eq_logb_mul_logb {a : ℝ} (ha_pos : 0 < a) (ha_ne : a ≠ 1) (b x : ℝ) :
    Real.logb b x = Real.logb b a * Real.logb a x :=
  (Real.mul_logb ha_pos.ne' ha_ne (by linarith)).symm

end InformationTheory
end
