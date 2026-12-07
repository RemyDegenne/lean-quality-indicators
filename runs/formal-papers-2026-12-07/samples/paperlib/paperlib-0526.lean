public section

namespace NumberTheory.BrunCombinatorial

open scoped BigOperators

open Finset Filter

theorem mobiusOddLowerSieveWeight_def :
    mobiusOddLowerSieveWeight = fun m d : ℕ ↦
      if d.primeFactors.card ≤ 2 * m + 1 then (ArithmeticFunction.moebius d : ℝ) else 0 := by rfl

end NumberTheory.BrunCombinatorial
end
