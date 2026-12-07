public section

open ArithmeticFunction Complex Filter Finset MeasureTheory Real Set Topology

open scoped Interval

namespace PaperLib.LSeries

theorem selbergRawPoly_def (N : ℕ) (t : ℝ) :
    selbergRawPoly N t =
      ∑ n ∈ Finset.Icc 2 N,
        ((1 / Real.pi) * ArithmeticFunction.vonMangoldt n /
          ((Real.log (n : ℝ)) ^ 2 * Real.sqrt (n : ℝ))) *
          Real.cos (t * Real.log (n : ℝ)) :=
  rfl

end PaperLib.LSeries
end
