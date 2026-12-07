@[expose] public section

open Filter MeasureTheory Set

open scoped Topology

namespace Real

theorem tsum_cubicBinomial_sq_batir {z : ℝ} (hz : z ∈ Icc (-27 / 4 : ℝ) (27 / 4))
    (hz0 : z ≠ 0) :
    (∑' k : ℕ, z ^ (k + 1) / ((k + 1 : ℝ) ^ 2 * ((3 * (k + 1)).choose (k + 1) : ℝ))) =
      6 * arctan (√3 / (2 * batirPhi z - 1)) ^ 2 -
        1 / 2 * log ((batirPhi z ^ 3 + 1) / (batirPhi z + 1) ^ 3) ^ 2 :=
  (hasSum_cubicBinomial_sq_batir hz hz0).tsum_eq

end Real
end
