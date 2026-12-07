@[expose] public section

open MeasureTheory Set Filter Topology

open scoped ENNReal

namespace DyadicModel

theorem summable_geom_neg {lam r : ℝ} (hlam : 1 < lam) (hr : r < 0) :
    Summable (fun n : ℕ ↦ lam ^ (r * ((n + 1 : ℕ) : ℝ))) := by
  have hlam0 : 0 < lam := lt_trans zero_lt_one hlam
  have hq0 : 0 ≤ lam ^ r := Real.rpow_nonneg (le_of_lt hlam0) r
  have hq1 : lam ^ r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hlam hr
  have hg : Summable (fun n : ℕ ↦ (lam ^ r) ^ (n + 1)) :=
    (summable_geometric_of_lt_one hq0 hq1).comp_injective (add_left_injective 1)
  refine hg.congr fun n ↦ ?_
  rw [← Real.rpow_natCast (lam ^ r), ← Real.rpow_mul (le_of_lt hlam0)]

end DyadicModel
end
