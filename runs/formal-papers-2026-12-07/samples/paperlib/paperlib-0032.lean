@[expose] public section

open Filter Set

open scoped Topology

namespace Optimization

section QLinearMetric

theorem convergesQLinearlyTo_iff_exists_div_le {H : Type*} [NormedAddCommGroup H]
    {x : ℕ → H} {xStar : H} {r : ℝ} :
    ConvergesQLinearlyTo x xStar r ↔
      0 < r ∧ r < 1 ∧ ∃ N : ℕ, ∀ l ≥ N,
        (x l = xStar → x (l + 1) = xStar) ∧
        ‖x (l + 1) - xStar‖ / ‖x l - xStar‖ ≤ r := by
  rw [convergesQLinearlyTo_iff_dist_div_le, eventually_atTop]
  simp only [dist_eq_norm, norm_eq_zero, sub_eq_zero]

end QLinearMetric
end Optimization
end
