@[expose] public section

open Filter Set

open scoped Topology

namespace Real

theorem deriv_tanc_neg_of_neg {z : ℝ} (hz : z < 0) (hcos : cos z ≠ 0) : deriv tanc z < 0 := by
  rw [deriv_tanc_eq_two_mul_sub_sin hz.ne hcos]
  have hnum : 2 * z - sin (2 * z) < 0 := sub_neg.mpr (lt_sin (by linarith))
  have hz_ne : z ≠ 0 := hz.ne
  have hden : 0 < 2 * cos z ^ 2 * z ^ 2 := by positivity
  exact div_neg_of_neg_of_pos hnum hden

end Real
end
