public section

noncomputable section

open Complex Filter Topology Set MeasureTheory

open scoped Interval

namespace Complex

theorem hasSum_extendedTrig_laurent_multiplePolylog {x : ℂ} (hx : ‖x‖ = 1) (hx1 : x ≠ 1)
    (n : ℤ) {s : ℂ} (hs0 : 0 < ‖s - n‖) (hs1 : ‖s - n‖ < 1) :
    HasSum (fun m : ℕ ↦ x ^ (-n) *
        ((-1 : ℂ) ^ (m + 1) * MultipleZeta.multiplePolylog [m + 2] x -
          MultipleZeta.multiplePolylog [m + 2] x⁻¹) * (s - n) ^ (m + 1))
      (extendedTrig s x - x ^ (-n) / (s - n) -
        x ^ (-n) * (-Complex.log (1 - x) + Complex.log (1 - x⁻¹))) := by
  obtain ⟨hxinv, hxinv1⟩ := inv_norm_and_ne_one hx hx1
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_extendedTrig_laurent hx hx1 n hs0 hs1)
  simp only [Finset.sum_range_one, pow_zero, one_mul, mul_one] at h
  rw [cyclotomicHurwitzZeta_one_eq_neg_log_one_sub hx.le hx1,
    cyclotomicHurwitzZeta_one_eq_neg_log_one_sub hxinv.le hxinv1, sub_neg_eq_add] at h
  refine h.congr_fun fun m ↦ ?_
  rw [cyclotomicHurwitzZeta_one_eq_multiplePolylog (Or.inl ⟨by omega, hx.le⟩),
    cyclotomicHurwitzZeta_one_eq_multiplePolylog (Or.inl ⟨by omega, hxinv.le⟩)]

end Complex
end
end
