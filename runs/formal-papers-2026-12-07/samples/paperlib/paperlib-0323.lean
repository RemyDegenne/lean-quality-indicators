public section

noncomputable section

open Filter MeasureTheory Metric Set Topology

open scoped ENNReal InnerProductSpace NNReal

namespace Complex

section WienerSpace

theorem iteratedDeriv_wienerSeries_zero {a : ℕ → ℂ} (ha : Summable fun k ↦ ‖a k‖) (k : ℕ) :
    iteratedDeriv k (wienerSeries a) 0 = (k.factorial : ℂ) * a k := by
  have h := (hasFPowerSeriesOnBall_wienerSeries ha).factorial_smul 1 (n := k)
  simp only [FormalMultilinearSeries.apply_eq_prod_smul_coeff, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, nsmul_eq_mul, one_pow, one_mul,
    FormalMultilinearSeries.coeff_ofScalars, ← iteratedDeriv_eq_iteratedFDeriv] at h
  exact h.symm

end WienerSpace
end Complex
end
end
