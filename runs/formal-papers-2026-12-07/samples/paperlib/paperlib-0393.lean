public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability

open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

section Witnesses

theorem existsUnique_invariant_bulkQueueKernel_pure_one_poisson :
    let s : PMF ℕ := PMF.pure 1
    let y : PMF ℕ := (poissonMeasure (1 / 2 : ℝ≥0)).toPMF
    (bulkQueueKernel s y).IsIrreducible Measure.count ∧
      (∀ q : ℕ, (bulkQueueKernel s y).IsPositiveRecurrent q) ∧
      (∃! π : Measure ℕ, IsProbabilityMeasure π ∧ (bulkQueueKernel s y).Invariant π) ∧
      ∀ π : Measure ℕ, IsProbabilityMeasure π → (bulkQueueKernel s y).Invariant π →
        0 < π.real {0} ∧ Integrable (fun k : ℕ ↦ (k : ℝ)) π ∧
          Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) π := by
  intro s y
  have hy_meas : y.toMeasure = poissonMeasure (1 / 2 : ℝ≥0) := Measure.toPMF_toMeasure _
  have hsC : ∀ u > 1, s u = 0 := fun u hu ↦ by simp [s, PMF.pure_apply, Nat.ne_of_gt hu]
  have hy_pos : ∀ k : ℕ, 0 < y k := fun k ↦ by
    change 0 < poissonMeasure (1 / 2 : ℝ≥0) {k}
    rw [pos_iff_ne_zero, poissonMeasure_singleton_ne_zero_iff]; exact Or.inl (by norm_num)
  have hirr : (bulkQueueKernel s y).IsIrreducible Measure.count :=
    isIrreducible_bulkQueueKernel_of_pos ⟨1, by omega, by simp [s]⟩ hy_pos
  have hy_exp : Integrable (fun k : ℕ ↦ Real.exp (1 * (k : ℝ))) y.toMeasure := by
    rw [hy_meas]
    have hcont : Continuous (fun x : ℝ ↦ Real.exp (1 * x)) := by fun_prop
    exact (integrable_map_measure hcont.aestronglyMeasurable
      (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable).mp
      (integrable_exp_mul_id_map_cast_poissonMeasure (1 / 2 : ℝ≥0) 1)
  have hy3 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 3) y.toMeasure := by
    have hneg : Integrable (fun k : ℕ ↦ Real.exp ((-1 : ℝ) * (k : ℝ))) y.toMeasure := by
      refine (integrable_const (1 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable ?_
      filter_upwards with k
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
    simpa using integrable_pow_of_integrable_exp_mul (by norm_num : (1 : ℝ) ≠ 0) hy_exp hneg 3
  have hy2 := integrable_pow_le_of_integrable_pow (show 2 ≤ 3 by omega) hy3
  have hy1 : Integrable (fun k : ℕ ↦ (k : ℝ)) y.toMeasure := by
    simpa using integrable_pow_le_of_integrable_pow (show 1 ≤ 3 by omega) hy3
  have hmean : ∫ k, (k : ℝ) ∂y.toMeasure < ∫ u, (u : ℝ) ∂s.toMeasure := by
    have hmean_y : ∫ k, (k : ℝ) ∂y.toMeasure = 1 / 2 := by
      rw [hy_meas, integral_poissonMeasure]
      simpa [Nat.descFactorial_one, smul_eq_mul] using
        (hasSum_descFactorial_poissonMeasure (1 / 2 : ℝ≥0) 1).tsum_eq
    have hmean_s : ∫ u, (u : ℝ) ∂s.toMeasure = 1 := by simp [s, PMF.toMeasure_pure]
    rw [hmean_y, hmean_s]; norm_num
  refine ⟨hirr, isPositiveRecurrent_bulkQueueKernel hsC hy1 hmean,
    existsUnique_invariant_bulkQueueKernel hsC hy1 hmean, fun π hprob hinv ↦ ?_⟩
  have := hprob
  exact ⟨invariant_bulkQueueKernel_real_singleton_zero_pos hirr hinv,
    integrable_natCast_of_invariant_bulkQueueKernel hsC hy2 hmean hinv,
    integrable_natCast_sq_of_invariant_bulkQueueKernel hsC hy3 hmean hinv⟩

end Witnesses
end ProbabilityTheory
end
