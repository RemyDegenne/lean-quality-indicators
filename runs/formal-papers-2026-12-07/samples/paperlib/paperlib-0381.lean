public section

open Filter MeasureTheory Set Topology

open scoped ContDiff Nat

namespace MeasureTheory

section ExponentialMixture

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem iteratedDeriv_integral_exp_neg_mul_weight
    {a b : ℝ} {n : ℕ} (rate weight : α → ℝ)
    (hrate_meas : AEStronglyMeasurable rate μ) (hweight_meas : AEStronglyMeasurable weight μ)
    (hrate_nonneg : ∀ᵐ x ∂μ, 0 ≤ rate x)
    (hint : Integrable (fun x ↦ ‖weight x‖ * (1 + |rate x|) ^ n * Real.exp (-a * rate x)) μ)
    {k : ℕ} (hk : k ≤ n) {s : ℝ} (hs : s ∈ Set.Ioo a b) :
    iteratedDeriv k (fun u ↦ ∫ x, Real.exp (-u * rate x) * weight x ∂μ) s =
      (-1 : ℝ) ^ k * ∫ x, rate x ^ k * Real.exp (-s * rate x) * weight x ∂μ := by
  let F : ℕ → ℝ → α → ℝ := fun m u x ↦ (-rate x) ^ m * Real.exp (-u * rate x) * weight x
  let bound : ℕ → α → ℝ := fun _ x ↦ ‖weight x‖ * (1 + |rate x|) ^ n * Real.exp (-a * rate x)
  have hdiff : ∀ m < n, ∀ᵐ x ∂μ, ∀ u ∈ Set.Ioo a b,
      HasDerivAt (fun v ↦ F m v x) (F (m + 1) u x) u :=
    fun m _ ↦ ae_of_all μ fun x u _ ↦
      (hasDerivAt_neg_pow_mul_exp (rate x) m u).mul_const (weight x)
  have hmeas : ∀ m ≤ n, ∀ u ∈ Set.Ioo a b, AEStronglyMeasurable (F m u) μ := by
    intro m _ u _
    have hexp : AEStronglyMeasurable (fun x ↦ Real.exp (-u * rate x)) μ :=
      Real.continuous_exp.comp_aestronglyMeasurable (hrate_meas.const_mul (-u))
    exact ((hrate_meas.neg.pow m).mul hexp).mul hweight_meas
  have hbd : ∀ m ≤ n, ∀ᵐ x ∂μ, ∀ u ∈ Set.Ioo a b, ‖F m u x‖ ≤ bound m x :=
    fun m hm ↦ hrate_nonneg.mono fun x hx u hu ↦ norm_neg_pow_mul_exp_mul_le hx hm hu
  have hmain := iteratedDeriv_integral_eq hdiff hmeas (fun _ _ ↦ hint) hbd hk hs
  have hzero : (fun u ↦ ∫ x, F 0 u x ∂μ) = fun u ↦ ∫ x, Real.exp (-u * rate x) * weight x ∂μ := by
    ext u
    simp [F]
  rw [hzero] at hmain
  rw [hmain, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all μ fun x ↦ ?_)
  dsimp [F]
  rw [neg_eq_neg_one_mul, mul_pow]
  ring

end ExponentialMixture
end MeasureTheory
end
