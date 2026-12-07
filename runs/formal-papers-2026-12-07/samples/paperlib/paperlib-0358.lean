public section

open Filter MeasureTheory Set

open scoped Topology BigOperators

namespace Asymptotics

section ExponentialTailLocalization

theorem isLittleO_exp_mul_smul_setIntegral_rpow_neg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set ℝ} (hS : MeasurableSet S) {ϕ : ℝ → ℝ}
    (hϕ : AEMeasurable ϕ (volume.restrict S)) {g : ℝ → E} {ϕ₀ η σ₀ : ℝ} (hη : 0 < η)
    (hbound : ∀ x ∈ S, ϕ₀ + η ≤ ϕ x)
    (hint : IntegrableOn (fun x ↦ Real.exp (-σ₀ * ϕ x) • g x) S volume) (γ : ℝ) :
    (fun lam : ℝ ↦ Real.exp (lam * ϕ₀) • ∫ x in S, Real.exp (-lam * ϕ x) • g x) =o[atTop]
      (fun lam ↦ lam ^ (-γ)) := by
  let I₀ : ℝ := ∫ x in S, ‖Real.exp (-σ₀ * ϕ x) • g x‖
  have hbig : (fun lam : ℝ ↦ Real.exp (lam * ϕ₀) • ∫ x in S, Real.exp (-lam * ϕ x) • g x) =O[atTop]
      (fun lam ↦ Real.exp (-η * lam)) := by
    rw [isBigO_iff]
    refine ⟨Real.exp (σ₀ * (ϕ₀ + η)) * I₀, (eventually_ge_atTop σ₀).mono fun lam hlam ↦ ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (lam * ϕ₀) * ‖∫ x in S, Real.exp (-lam * ϕ x) • g x‖
        ≤ Real.exp (lam * ϕ₀) * (Real.exp (-(lam - σ₀) * (ϕ₀ + η)) * I₀) := by
          gcongr
          exact norm_setIntegral_exp_neg_mul_smul_le hS hϕ hbound hint hlam
      _ = Real.exp (σ₀ * (ϕ₀ + η)) * I₀ * Real.exp (-η * lam) := by
          have hexp : Real.exp (lam * ϕ₀) * Real.exp (-(lam - σ₀) * (ϕ₀ + η)) =
              Real.exp (σ₀ * (ϕ₀ + η)) * Real.exp (-η * lam) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc Real.exp (lam * ϕ₀) * (Real.exp (-(lam - σ₀) * (ϕ₀ + η)) * I₀)
              = (Real.exp (lam * ϕ₀) * Real.exp (-(lam - σ₀) * (ϕ₀ + η))) * I₀ := by ring
            _ = (Real.exp (σ₀ * (ϕ₀ + η)) * Real.exp (-η * lam)) * I₀ := by rw [hexp]
            _ = Real.exp (σ₀ * (ϕ₀ + η)) * I₀ * Real.exp (-η * lam) := by ring
  have hexp_o : (fun lam : ℝ ↦ Real.exp (-η * lam)) =o[atTop] (fun lam ↦ lam ^ (-γ)) := by
    have hcomp := (isLittleO_rpow_exp_atTop γ).comp_tendsto (tendsto_id.const_mul_atTop hη)
    refine isLittleO_of_tendsto'
      ((eventually_gt_atTop (0 : ℝ)).mono fun lam hlam h0 ↦
        absurd h0 (Real.rpow_pos_of_pos hlam _).ne') ?_
    have hlim := hcomp.tendsto_div_nhds_zero.const_mul (η ^ (-γ))
    rw [mul_zero] at hlim
    refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun lam hlam ↦ ?_)
    dsimp only [Function.comp_apply, id_eq]
    rw [Real.mul_rpow hη.le hlam.le, Real.rpow_neg hη.le, Real.rpow_neg hlam.le, neg_mul,
      Real.exp_neg]
    field_simp [(Real.rpow_pos_of_pos hη γ).ne', (Real.rpow_pos_of_pos hlam γ).ne',
      (Real.exp_pos (η * lam)).ne']
  exact hbig.trans_isLittleO hexp_o

end ExponentialTailLocalization
end Asymptotics
end
