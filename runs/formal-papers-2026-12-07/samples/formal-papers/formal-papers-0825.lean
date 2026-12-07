public section

namespace Papers.arxiv_2409_00406

open DualNumber TrivSqZeroExt Matrix

open scoped Matrix ContDiff

theorem grad4D_dualQRTInvariantJ1 (α₀ β₀ α₁ β₁ : ℂ) {q : Fin 4 → ℂ}
    (hq₀ : q 0 ≠ 0) (hq₁ : q 1 ≠ 0) :
    grad4D (dualQRTInvariantJ1 α₀ β₀ α₁ β₁) q =
      ![(2 * α₀ * (q 0)⁻¹ ^ 3 + 2 * β₀ * (q 0)⁻¹ ^ 3 * (q 1)⁻¹) * q 2 +
          β₀ * (q 0)⁻¹ ^ 2 * (q 1)⁻¹ ^ 2 * q 3 -
          α₁ * (q 0)⁻¹ ^ 2 - β₁ * (q 0)⁻¹ ^ 2 * (q 1)⁻¹,
        β₀ * (q 0)⁻¹ ^ 2 * (q 1)⁻¹ ^ 2 * q 2 +
          (2 * α₀ * (q 1)⁻¹ ^ 3 + 2 * β₀ * (q 0)⁻¹ * (q 1)⁻¹ ^ 3) * q 3 -
          α₁ * (q 1)⁻¹ ^ 2 - β₁ * (q 0)⁻¹ * (q 1)⁻¹ ^ 2,
        1 - α₀ / q 0 ^ 2 - β₀ / (q 0 ^ 2 * q 1),
        1 - α₀ / q 1 ^ 2 - β₀ / (q 0 * q 1 ^ 2)] := by
  have hp (k : Fin 4) := hasFDerivAt_proj4 k q
  have hi0 := hasFDerivAt_inv_comp (hp 0) hq₀
  have hi1 := hasFDerivAt_inv_comp (hp 1) hq₁
  have hsq0 := hasFDerivAt_sq_inv_proj 0 hq₀
  have hsq1 := hasFDerivAt_sq_inv_proj 1 hq₁
  have hip := hasFDerivAt_inv_comp ((hp 0).mul (hp 1)) (mul_ne_zero hq₀ hq₁)
  have hc2 := (((hasFDerivAt_const (𝕜 := ℂ) 1 q).sub (hsq0.const_mul α₀)).sub
    ((hsq0.mul hi1).const_mul β₀)).mul (hp 2)
  have hc3 := (((hasFDerivAt_const (𝕜 := ℂ) 1 q).sub (hsq1.const_mul α₀)).sub
    ((hi0.mul hsq1).const_mul β₀)).mul (hp 3)
  have hd : HasFDerivAt (dualQRTInvariantJ1 α₀ β₀ α₁ β₁) _ q :=
    (((hc2.add hc3).add ((hi0.add hi1).const_mul α₁)).add
      (hip.const_mul β₁)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by
        simp [dualQRTInvariantJ1_apply, div_eq_mul_inv, inv_pow]; ring)
  ext i
  rw [grad4D_apply, TauCeti.partialDeriv_apply, hd.fderiv]
  simp only [add_apply, sub_apply, smul_apply, zero_apply, Pi.mul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.sub_apply]
  fin_cases i <;> simp <;> field_simp [hq₀, hq₁] <;> ring

end Papers.arxiv_2409_00406
end
