public section

open Filter Set Optimization

open scoped Topology NNReal RealInnerProductSpace

namespace PaperLib.Optimization

section SmoothFBE

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem hasGradientAt_constrainedFBE_of_contDiff {ℓ : H → ℝ} (hℓ : ContDiff ℝ 2 ℓ) {U : Set H}
    (hne : U.Nonempty) (hclosed : IsClosed U) (hconv : Convex ℝ U) {γ : ℝ} (hγ : 0 < γ) (u : H) :
    HasGradientAt (constrainedFBE ℓ (gradient ℓ) U γ)
      ((ContinuousLinearMap.id ℝ H - γ • fderiv ℝ (gradient ℓ) u)
        (fixedPointResidual (gradient ℓ) U hne hclosed hconv γ u)) u := by
  have hdiff : ∀ x : H, HasFDerivAt ℓ (innerSL ℝ (gradient ℓ x)) x := fun x ↦
    (hasGradientAt_iff_hasFDerivAt.1
      (hℓ.differentiable (by norm_num) x).hasGradientAt).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ rfl)
  have hfun : constrainedFBE ℓ (gradient ℓ) U γ =
      fun z ↦ (VariationalAnalysis.forwardBackwardEnvelope ℓ
        (VariationalAnalysis.charIndicator U) γ z).toReal :=
    funext (constrainedFBE_eq_toReal_forwardBackwardEnvelope hdiff hne hclosed hconv hγ)
  rw [hfun]
  have hψ : VariationalAnalysis.IsProperPotential (VariationalAnalysis.charIndicator U) :=
    ⟨VariationalAnalysis.charIndicator_ne_bot U,
      let ⟨u₀, hu₀⟩ := hne; ⟨u₀, by simp [hu₀]⟩⟩
  have hlsc : LowerSemicontinuous (VariationalAnalysis.charIndicator U) :=
    VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.2 hclosed
  have hgrad := VariationalAnalysis.hasGradientAt_toReal_forwardBackwardEnvelope_of_convex
    (hℓ.contDiffAt (x := u)) hψ (convex_epigraph_charIndicator hconv) hlsc hγ
  have hprox := proximalOp_charIndicator_eq_hilbertProjection hne hclosed hconv hγ
    (u - γ • gradient ℓ u)
  rw [hprox] at hgrad
  have hvec : γ⁻¹ • ((ContinuousLinearMap.id ℝ H - γ • fderiv ℝ (gradient ℓ) u)
      (u - GameTheory.hilbertProjection U hne hclosed.isComplete hconv (u - γ • gradient ℓ u))) =
      (ContinuousLinearMap.id ℝ H - γ • fderiv ℝ (gradient ℓ) u)
        (fixedPointResidual (gradient ℓ) U hne hclosed hconv γ u) := by
    rw [fixedPointResidual_def, projGradStep_def, map_smul]
  exact hvec ▸ hgrad

end SmoothFBE
end PaperLib.Optimization
end
