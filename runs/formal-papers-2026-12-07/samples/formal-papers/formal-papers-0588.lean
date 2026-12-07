public section

noncomputable section

namespace Papers.arxiv_2406_16126

open MeasureTheory PaperLib.MeasureTheory Real Set Filter Complex

open scoped ENNReal FourierTransform InnerProductSpace

section AuxiliaryMapAndTheorem1

theorem norm_auxSolMap_sub_le {d : ℕ} (a : ℝ) (G : Eucl d → ℝ)
    (hlt : eLpNorm (logSphereQuotient a G) ⊤ volume < ⊤)
    (F : ℝ → Eucl d → ℝ) {k l : ℝ} {h : Eucl d → ℝ}
    (hF : CaratheodoryLipschitzKernel d F k l h)
    (v₁ v₂ : Lp ℝ 2 (volume : Measure (Eucl d))) :
    ‖auxSolMap a G hlt F hF v₁ - auxSolMap a G hlt F hF v₂‖ ≤
      ((2 * Real.pi) ^ ((d : ℝ) / 2) * resonantQuotientNorm a G * l) * ‖v₁ - v₂‖ := by
  let u₁ := auxSolMap a G hlt F hF v₁
  let u₂ := auxSolMap a G hlt F hF v₂
  let φ₁ := nemytskiiL2 F hF v₁
  let φ₂ := nemytskiiL2 F hF v₂
  have hpi_nonneg : 0 ≤ (2 * Real.pi) ^ ((d : ℝ) / 2) := by positivity
  have hNa_nonneg : 0 ≤ resonantQuotientNorm a G := resonantQuotientNorm_nonneg a G
  have hnorm_u : ‖u₁ - u₂‖ = ‖Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp (u₁ - u₂))‖ := by
    rw [Lp.norm_bochnerPlancherelEquiv, norm_ofRealLp]
  have hnorm_φ : ‖φ₁ - φ₂‖ = ‖Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp (φ₁ - φ₂))‖ := by
    rw [Lp.norm_bochnerPlancherelEquiv, norm_ofRealLp]
  have hae_q : ∀ᵐ p : Eucl d ∂volume,
      ‖logSphereQuotient a G p‖ ≤ resonantQuotientNorm a G := by
    have hae_en : ∀ᵐ p : Eucl d ∂volume,
        ‖logSphereQuotient a G p‖ₑ ≤ eLpNorm (logSphereQuotient a G) ⊤ volume := by
      rw [eLpNorm_exponent_top]
      · exact ae_le_eLpNormEssSup
      · exact (MemLp.aestronglyMeasurable (memLp_iff.mpr hlt))
    filter_upwards [hae_en] with p hp
    rw [eLpNorm_logSphereQuotient_eq_ofReal hlt, ← ofReal_norm] at hp
    exact (ENNReal.ofReal_le_ofReal_iff hNa_nonneg).mp hp
  have hae_pt : ∀ᵐ p : Eucl d ∂volume,
      ‖(Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp (u₁ - u₂))) p‖ ≤
        ‖(((2 * Real.pi) ^ ((d : ℝ) / 2) * resonantQuotientNorm a G) •
          Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp (φ₁ - φ₂))) p‖ := by
    filter_upwards [Filter.EventuallyEq.of_eq
        (congrArg (fun f : Lp ℂ 2 (volume : Measure (Eucl d)) ↦ (f : Eucl d → ℂ))
          (by rw [ofRealLp_sub, map_sub] :
            Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp (u₁ - u₂)) =
            Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp u₁) -
            Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp u₂))),
      Lp.coeFn_sub
        (Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp u₁))
        (Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp u₂)),
      coeFn_bochnerPlancherelEquiv_auxSolMap a G hlt F hF v₁,
      coeFn_bochnerPlancherelEquiv_auxSolMap a G hlt F hF v₂,
      hae_q,
      Lp.coeFn_smul ((2 * Real.pi) ^ ((d : ℝ) / 2) * resonantQuotientNorm a G)
        (Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp (φ₁ - φ₂))),
      Filter.EventuallyEq.of_eq
        (congrArg (fun f : Lp ℂ 2 (volume : Measure (Eucl d)) ↦ (f : Eucl d → ℂ))
          (by rw [ofRealLp_sub, map_sub] :
            Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp (φ₁ - φ₂)) =
            Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp φ₁) -
            Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp φ₂))),
      Lp.coeFn_sub
        (Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp φ₁))
        (Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp φ₂))] with p h1 h2 h3 h4 hq h5 h6 h7
    rw [h1, h2, Pi.sub_apply, h3, h4, h5, Pi.smul_apply, h6, h7, Pi.sub_apply]
    have hdiff : (((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ) * logSphereQuotient a G p *
        Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp φ₁) p -
      (((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ) * logSphereQuotient a G p *
        Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp φ₂) p =
      (((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ) * logSphereQuotient a G p *
        (Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp φ₁) p -
          Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp φ₂) p) := by ring
    rw [hdiff, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpi_nonneg,
      norm_smul, Real.norm_of_nonneg (mul_nonneg hpi_nonneg hNa_nonneg)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hq hpi_nonneg) (norm_nonneg _)
  have heLp_le : eLpNorm (⇑(Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp (u₁ - u₂)))) 2 volume ≤
      eLpNorm (⇑(((2 * Real.pi) ^ ((d : ℝ) / 2) * resonantQuotientNorm a G) •
        Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp (φ₁ - φ₂)))) 2 volume :=
    eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hae_pt
  have hreal := ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) heLp_le
  rw [← Lp.norm_def, ← Lp.norm_def, norm_smul,
    Real.norm_of_nonneg (mul_nonneg hpi_nonneg hNa_nonneg), ← hnorm_u, ← hnorm_φ] at hreal
  calc ‖u₁ - u₂‖ ≤ ((2 * Real.pi) ^ ((d : ℝ) / 2) * resonantQuotientNorm a G) * ‖φ₁ - φ₂‖ := hreal
    _ ≤ ((2 * Real.pi) ^ ((d : ℝ) / 2) * resonantQuotientNorm a G) * (l * ‖v₁ - v₂‖) :=
        mul_le_mul_of_nonneg_left (norm_nemytskiiL2_sub_le F hF v₁ v₂)
          (mul_nonneg hpi_nonneg hNa_nonneg)
    _ = ((2 * Real.pi) ^ ((d : ℝ) / 2) * resonantQuotientNorm a G * l) * ‖v₁ - v₂‖ := by ring

end AuxiliaryMapAndTheorem1
end Papers.arxiv_2406_16126
end
end
