public section

noncomputable section

namespace PaperLib.Analysis.PDE.PrimitiveEquations

open Filter MeasureTheory Metric Set Topology TauCeti TauCeti.PDE

open scoped ComplexConjugate ContDiff Distributions ENNReal RealInnerProductSpace

section PeriodicIBP

theorem setIntegral_periodicBox_ibp_real {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hh : 0 < h) {f e : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : MemPeriodicDomainHk L₁ L₂ h 1 f) (hf_per : IsAeBoxPeriodicOnExt L₁ L₂ h f)
    (he_smooth : ContDiff ℝ ∞ e) (he_per : IsBoxPeriodic L₁ L₂ h e) (j : Fin 3) :
    ∫ x in periodicBox L₁ L₂ h, lineDeriv ℝ e x (EuclideanSpace.single j 1) * f x =
      -∫ x in periodicBox L₁ L₂ h, e x * weakPartialDeriv (periodicBox L₁ L₂ h) j f x := by
  let df := weakPartialDeriv (extPeriodicBox L₁ L₂ h) j f
  have hL_pos : ∀ i : Fin 3, 0 < perBoxPeriod L₁ L₂ h i := perBoxPeriod_pos hL₁ hL₂ hh
  have hvol_ext : IsFiniteMeasure (volume.restrict (extPeriodicBox L₁ L₂ h)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_extPeriodicBox_lt_top L₁ L₂ h⟩
  have hf_int : IntegrableOn f (extPeriodicBox L₁ L₂ h) volume :=
    ((memDomainHk_zero_iff_memLp (isOpen_extPeriodicBox L₁ L₂ h)).mp
      (hf.2.mono zero_le_one)).integrable one_le_two
  have hdf_int : IntegrableOn df (extPeriodicBox L₁ L₂ h) volume :=
    ((memDomainHk_zero_iff_memLp (isOpen_extPeriodicBox L₁ L₂ h)).mp
      (hf.2.weakPartialDeriv_mem j)).integrable one_le_two
  have hwd := perHasWeakLineDerivOn_weakPartialDeriv (isOpen_extPeriodicBox L₁ L₂ h) hf.2 j
  have hdf_per := isAeBoxPeriodicOnExt_weakPartialDeriv_ext hf hf_per j
  have hwd_ext := hasWeakLineDerivOn_vertExt hh hwd hf_int hdf_int hf_per hdf_per
  have hibp := PaperLib.Analysis.Fourier.setIntegral_openPeriodicBox_ibp hL_pos hwd_ext
    (integrableOn_vertExt hh hf_int) (integrableOn_vertExt hh hdf_int)
    (isAeBoxPeriodicOnExt_vertExt hh hf_per) he_smooth
    (isPeriodicOnBox_of_isBoxPeriodic he_per)
  rw [← periodicBox_eq_openPeriodicBox L₁ L₂ h] at hibp
  have hlhs : ∫ x in periodicBox L₁ L₂ h, lineDeriv ℝ e x (EuclideanSpace.single j 1) * f x =
      ∫ x in periodicBox L₁ L₂ h,
        lineDeriv ℝ e x (EuclideanSpace.single j 1) * vertExt h f x :=
    setIntegral_congr_fun (isOpen_periodicBox L₁ L₂ h).measurableSet fun x hx ↦ by
      rw [mem_periodicBox] at hx
      simp [vertExt, not_le.mpr hx.2.1, hx.2.2]
  have hrhs : ∫ x in periodicBox L₁ L₂ h, e x * vertExt h df x =
      ∫ x in periodicBox L₁ L₂ h, e x * weakPartialDeriv (periodicBox L₁ L₂ h) j f x := by
    have h1 : ∫ x in periodicBox L₁ L₂ h, e x * vertExt h df x =
        ∫ x in periodicBox L₁ L₂ h, e x * df x :=
      setIntegral_congr_fun (isOpen_periodicBox L₁ L₂ h).measurableSet fun x hx ↦ by
        rw [mem_periodicBox] at hx
        simp [vertExt, not_le.mpr hx.2.1, hx.2.2]
    rw [h1]
    exact integral_congr_ae
      ((weakPartialDeriv_periodicBox_ae_eq_ext hf j).symm.mono fun x hx ↦ congrArg (e x * ·) hx)
  rw [hlhs, hibp, hrhs]

end PeriodicIBP
end PaperLib.Analysis.PDE.PrimitiveEquations
end
end
