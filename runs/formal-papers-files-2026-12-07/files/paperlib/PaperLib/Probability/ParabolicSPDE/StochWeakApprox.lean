module

public import PaperLib.Probability.ParabolicSPDE.WeakTimeAvg
public import PaperLib.Probability.ParabolicSPDE.StochasticLimit

import PaperLib.Probability.ParabolicSPDE.BesselDuality
import PaperLib.Probability.SPDE.StochasticPairing

/-!
# Stochastic `L^p(ℓ²) → L²` Pairing Bounds and Weak Time-Averaging Approximation

Establishes the general time-dependent `L^p(ℓ²) → L²` space-time pairing bound, Bessel-duality
convolution and Gaussian tail bounds, almost-sure pathwise linearity of stopped cylindrical
Wiener integrals, and the uniform-in-`(R, M)` Term 1 comparison between the weak time-averaged
cylindrical Wiener integral and its stopped elementary approximation.

## Main declarations

* `ProbabilityTheory.lintegral_enorm_ell2_pair_sq_le`
* `ProbabilityTheory.integrable_exp_neg_mul_norm_sq`
* `ProbabilityTheory.tendsto_integral_gaussian_tail`
* `ProbabilityTheory.besselDualityKernel_conv_bounds`
* `ProbabilityTheory.boxSum_mul_integrable_and_eq`
* `ProbabilityTheory.enorm_sub_sq_five_le`
* `ProbabilityTheory.setIntegral_Ioc_eq_sum_weakTimeGrid`
* `ProbabilityTheory.term1_weakTimeAvg_sub_elem_le`
-/

@[expose] public section

open MeasureTheory Filter Finset Topology TauCeti PaperLib.Probability
open scoped NNReal ENNReal Real Convolution Laplacian

namespace ProbabilityTheory

/-! ### Section 1: `L^p(ℓ²) → L²` pairing bound, Bessel convolution, and box helpers -/

section PairingAndKernelHelpers

variable {d : ℕ} {Ω : Type*}

/-- **`L^p(ℓ²) → L²` space-time pairing bound**: for `p ≥ 2` and a time-dependent kernel
`K : ℝ≥0 → ℝ^d → ℝ` with uniform `L¹` bound `K₁` and `L^∞` bound `K₂` on `(0, T]`, the
`L²(P × (0, T]; ℓ²)` energy of `∫ y, H s ω k y * K s y` is controlled by the `L^p(ℓ²)` norm. -/
theorem lintegral_enorm_ell2_pair_sq_le [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℝ≥0} {p K₁ K₂ : ℝ} (hp : 2 ≤ p)
    {K : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hK_am : AEStronglyMeasurable (fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) => K q.1 q.2)
      ((nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)).prod volume))
    (hK_L1 : ∀ s ∈ Set.Ioc (0 : ℝ≥0) T,
      ∫⁻ y : EuclideanSpace ℝ (Fin d), ‖K s y‖ₑ ∂volume ≤ ENNReal.ofReal K₁)
    (hK_bdd : ∀ s ∈ Set.Ioc (0 : ℝ≥0) T, ∀ y : EuclideanSpace ℝ (Fin d),
      ‖K s y‖ₑ ≤ ENNReal.ofReal K₂)
    {H : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : ∀ k, AEStronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => H q.1 q.2.1 k q.2.2)
      (nnvolume.prod (P.prod volume))) :
    ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T,
      (∑' k : ℕ, ‖∫ y : EuclideanSpace ℝ (Fin d), H s ω k y * K s y‖ₑ ^ (2 : ℝ))
        ∂nnvolume ∂P ≤
      ENNReal.ofReal K₁ *
        (ENNReal.ofReal ((T : ℝ) * K₁) ^ (p / 2 - 1) * ENNReal.ofReal K₂ *
          ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : EuclideanSpace ℝ (Fin d),
            (∑' k : ℕ, ‖H s ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P) ^ (2 / p) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μT : Measure ℝ≥0 := nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)
  let μAll : Measure (Ω × ℝ≥0 × E) := P.prod (μT.prod volume)
  have hp0 : 0 < p := by linarith
  have hp2_ge1 : 1 ≤ p / 2 := by linarith
  have h2p_pos : 0 < 2 / p := by positivity
  have hqm : QuasiMeasurePreserving (fun q : Ω × ℝ≥0 × E => (q.2.1, (q.1, q.2.2)))
      μAll (nnvolume.prod (P.prod volume)) := by
    have hmp : MeasurePreserving (fun q : Ω × ℝ≥0 × E => (q.2.1, (q.1, q.2.2)))
        (P.prod (nnvolume.prod volume)) (nnvolume.prod (P.prod volume)) :=
      ((measurePreserving_prodAssoc (μa := nnvolume) (μb := P) (μc := volume)).comp
        ((Measure.measurePreserving_swap (μ := P) (ν := nnvolume)).prod
          (MeasurePreserving.id volume))).comp
        (measurePreserving_prodAssoc (μa := P) (μb := nnvolume) (μc := volume)).symm
    exact hmp.quasiMeasurePreserving.mono
      (Measure.prod_mono le_rfl
        (Measure.prod_mono Measure.restrict_le_self le_rfl)).absolutelyContinuous
      Measure.AbsolutelyContinuous.rfl
  have hH_all (k : ℕ) : AEStronglyMeasurable
      (fun q : Ω × ℝ≥0 × E => H q.2.1 q.1 k q.2.2) μAll :=
    (hH k).comp_quasiMeasurePreserving hqm
  let H' (k : ℕ) : Ω × ℝ≥0 × E → ℝ := (hH_all k).mk (fun q => H q.2.1 q.1 k q.2.2)
  have hH'_sm (k : ℕ) : StronglyMeasurable (H' k) := (hH_all k).stronglyMeasurable_mk
  have hH'_ae (k : ℕ) : (fun q : Ω × ℝ≥0 × E => H q.2.1 q.1 k q.2.2) =ᵐ[μAll] H' k :=
    (hH_all k).ae_eq_mk
  let K' : ℝ≥0 × E → ℝ := hK_am.mk (fun q => K q.1 q.2)
  have hK'_sm : StronglyMeasurable K' := hK_am.stronglyMeasurable_mk
  have hK'_ae : (fun q : ℝ≥0 × E => K q.1 q.2) =ᵐ[μT.prod volume] K' := hK_am.ae_eq_mk
  have hK'_ae_s : ∀ᵐ s ∂μT, ∀ᵐ y : E ∂volume, K s y = K' (s, y) :=
    Measure.ae_ae_of_ae_prod hK'_ae
  have hH'_ae_all : ∀ᵐ ω ∂P, ∀ᵐ s ∂μT, ∀ᵐ y : E ∂volume,
      ∀ k : ℕ, H s ω k y = H' k (ω, s, y) := by
    have h1 : ∀ᵐ q ∂μAll, ∀ k : ℕ, H q.2.1 q.1 k q.2.2 = H' k q := ae_all_iff.mpr hH'_ae
    exact (Measure.ae_ae_of_ae_prod h1).mono fun ω hω => Measure.ae_ae_of_ae_prod hω
  have hstep1 : ∀ᵐ ω ∂P, ∀ᵐ s ∂μT,
      (∑' k : ℕ, ‖∫ y : E, H s ω k y * K s y‖ₑ ^ (2 : ℝ)) ≤
        ENNReal.ofReal K₁ *
          ∫⁻ y : E, ‖K' (s, y)‖ₑ * ∑' k : ℕ, ‖H' k (ω, s, y)‖ₑ ^ (2 : ℝ) ∂volume := by
    filter_upwards [hH'_ae_all] with ω hω
    filter_upwards [hω, hK'_ae_s, ae_restrict_mem measurableSet_Ioc] with s hs hKs hs_mem
    have hK'_L1s : ∫⁻ y : E, ‖K' (s, y)‖ₑ ∂volume ≤ ENNReal.ofReal K₁ :=
      (lintegral_congr_ae (hKs.mono fun y hy => by rw [hy])).symm.trans_le (hK_L1 s hs_mem)
    have hK'm : Measurable (fun y : E => ‖K' (s, y)‖ₑ) :=
      (hK'_sm.measurable.comp (measurable_const.prodMk measurable_id)).eNorm
    have hterm (k : ℕ) :
        ‖∫ y : E, H s ω k y * K s y‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal K₁ * ∫⁻ y : E, ‖K' (s, y)‖ₑ * ‖H' k (ω, s, y)‖ₑ ^ (2 : ℝ) ∂volume := by
      have heq : ∫ y : E, H s ω k y * K s y = ∫ y : E, H' k (ω, s, y) * K' (s, y) := by
        refine integral_congr_ae ?_
        filter_upwards [hs, hKs] with y hy hKy
        rw [hy k, hKy]
      rw [heq]
      have h1 : ‖∫ y : E, H' k (ω, s, y) * K' (s, y)‖ₑ ≤
          ∫⁻ y : E, ‖K' (s, y)‖ₑ * ‖H' k (ω, s, y)‖ₑ ∂volume := by
        refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun y => ?_)
        rw [eNorm_mul, mul_comm]
      have hHm : Measurable (fun y : E => ‖H' k (ω, s, y)‖ₑ) :=
        ((hH'_sm k).measurable.comp
          (measurable_const.prodMk (measurable_const.prodMk measurable_id))).eNorm
      calc ‖∫ y : E, H' k (ω, s, y) * K' (s, y)‖ₑ ^ (2 : ℝ)
          ≤ (∫⁻ y : E, ‖K' (s, y)‖ₑ * ‖H' k (ω, s, y)‖ₑ ∂volume) ^ (2 : ℝ) :=
            ENNReal.rpow_le_rpow h1 zero_le_two
        _ ≤ ENNReal.ofReal K₁ ^ ((2 : ℝ) - 1) *
              ∫⁻ y : E, ‖K' (s, y)‖ₑ * ‖H' k (ω, s, y)‖ₑ ^ (2 : ℝ) ∂volume :=
            lintegral_mul_rpow_le₁ one_le_two hK'm.aemeasurable hHm.aemeasurable hK'_L1s
        _ = ENNReal.ofReal K₁ *
              ∫⁻ y : E, ‖K' (s, y)‖ₑ * ‖H' k (ω, s, y)‖ₑ ^ (2 : ℝ) ∂volume := by
            rw [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one]
    have hmk (k : ℕ) :
        AEMeasurable (fun y : E => ‖K' (s, y)‖ₑ * ‖H' k (ω, s, y)‖ₑ ^ (2 : ℝ)) volume :=
      (hK'm.mul (((hH'_sm k).measurable.comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))).eNorm.pow_const
          (2 : ℝ))).aemeasurable
    calc ∑' k : ℕ, ‖∫ y : E, H s ω k y * K s y‖ₑ ^ (2 : ℝ)
        ≤ ∑' k : ℕ, ENNReal.ofReal K₁ *
            ∫⁻ y : E, ‖K' (s, y)‖ₑ * ‖H' k (ω, s, y)‖ₑ ^ (2 : ℝ) ∂volume := tsum_le_tsum hterm
      _ = ENNReal.ofReal K₁ *
            ∑' k : ℕ, ∫⁻ y : E, ‖K' (s, y)‖ₑ * ‖H' k (ω, s, y)‖ₑ ^ (2 : ℝ) ∂volume :=
          ENNReal.tsum_mul_left
      _ = ENNReal.ofReal K₁ *
            ∫⁻ y : E, ∑' k : ℕ, ‖K' (s, y)‖ₑ * ‖H' k (ω, s, y)‖ₑ ^ (2 : ℝ) ∂volume := by
          congr 1; exact (lintegral_tsum hmk).symm
      _ = ENNReal.ofReal K₁ *
            ∫⁻ y : E, ‖K' (s, y)‖ₑ * ∑' k : ℕ, ‖H' k (ω, s, y)‖ₑ ^ (2 : ℝ) ∂volume := by
          congr 1; exact lintegral_congr fun y => ENNReal.tsum_mul_left
  let S' (q : Ω × ℝ≥0 × E) : ℝ≥0∞ := ∑' k : ℕ, ‖H' k q‖ₑ ^ (2 : ℝ)
  have hS'_m : Measurable S' := Measurable.tsum fun k => (hH'_sm k).measurable.eNorm.pow_const 2
  have hW_m : Measurable (fun q : Ω × ℝ≥0 × E => ‖K' (q.2.1, q.2.2)‖ₑ) :=
    (hK'_sm.measurable.comp measurable_snd).eNorm
  have hW_mass : ∫⁻ q : Ω × ℝ≥0 × E, ‖K' (q.2.1, q.2.2)‖ₑ ∂μAll ≤
      ENNReal.ofReal ((T : ℝ) * K₁) := by
    rw [lintegral_prod _ hW_m.aemeasurable]
    calc ∫⁻ _ω : Ω, ∫⁻ p : ℝ≥0 × E, ‖K' p‖ₑ ∂(μT.prod volume) ∂P
        = ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E, ‖K' (s, y)‖ₑ ∂volume ∂nnvolume := by
          rw [lintegral_const, measure_univ, mul_one, lintegral_prod _ hK'_sm.eNorm.aemeasurable]
      _ ≤ ∫⁻ _s in Set.Ioc (0 : ℝ≥0) T, ENNReal.ofReal K₁ ∂nnvolume := by
          refine lintegral_mono_ae ?_
          filter_upwards [hK'_ae_s, ae_restrict_mem measurableSet_Ioc] with s hKs hs_mem
          exact (lintegral_congr_ae (hKs.mono fun y hy => by rw [hy])).symm.trans_le
            (hK_L1 s hs_mem)
      _ = ENNReal.ofReal K₁ * nnvolume (Set.Ioc (0 : ℝ≥0) T) :=
          setLIntegral_const (Set.Ioc (0 : ℝ≥0) T) _
      _ = ENNReal.ofReal ((T : ℝ) * K₁) := by
          rw [nnvolume_Ioc, tsub_zero, ← ENNReal.ofReal_coe_nnreal, mul_comm,
            ← ENNReal.ofReal_mul (NNReal.coe_nonneg T)]
  have hK'_bdd_ae : ∀ᵐ q ∂μAll, ‖K' (q.2.1, q.2.2)‖ₑ ≤ ENNReal.ofReal K₂ := by
    have h1 : ∀ᵐ p : ℝ≥0 × E ∂(μT.prod volume), ‖K' p‖ₑ ≤ ENNReal.ofReal K₂ := by
      have hm1 : ∀ᵐ p : ℝ≥0 × E ∂(μT.prod volume), p.1 ∈ Set.Ioc (0 : ℝ≥0) T :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
      filter_upwards [hK'_ae, hm1] with p hp hmem
      rw [← hp]; exact hK_bdd p.1 hmem p.2
    exact Measure.quasiMeasurePreserving_snd.ae h1
  have hS'_eq : ∫⁻ q : Ω × ℝ≥0 × E, (S' q) ^ (p / 2) ∂μAll =
      ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E,
        (∑' k : ℕ, ‖H s ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P := by
    rw [lintegral_prod _ (hS'_m.pow_const (p / 2)).aemeasurable]
    have h1 : ∀ᵐ ω ∂P, (∫⁻ q : ℝ≥0 × E, (S' (ω, q)) ^ (p / 2) ∂(μT.prod volume)) =
        ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E,
          (∑' k : ℕ, ‖H s ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume := by
      filter_upwards [hH'_ae_all] with ω hω
      rw [lintegral_prod (f := fun q : ℝ≥0 × E => (S' (ω, q)) ^ (p / 2))
        ((hS'_m.comp ((measurable_const (a := ω)).prodMk measurable_id)).pow_const
          (p / 2)).aemeasurable]
      refine lintegral_congr_ae (hω.mono fun s hs => lintegral_congr_ae (hs.mono fun y hy => ?_))
      dsimp only [S']; simp_rw [hy]
    exact lintegral_congr_ae h1
  have hhol' : ∫⁻ q : Ω × ℝ≥0 × E, ‖K' (q.2.1, q.2.2)‖ₑ * S' q ∂μAll ≤
      (ENNReal.ofReal ((T : ℝ) * K₁) ^ (p / 2 - 1) * ENNReal.ofReal K₂ *
        ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E,
          (∑' k : ℕ, ‖H s ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P) ^ (2 / p) := by
    have hstep : (∫⁻ q : Ω × ℝ≥0 × E, ‖K' (q.2.1, q.2.2)‖ₑ * S' q ∂μAll) ^ (p / 2) ≤
        ENNReal.ofReal ((T : ℝ) * K₁) ^ (p / 2 - 1) * ENNReal.ofReal K₂ *
          ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E,
            (∑' k : ℕ, ‖H s ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P := by
      refine (lintegral_mul_rpow_le₁ (μ := μAll) hp2_ge1 hW_m.aemeasurable hS'_m.aemeasurable
        hW_mass).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_right ?_ _
      calc ∫⁻ q : Ω × ℝ≥0 × E, ‖K' (q.2.1, q.2.2)‖ₑ * (S' q) ^ (p / 2) ∂μAll
          ≤ ∫⁻ q : Ω × ℝ≥0 × E, ENNReal.ofReal K₂ * (S' q) ^ (p / 2) ∂μAll :=
            lintegral_mono_ae (hK'_bdd_ae.mono fun q hq => mul_le_mul_left hq _)
        _ = ENNReal.ofReal K₂ * ∫⁻ q : Ω × ℝ≥0 × E, (S' q) ^ (p / 2) ∂μAll :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = _ := by rw [hS'_eq]
    have hpow := ENNReal.rpow_le_rpow hstep h2p_pos.le
    rwa [← ENNReal.rpow_mul, show p / 2 * (2 / p) = 1 by field_simp, ENNReal.rpow_one] at hpow
  calc ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T,
          (∑' k : ℕ, ‖∫ y : E, H s ω k y * K s y‖ₑ ^ (2 : ℝ)) ∂nnvolume ∂P
      ≤ ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ENNReal.ofReal K₁ *
          ∫⁻ y : E, ‖K' (s, y)‖ₑ * S' (ω, s, y) ∂volume ∂nnvolume ∂P :=
        lintegral_mono_ae (hstep1.mono fun ω hω => lintegral_mono_ae hω)
    _ = ENNReal.ofReal K₁ *
          ∫⁻ q : Ω × ℝ≥0 × E, ‖K' (q.2.1, q.2.2)‖ₑ * S' q ∂μAll := by
        simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1; symm
        rw [lintegral_prod (f := fun q : Ω × ℝ≥0 × E => ‖K' (q.2.1, q.2.2)‖ₑ * S' q)
          (hW_m.mul hS'_m).aemeasurable]
        exact lintegral_congr fun ω => lintegral_prod
          (f := fun q : ℝ≥0 × E => ‖K' (q.1, q.2)‖ₑ * S' (ω, q))
          ((hW_m.mul hS'_m).comp ((measurable_const (a := ω)).prodMk measurable_id)).aemeasurable
    _ ≤ _ := mul_le_mul_right hhol' _

/-- Gaussian integrability `∫ exp(-α ‖x‖²) < ∞` on `ℝ^d` via rescaled `heatKernel`. -/
theorem integrable_exp_neg_mul_norm_sq {α : ℝ} (hα : 0 < α) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) => Real.exp (-α * ‖x‖ ^ 2)) volume := by
  let E := EuclideanSpace ℝ (Fin d)
  set t₀ : ℝ := (4 * α)⁻¹
  have ht₀ : 0 < t₀ := by positivity
  have hrew : (fun x : E => Real.exp (-α * ‖x‖ ^ 2)) =
      fun x : E => (4 * Real.pi * t₀) ^ ((Module.finrank ℝ E : ℝ) / 2) * heatKernel t₀ x := by
    ext x
    rw [heatKernel_apply, ← mul_assoc, ← Real.rpow_add (by positivity),
      show (Module.finrank ℝ E : ℝ) / 2 + -(Module.finrank ℝ E : ℝ) / 2 = 0 by ring,
      Real.rpow_zero, one_mul]
    congr 1; dsimp only [t₀]; field_simp
  rw [hrew]
  exact (integrable_heatKernel (E := E) ht₀).const_mul _

/-- Tail integral of `exp(-α ‖x‖²)` outside `ball 0 (R + 1)` vanishes as `R → ∞`. -/
theorem tendsto_integral_gaussian_tail {α : ℝ} (hα : 0 < α) :
    Tendsto (fun R : ℕ => ∫ x : EuclideanSpace ℝ (Fin d),
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((R : ℝ) + 1))ᶜ.indicator
        (fun y => Real.exp (-α * ‖y‖ ^ 2)) x) atTop (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hG : Integrable (fun y : E => Real.exp (-α * ‖y‖ ^ 2)) volume :=
    integrable_exp_neg_mul_norm_sq hα
  have hcont : Continuous (fun y : E => Real.exp (-α * ‖y‖ ^ 2)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))
  have hlim := tendsto_integral_of_dominated_convergence (fun y : E => Real.exp (-α * ‖y‖ ^ 2))
    (fun R => hcont.aestronglyMeasurable.indicator Metric.isOpen_ball.measurableSet.compl)
    hG (fun R => .of_forall fun x => by
      by_cases hx : x ∈ (Metric.ball (0 : E) ((R : ℝ) + 1))ᶜ
      · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      · rw [Set.indicator_of_notMem hx, norm_zero]; exact (Real.exp_pos _).le)
    (.of_forall fun x => by
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
      filter_upwards [Filter.eventually_ge_atTop N] with R hR
      have hx : x ∈ Metric.ball (0 : E) ((R : ℝ) + 1) := by
        rw [Metric.mem_ball, dist_zero_right]
        have hNR : (N : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr hR
        linarith
      exact (Set.indicator_of_notMem (by simp [hx]) _).symm)
  simpa only [integral_zero] using hlim

/-- Integrability, `L¹`, and `L^∞` bounds for convolution with `besselDualityKernel δ`. -/
theorem besselDualityKernel_conv_bounds {δ M_g : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_int : Integrable g volume)
    (hM_g : ∀ x : EuclideanSpace ℝ (Fin d), |g x| ≤ M_g) :
    let E := EuclideanSpace ℝ (Fin d)
    let η : E → ℝ := besselDualityKernel δ ⋆ g
    Integrable η volume ∧
    (∫⁻ y : E, ‖η y‖ₑ ∂volume ≤
      ENNReal.ofReal ((∫ z : E, |besselDualityKernel δ z|) * ∫ z : E, |g z|)) ∧
    (∀ y : E, |η y| ≤ M_g * ∫ z : E, |besselDualityKernel δ z|) := by
  intro E η
  have hR := integrable_besselDualityKernel (E := E) hδ0 (by linarith)
  have hM_nn : 0 ≤ M_g := (abs_nonneg (g 0)).trans (hM_g 0)
  have hη_int : Integrable η volume := integrable_convolution_real hR hg_int
  have hR_abs : Integrable (fun z : E => |besselDualityKernel δ z|) volume := by
    simpa [Real.norm_eq_abs] using hR.norm
  have hg_abs : Integrable (fun z : E => |g z|) volume := by
    simpa [Real.norm_eq_abs] using hg_int.norm
  have hprod_m : AEMeasurable (fun p : E × E =>
      ‖besselDualityKernel δ p.2‖ₑ * ‖g (p.1 - p.2)‖ₑ) (volume.prod volume) :=
    (hR.aestronglyMeasurable.comp_snd.eNorm).mul
      ((hg_int.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_of_right_invariant (volume : Measure E) volume)).eNorm)
  have hL1 : ∫⁻ y : E, ‖η y‖ₑ ∂volume ≤
      ENNReal.ofReal ((∫ z : E, |besselDualityKernel δ z|) * ∫ z : E, |g z|) := by
    calc ∫⁻ y : E, ‖η y‖ₑ ∂volume
        ≤ ∫⁻ y : E, ∫⁻ z : E, ‖besselDualityKernel δ z‖ₑ * ‖g (y - z)‖ₑ ∂volume ∂volume := by
          refine lintegral_mono fun y => ?_
          dsimp only [η]; rw [convolution_def]
          refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun z => ?_)
          simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, eNorm_mul]
      _ = ∫⁻ z : E, ∫⁻ y : E, ‖besselDualityKernel δ z‖ₑ * ‖g (y - z)‖ₑ ∂volume ∂volume :=
          lintegral_lintegral_swap hprod_m
      _ = (∫⁻ z : E, ‖besselDualityKernel δ z‖ₑ ∂volume) * (∫⁻ y : E, ‖g y‖ₑ ∂volume) := by
          have hin (z : E) : (∫⁻ y : E, ‖besselDualityKernel δ z‖ₑ * ‖g (y - z)‖ₑ ∂volume) =
              ‖besselDualityKernel δ z‖ₑ * ∫⁻ y : E, ‖g y‖ₑ ∂volume := by
            rw [lintegral_const_mul' _ _ eNorm_ne_top,
              lintegral_sub_right_eq_self (fun y => ‖g y‖ₑ) z]
          simp_rw [hin]
          exact lintegral_mul_const' _ _ hg_int.hasFiniteIntegral.ne
      _ = ENNReal.ofReal ((∫ z : E, |besselDualityKernel δ z|) * ∫ z : E, |g z|) := by
          rw [ENNReal.ofReal_mul (integral_nonneg fun _ => abs_nonneg _),
            ofReal_integral_eq_lintegral_ofReal hR_abs (.of_forall fun _ => abs_nonneg _),
            ofReal_integral_eq_lintegral_ofReal hg_abs (.of_forall fun _ => abs_nonneg _)]
          congr 1 <;> exact lintegral_congr fun z => Real.eNorm_eq_ofReal_abs _
  have hbdd (y : E) : |η y| ≤ M_g * ∫ z : E, |besselDualityKernel δ z| := by
    dsimp only [η]; rw [convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    calc |∫ z : E, besselDualityKernel δ z * g (y - z)|
        ≤ ∫ z : E, |besselDualityKernel δ z * g (y - z)| := abs_integral_le_integral_abs
      _ ≤ ∫ z : E, M_g * |besselDualityKernel δ z| := by
          refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (hR_abs.const_mul M_g)
            (.of_forall fun z => ?_)
          dsimp only; rw [abs_mul, mul_comm M_g]
          exact mul_le_mul_of_nonneg_left (hM_g (y - z)) (abs_nonneg _)
      _ = M_g * ∫ z : E, |besselDualityKernel δ z| := integral_const_mul _ _
  exact ⟨hη_int, hL1, hbdd⟩

/-- Integrability and box-integral expansion of a spatial box sum multiplied by a bounded
`AEStronglyMeasurable` kernel `η`. -/
theorem boxSum_mul_integrable_and_eq {h M_η : ℝ} (hh : 0 < h)
    (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℝ)
    {η : EuclideanSpace ℝ (Fin d) → ℝ}
    (hη_am : AEStronglyMeasurable η volume) (hη_bdd : ∀ y, |η y| ≤ M_η) :
    let E := EuclideanSpace ℝ (Fin d)
    Integrable (fun y : E =>
      (∑ α ∈ S, (spatialBox h α).indicator (fun _ => c α) y) * η y) volume ∧
    (∫ y : E, (∑ α ∈ S, (spatialBox h α).indicator (fun _ => c α) y) * η y) =
      ∑ α ∈ S, c α * ∫ y in spatialBox h α, η y ∂volume := by
  intro E
  have heq : (fun y : E => (∑ α ∈ S, (spatialBox h α).indicator (fun _ => c α) y) * η y) =
      fun y => ∑ α ∈ S, (spatialBox h α).indicator (fun y => c α * η y) y := by
    ext y; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    by_cases hy : y ∈ spatialBox h α <;> simp [hy]
  have hterm (α : Fin d → ℤ) :
      Integrable ((spatialBox h α).indicator (fun y : E => c α * η y)) volume := by
    refine IntegrableOn.integrable_indicator ?_ (measurableSet_spatialBox h α)
    refine (integrableOn_const (C := |c α| * M_η)
      (hs := (volume_spatialBox_lt_top hh α).ne)).mono'
      (aestronglyMeasurable_const.mul hη_am).restrict (.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hη_bdd y) (abs_nonneg _)
  rw [heq]
  refine ⟨integrable_finsetSum S fun α _ => hterm α, ?_⟩
  rw [integral_finsetSum S fun α _ => hterm α]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [integral_indicator (measurableSet_spatialBox h α), integral_const_mul]

private lemma enorm_add_sq_le (a b : ℝ≥0∞) :
    (a + b) ^ (2 : ℝ) ≤ 2 * (a ^ (2 : ℝ) + b ^ (2 : ℝ)) := by
  have h := ENNReal.rpow_add_le_mul_rpow_add_rpow a b (by norm_num : (1 : ℝ) ≤ 2)
  have h2 : (2 : ℝ≥0∞) ^ ((2 : ℝ) - 1) = 2 := by
    rw [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one]
  rwa [h2] at h

/-- Five-term `L²` triangle inequality in `ℝ≥0∞` for telescoping differences. -/
theorem enorm_sub_sq_five_le (x₀ x₁ x₂ x₃ x₄ x₅ : ℝ) :
    ‖x₀ - x₅‖ₑ ^ (2 : ℝ) ≤
      16 * (‖x₀ - x₁‖ₑ ^ (2 : ℝ) + ‖x₁ - x₂‖ₑ ^ (2 : ℝ) + ‖x₂ - x₃‖ₑ ^ (2 : ℝ) +
        ‖x₃ - x₄‖ₑ ^ (2 : ℝ) + ‖x₄ - x₅‖ₑ ^ (2 : ℝ)) := by
  have htri : ‖x₀ - x₅‖ₑ ≤ ‖x₀ - x₁‖ₑ + (‖x₁ - x₂‖ₑ +
      (‖x₂ - x₃‖ₑ + (‖x₃ - x₄‖ₑ + ‖x₄ - x₅‖ₑ))) := by
    have h1 : x₀ - x₅ =
        (x₀ - x₁) + ((x₁ - x₂) + ((x₂ - x₃) + ((x₃ - x₄) + (x₄ - x₅)))) := by ring
    rw [h1]
    exact (eNorm_add_le _ _).trans (add_le_add_right ((eNorm_add_le _ _).trans
      (add_le_add_right ((eNorm_add_le _ _).trans
        (add_le_add_right (eNorm_add_le _ _) _)) _)) _)
  set a₁ := ‖x₀ - x₁‖ₑ; set a₂ := ‖x₁ - x₂‖ₑ; set a₃ := ‖x₂ - x₃‖ₑ
  set a₄ := ‖x₃ - x₄‖ₑ; set a₅ := ‖x₄ - x₅‖ₑ
  have h1 := (ENNReal.rpow_le_rpow htri zero_le_two).trans (enorm_add_sq_le a₁ _)
  have h2 := enorm_add_sq_le a₂ (a₃ + (a₄ + a₅))
  have h3 := enorm_add_sq_le a₃ (a₄ + a₅)
  have h4 := enorm_add_sq_le a₄ a₅
  have hstep : ‖x₀ - x₅‖ₑ ^ (2 : ℝ) ≤
      2 * a₁ ^ (2 : ℝ) + 4 * a₂ ^ (2 : ℝ) + 8 * a₃ ^ (2 : ℝ) +
        16 * a₄ ^ (2 : ℝ) + 16 * a₅ ^ (2 : ℝ) := by
    calc ‖x₀ - x₅‖ₑ ^ (2 : ℝ)
        ≤ 2 * (a₁ ^ (2 : ℝ) + (a₂ + (a₃ + (a₄ + a₅))) ^ (2 : ℝ)) := h1
      _ ≤ 2 * (a₁ ^ (2 : ℝ) + 2 * (a₂ ^ (2 : ℝ) + (a₃ + (a₄ + a₅)) ^ (2 : ℝ))) := by gcongr
      _ ≤ 2 * (a₁ ^ (2 : ℝ) + 2 * (a₂ ^ (2 : ℝ) +
            2 * (a₃ ^ (2 : ℝ) + (a₄ + a₅) ^ (2 : ℝ)))) := by gcongr
      _ ≤ 2 * (a₁ ^ (2 : ℝ) + 2 * (a₂ ^ (2 : ℝ) +
            2 * (a₃ ^ (2 : ℝ) + 2 * (a₄ ^ (2 : ℝ) + a₅ ^ (2 : ℝ))))) := by gcongr
      _ = 2 * a₁ ^ (2 : ℝ) + 4 * a₂ ^ (2 : ℝ) + 8 * a₃ ^ (2 : ℝ) +
            16 * a₄ ^ (2 : ℝ) + 16 * a₅ ^ (2 : ℝ) := by ring
  refine hstep.trans ?_
  have h16 : 16 * (a₁ ^ (2 : ℝ) + a₂ ^ (2 : ℝ) + a₃ ^ (2 : ℝ) + a₄ ^ (2 : ℝ) + a₅ ^ (2 : ℝ)) =
      16 * a₁ ^ (2 : ℝ) + 16 * a₂ ^ (2 : ℝ) + 16 * a₃ ^ (2 : ℝ) +
        16 * a₄ ^ (2 : ℝ) + 16 * a₅ ^ (2 : ℝ) := by ring
  rw [h16]
  gcongr <;> norm_num

/-- Splits a set integral over `(0, t]` into the sum over the uniform grid `weakTimeGrid t M`. -/
theorem setIntegral_Ioc_eq_sum_weakTimeGrid {t : ℝ≥0} (M : ℕ) {g : ℝ≥0 → ℝ}
    (hg : IntegrableOn g (Set.Ioc (0 : ℝ≥0) t) nnvolume) :
    ∫ r in Set.Ioc (0 : ℝ≥0) t, g r ∂nnvolume =
      ∑ j ∈ range (M + 1),
        ∫ r in Set.Ioc (weakTimeGrid t M j) (weakTimeGrid t M (j + 1)), g r ∂nnvolume := by
  have hind (k : ℕ) (hk : k ≤ M + 1) :
      ∫ r in Set.Ioc (0 : ℝ≥0) (weakTimeGrid t M k), g r ∂nnvolume =
        ∑ j ∈ range k,
          ∫ r in Set.Ioc (weakTimeGrid t M j) (weakTimeGrid t M (j + 1)), g r ∂nnvolume := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k ≤ M + 1 := (Nat.le_succ k).trans hk
      have hle : weakTimeGrid t M k ≤ weakTimeGrid t M (k + 1) :=
        weakTimeGrid_mono t M (Nat.le_succ k)
      have hun : Set.Ioc (0 : ℝ≥0) (weakTimeGrid t M k) ∪
          Set.Ioc (weakTimeGrid t M k) (weakTimeGrid t M (k + 1)) =
          Set.Ioc (0 : ℝ≥0) (weakTimeGrid t M (k + 1)) :=
        Set.Ioc_union_Ioc_eq_Ioc zero_le hle
      have h1 : IntegrableOn g (Set.Ioc (0 : ℝ≥0) (weakTimeGrid t M k)) nnvolume :=
        hg.mono_set (Set.Ioc_subset_Ioc_right (weakTimeGrid_le t M hk'))
      have h2 : IntegrableOn g (Set.Ioc (weakTimeGrid t M k) (weakTimeGrid t M (k + 1)))
          nnvolume :=
        hg.mono_set (Set.Ioc_subset_Ioc zero_le (weakTimeGrid_le t M hk))
      rw [← hun, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc h1 h2,
        ih hk', Finset.sum_range_succ]
  simpa only [weakTimeGrid_last] using hind (M + 1) le_rfl

end PairingAndKernelHelpers

/-! ### Section 2: Stopped Wiener-integral linearity and Term 1 (weak vs elementary) -/

section StoppedWienerLinearityAndTerm1

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : @Measure Ω mΩ}

private lemma tendsto_dyadicFloor_min {T s : ℝ≥0} (hsT : s ≤ T) :
    Tendsto (fun n : ℕ =>
      min ((Nat.floor ((s : ℝ) * (2 : ℝ) ^ n) : ℝ≥0) / (2 : ℝ≥0) ^ n) T) atTop (𝓝 s) := by
  have hbase : Tendsto (fun n : ℕ =>
      ((Nat.floor ((s : ℝ) * (2 : ℝ) ^ n) : ℝ≥0) / (2 : ℝ≥0) ^ n)) atTop (𝓝 s) := by
    rw [← NNReal.tendsto_coe]
    have hpow0 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hlow : Tendsto (fun n : ℕ => (s : ℝ) - (1 / 2 : ℝ) ^ n) atTop (𝓝 (s : ℝ)) := by
      simpa using tendsto_const_nhds.sub hpow0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun n => ?_)
      (fun n => ?_)
    · have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hlt : (s : ℝ) * (2 : ℝ) ^ n - 1 < (Nat.floor ((s : ℝ) * (2 : ℝ) ^ n) : ℝ) := by
        linarith [Nat.lt_floor_add_one ((s : ℝ) * (2 : ℝ) ^ n)]
      push_cast; rw [one_div, inv_pow]
      have h1 := div_le_div_of_nonneg_right hlt.le h2pos.le
      have h2 : ((s : ℝ) * (2 : ℝ) ^ n - 1) / (2 : ℝ) ^ n = (s : ℝ) - ((2 : ℝ) ^ n)⁻¹ := by
        field_simp [h2pos.ne']
      linarith
    · have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      push_cast; exact (div_le_iff₀ h2pos).mpr (Nat.floor_le (by positivity))
  simpa only [min_eq_left hsT] using hbase.min (tendsto_const_nhds (x := T))

private lemma besselDuality_twoSubLap_sub {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ₁ : ContDiff ℝ (⊤ : ℕ∞) φ₁) (hc₁ : HasCompactSupport φ₁)
    (hφ₂ : ContDiff ℝ (⊤ : ℕ∞) φ₂) (hc₂ : HasCompactSupport φ₂)
    (y : EuclideanSpace ℝ (Fin d)) :
    (besselDualityKernel δ ⋆ fun z => 2 * (φ₁ z - φ₂ z) - Δ (fun z => φ₁ z - φ₂ z) z) y =
      (besselDualityKernel δ ⋆ fun z => 2 * φ₁ z - Δ φ₁ z) y -
      (besselDualityKernel δ ⋆ fun z => 2 * φ₂ z - Δ φ₂ z) y := by
  let E := EuclideanSpace ℝ (Fin d)
  have hR := integrable_besselDualityKernel (E := E) hδ0 (by linarith)
  have hlap : Δ (fun z => φ₁ z - φ₂ z) = fun z => Δ φ₁ z - Δ φ₂ z := by
    ext z; exact ((hφ₁.of_le (by simp)).contDiffAt).laplacian_sub ((hφ₂.of_le (by simp)).contDiffAt)
  have hpt (z : E) :
      besselDualityKernel δ z * (2 * (φ₁ (y - z) - φ₂ (y - z)) - Δ (fun w => φ₁ w - φ₂ w) (y - z)) =
        besselDualityKernel δ z * (2 * φ₁ (y - z) - Δ φ₁ (y - z)) -
          besselDualityKernel δ z * (2 * φ₂ (y - z) - Δ φ₂ (y - z)) := by
    rw [hlap]; ring
  have hint (φ : E → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
      Integrable (fun z : E => besselDualityKernel δ z * (2 * φ (y - z) - Δ φ (y - z)))
        volume := by
    have hcont : Continuous (fun z : E => 2 * φ z - Δ φ z) :=
      (continuous_const.mul hφ.continuous).sub (hφ.of_le (by simp)).continuous_laplacian
    obtain ⟨M, hM⟩ := hcont.bounded_above_of_compact_support (hc.mul_left.sub hc.laplacian)
    have h1 := hR.bdd_mul (hcont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (.of_forall fun z => hM (y - z))
    exact h1.congr (.of_forall fun z => by simp [mul_comm])
  simp_rw [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, hpt]
  exact integral_sub (hint φ₁ hφ₁ hc₁) (hint φ₂ hφ₂ hc₂)

private lemma boxSum_besselDuality_twoSubLap {δ h : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hh : 0 < h)
    (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℝ)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    let E := EuclideanSpace ℝ (Fin d)
    let η : E → ℝ := besselDualityKernel δ ⋆ fun z => 2 * φ z - Δ φ z
    Integrable (fun y : E =>
      (∑ α ∈ S, (spatialBox h α).indicator (fun _ => c α) y) * η y) volume ∧
    (∫ y : E, (∑ α ∈ S, (spatialBox h α).indicator (fun _ => c α) y) * η y) =
      ∑ α ∈ S, c α * ∫ y in spatialBox h α, η y ∂volume := by
  intro E η
  have hR := integrable_besselDualityKernel (E := E) hδ0 (by linarith)
  have hcont : Continuous (fun z : E => 2 * φ z - Δ φ z) :=
    (continuous_const.mul hφ.continuous).sub (hφ.of_le (by simp)).continuous_laplacian
  obtain ⟨M, hM⟩ := hcont.bounded_above_of_compact_support (hc.mul_left.sub hc.laplacian)
  have hM' : ∀ z : E, |2 * φ z - Δ φ z| ≤ M := fun z => by simpa [Real.norm_eq_abs] using hM z
  exact boxSum_mul_integrable_and_eq hh S c
    (continuous_convolution_of_integrable_of_bdd_continuous hR hcont M hM').aestronglyMeasurable
    (abs_convolution_le_of_bdd hR hcont hM')

private lemma cylElemIntegral_besselDuality_sub (T : ℝ≥0) {δ h : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hh : 0 < h) (m K : ℕ) (S : Finset (Fin d → ℤ))
    (a : ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ) (β : ℕ → ℝ≥0 → Ω → ℝ)
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ₁ : ContDiff ℝ (⊤ : ℕ∞) φ₁) (hc₁ : HasCompactSupport φ₁)
    (hφ₂ : ContDiff ℝ (⊤ : ℕ∞) φ₂) (hc₂ : HasCompactSupport φ₂) (r : ℝ≥0) (ω : Ω) :
    let E := EuclideanSpace ℝ (Fin d)
    let J (ψ₀ : E → ℝ) : ℝ≥0 → Ω → ℝ := cylElemIntegral β (dyadicTimeGrid T m) (2 ^ m) K
      (fun i ω k => ∫ y : E,
        (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y) *
          (besselDualityKernel δ ⋆ fun z => 2 * ψ₀ z - Δ ψ₀ z) y)
    J φ₁ r ω - J φ₂ r ω = J (fun z => φ₁ z - φ₂ z) r ω := by
  intro E J
  dsimp only [J]
  rw [← cylElemIntegral_sub]
  refine congr_arg (fun f => cylElemIntegral β (dyadicTimeGrid T m) (2 ^ m) K f r ω) ?_
  ext i ω' k
  rw [← integral_sub
    (boxSum_besselDuality_twoSubLap hδ0 hδ1 hh S (fun α => a i ω' k α) hφ₁ hc₁).1
    (boxSum_besselDuality_twoSubLap hδ0 hδ1 hh S (fun α => a i ω' k α) hφ₂ hc₂).1]
  exact integral_congr_ae (.of_forall fun y => by
    dsimp only; rw [besselDuality_twoSubLap_sub hδ0 hδ1 hφ₁ hc₁ hφ₂ hc₂ y, mul_sub])

private lemma isStoppingTime_min_const {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℝ≥0))) (r : ℝ≥0) :
    IsStoppingTime ℱ (fun ω => (min r (τ ω) : WithTop ℝ≥0)) := by
  intro s
  by_cases hrs : r ≤ s
  · have huniv : {ω | (min r (τ ω) : WithTop ℝ≥0) ≤ s} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact WithTop.coe_le_coe.mpr ((min_le_left r (τ ω)).trans hrs)
    rw [huniv]; exact MeasurableSet.univ
  · have hset : {ω | (min r (τ ω) : WithTop ℝ≥0) ≤ s} = {ω | (τ ω : WithTop ℝ≥0) ≤ s} := by
      ext ω
      simp only [Set.mem_ofPred_eq, WithTop.coe_le_coe, min_le_iff, hrs, false_or]
    rw [hset]; exact hτ s

private lemma aestronglyMeasurable_stopped_cylWiener {T t : ℝ≥0} (htT : t ≤ T)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℝ≥0)))
    {β : ℕ → ℝ≥0 → Ω → ℝ} {Φ : ℝ≥0 → Ω → ℕ → ℝ} {I : ℝ≥0 → Ω → ℝ}
    (hI : IsCylindricalWienerIntegral ℱ P T β Φ I) :
    AEStronglyMeasurable (fun q : ℝ≥0 × Ω => I (min q.1 (τ q.2)) q.2)
      ((nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)).prod P) := by
  have hτ_m : Measurable τ := measurable_of_isStoppingTime hτ
  let approx (n : ℕ) (q : ℝ≥0 × Ω) : ℝ :=
    I (min ((Nat.floor ((min q.1 (τ q.2) : ℝ) * (2 : ℝ) ^ n) : ℝ≥0) / (2 : ℝ≥0) ^ n) T) q.2
  have happrox_sm (n : ℕ) : StronglyMeasurable (approx n) := by
    have hleft : Measurable (fun p : ℕ × Ω => I (min ((p.1 : ℝ≥0) / (2 : ℝ≥0) ^ n) T) p.2) :=
      measurable_from_prod_countable_right fun k =>
        ((hI.2.2.1 (min ((k : ℝ≥0) / (2 : ℝ≥0) ^ n) T) (min_le_right _ _)).1.mono
          (ℱ.le _)).measurable
    have hright : Measurable (fun q : ℝ≥0 × Ω =>
        (Nat.floor ((min q.1 (τ q.2) : ℝ) * (2 : ℝ) ^ n), q.2)) :=
      ((Monotone.measurable Nat.floor_mono).comp
        ((NNReal.continuous_coe.measurable.comp
          (measurable_fst.min (hτ_m.comp measurable_snd))).mul measurable_const)).prodMk
        measurable_snd
    exact (hleft.comp hright).stronglyMeasurable
  have hae_prod : ∀ᵐ q : ℝ≥0 × Ω ∂((nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)).prod P),
      Tendsto (fun n => approx n q) atTop (𝓝 (I (min q.1 (τ q.2)) q.2)) := by
    have h1 : ∀ᵐ q : ℝ≥0 × Ω ∂((nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)).prod P),
        q.1 ∈ Set.Ioc (0 : ℝ≥0) t :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    have h2 : ∀ᵐ q : ℝ≥0 × Ω ∂((nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)).prod P),
        ContinuousOn (fun r => I r q.2) (Set.Icc (0 : ℝ≥0) T) :=
      Measure.quasiMeasurePreserving_snd.ae hI.2.1
    filter_upwards [h1, h2] with q hq hcont
    set s : ℝ≥0 := min q.1 (τ q.2)
    have hsT : s ≤ T := (min_le_left _ _).trans (hq.2.trans htT)
    have hlim : Tendsto (fun n : ℕ =>
        min ((Nat.floor ((s : ℝ) * (2 : ℝ) ^ n) : ℝ≥0) / (2 : ℝ≥0) ^ n) T)
        atTop (𝓝[Set.Icc (0 : ℝ≥0) T] s) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_dyadicFloor_min hsT)
        (.of_forall fun _ => ⟨zero_le, min_le_right _ _⟩)
    exact (hcont s ⟨zero_le, hsT⟩).tendsto.comp hlim
  exact aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (happrox_sm n).aestronglyMeasurable) hae_prod

private lemma aestronglyMeasurable_stopped_cylWiener_at {T r : ℝ≥0} (hrT : r ≤ T)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℝ≥0)))
    {β : ℕ → ℝ≥0 → Ω → ℝ} {Φ : ℝ≥0 → Ω → ℕ → ℝ} {I : ℝ≥0 → Ω → ℝ}
    (hI : IsCylindricalWienerIntegral ℱ P T β Φ I) :
    AEStronglyMeasurable (fun ω => I (min r (τ ω)) ω) P := by
  have hτ_m := measurable_of_isStoppingTime hτ
  let g (n : ℕ) (ω : Ω) : ℝ :=
    I (min ((Nat.floor ((min r (τ ω) : ℝ) * (2 : ℝ) ^ n) : ℝ≥0) / (2 : ℝ≥0) ^ n) T) ω
  have hg_sm (n : ℕ) : StronglyMeasurable (g n) := by
    have hl : Measurable (fun p : ℕ × Ω => I (min ((p.1 : ℝ≥0) / (2 : ℝ≥0) ^ n) T) p.2) :=
      measurable_from_prod_countable_right fun k =>
        ((hI.2.2.1 (min ((k : ℝ≥0) / (2 : ℝ≥0) ^ n) T) (min_le_right _ _)).1.mono
          (ℱ.le _)).measurable
    have hr : Measurable (fun ω : Ω => (Nat.floor ((min r (τ ω) : ℝ) * (2 : ℝ) ^ n), ω)) :=
      ((Monotone.measurable Nat.floor_mono).comp
        ((NNReal.continuous_coe.measurable.comp
          (measurable_const.min hτ_m)).mul measurable_const)).prodMk measurable_id
    exact (hl.comp hr).stronglyMeasurable
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hg_sm n).aestronglyMeasurable) ?_
  filter_upwards [hI.2.1] with ω hcont
  set s := min r (τ ω)
  have hsT : s ≤ T := (min_le_left _ _).trans hrT
  have hlim : Tendsto (fun n : ℕ =>
      min ((Nat.floor ((s : ℝ) * (2 : ℝ) ^ n) : ℝ≥0) / (2 : ℝ≥0) ^ n) T)
      atTop (𝓝[Set.Icc (0 : ℝ≥0) T] s) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_dyadicFloor_min hsT)
      (.of_forall fun _ => ⟨zero_le, min_le_right _ _⟩)
  exact (hcont s ⟨zero_le, hsT⟩).tendsto.comp hlim

/-- Stopped `L²(P)` comparison between `c * I φ (min r (τ ω))` and `c * J_n φ (min r (τ ω))`
using the `L¹` and `L^∞` bounds `K₁, K₂` on `c * (R_δ ⋆ (2 φ - Δ φ))`. -/
private theorem lintegral_enorm_sub_cylElem_stopped_le {T r : ℝ≥0} (hrT : r ≤ T)
    {p δ c K₁ K₂ : ℝ} (hp : 2 ≤ p) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℝ≥0))) (hτT : ∀ ω, τ ω ≤ T)
    {β : ℕ → ℝ≥0 → Ω → ℝ} (hβ : IsCylindricalPreBrownian ℱ β P)
    (hβ_cont : ∀ k ω, Continuous (fun s => β k s ω))
    {σ : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {I : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ≥0 → Ω → ℝ}
    (hI : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      IsCylindricalWienerIntegral ℱ P T β (fun s ω k => ∫ x, σ s ω k x * φ x) (I φ))
    (hσ_loc : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∀ s ≤ T, ∀ ω, ∀ k : ℕ, Integrable (fun x => σ s ω k x * φ x) volume)
    (hG_joint : ∀ k, AEStronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => besselPotentialOp δ (σ q.1 q.2.1 k) q.2.2)
      (nnvolume.prod (P.prod volume)))
    (hG_sec : ∀ s ω k, AEStronglyMeasurable (besselPotentialOp δ (σ s ω k)) volume)
    (hG_fin : ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) (τ ω),
      ∫⁻ x, (∑' k : ℕ, ‖besselPotentialOp δ (σ s ω k) x‖ₑ ^ (2 : ℝ)) ^ (p / 2)
        ∂volume ∂nnvolume ∂P < ⊤)
    (hσ_ae : ∀ᵐ ω ∂P, ∀ᵐ s ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) (τ ω))),
      ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, ∀ k : ℕ,
        Integrable (fun y => besselKernel δ (x - y) * σ s ω k y) volume)
    {m K : ℕ} {h : ℝ} {S : Finset (Fin d → ℤ)} {a : ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ}
    (hh : 0 < h)
    (ha_sm : ∀ j k α, StronglyMeasurable[ℱ (dyadicTimeGrid T m j)] (fun ω => a j ω k α))
    (ha_bdd : ∃ M : ℝ, ∀ j ω k α, |a j ω k α| ≤ M)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ)
    (hη_L1 : ∫⁻ y : EuclideanSpace ℝ (Fin d),
      ‖c * (besselDualityKernel δ ⋆ fun z => 2 * φ z - Δ φ z) y‖ₑ ∂volume ≤ ENNReal.ofReal K₁)
    (hη_bdd : ∀ y : EuclideanSpace ℝ (Fin d),
      ‖c * (besselDualityKernel δ ⋆ fun z => 2 * φ z - Δ φ z) y‖ₑ ≤ ENNReal.ofReal K₂) :
    let E := EuclideanSpace ℝ (Fin d)
    let η : E → ℝ := besselDualityKernel δ ⋆ fun z => 2 * φ z - Δ φ z
    let J : ℝ≥0 → Ω → ℝ := cylElemIntegral β (dyadicTimeGrid T m) (2 ^ m) K
      (fun i ω k => ∫ y : E, (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y) * η y)
    ∫⁻ ω, ‖c * (I φ (min r (τ ω)) ω - J (min r (τ ω)) ω)‖ₑ ^ (2 : ℝ) ∂P ≤
      ENNReal.ofReal K₁ *
        (ENNReal.ofReal ((T : ℝ) * K₁) ^ (p / 2 - 1) * ENNReal.ofReal K₂ *
          ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E,
            (∑' k : ℕ, ‖spatialElemField (dyadicTimeGrid T m) (2 ^ m) K h S a s ω k y -
              (Set.Ioc (0 : ℝ≥0) (τ ω)).indicator
                (fun s => besselPotentialOp δ (σ s ω k) y) s‖ₑ ^ (2 : ℝ)) ^ (p / 2)
              ∂volume ∂nnvolume ∂P) ^ (2 / p) := by
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  intro E η J
  let u := dyadicTimeGrid T m
  let F : ℝ≥0 → Ω → ℕ → E → ℝ := fun s ω k y =>
    (Set.Ioc (0 : ℝ≥0) (τ ω)).indicator (fun s => besselPotentialOp δ (σ s ω k) y) s
  let H := spatialElemField u (2 ^ m) K h S a
  have hψ₂_cont : Continuous (fun z : E => 2 * φ z - Δ φ z) :=
    (continuous_const.mul hφ.continuous).sub (hφ.of_le (by simp)).continuous_laplacian
  obtain ⟨M₂, hM₂⟩ := hψ₂_cont.bounded_above_of_compact_support (hcφ.mul_left.sub hcφ.laplacian)
  have hM₂' : ∀ z : E, |2 * φ z - Δ φ z| ≤ M₂ := fun z => by simpa [Real.norm_eq_abs] using hM₂ z
  have hR := integrable_besselDualityKernel (E := E) hδ0 (by linarith)
  have hη_cont : Continuous η :=
    continuous_convolution_of_integrable_of_bdd_continuous hR hψ₂_cont M₂ hM₂'
  let coeff (i : ℕ) (ω : Ω) (k : ℕ) : ℝ :=
    ∫ y : E, (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y) * η y
  have hcoeff_eq (i : ℕ) (ω : Ω) (k : ℕ) :
      coeff i ω k = ∑ α ∈ S, a i ω k α * ∫ y in spatialBox h α, η y ∂volume :=
    (boxSum_besselDuality_twoSubLap hδ0 hδ1 hh S (fun α => a i ω k α) hφ hcφ).2
  obtain ⟨Ma, hMa⟩ := ha_bdd
  have hcoeff_sm (i : ℕ) (_ : i < 2 ^ m) (k : ℕ) (_ : k < K) :
      StronglyMeasurable[ℱ (u i)] (fun ω => coeff i ω k) := by
    have heq : (fun ω => coeff i ω k) =
        fun ω => ∑ α ∈ S, a i ω k α * ∫ y in spatialBox h α, η y ∂volume :=
      funext fun ω => hcoeff_eq i ω k
    rw [heq]; exact Finset.stronglyMeasurable_fun_sum S fun α _ => (ha_sm i k α).mul_const _
  have hcoeff_bdd (i : ℕ) (_ : i < 2 ^ m) (k : ℕ) (_ : k < K) :
      ∃ M : ℝ, ∀ ω, |coeff i ω k| ≤ M := by
    refine ⟨∑ α ∈ S, Ma * |∫ y in spatialBox h α, η y ∂volume|, fun ω => ?_⟩
    rw [hcoeff_eq i ω k]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hMa i ω k α) (abs_nonneg _)
  have hcomp := integral_sq_sub_cylElemIntegral_stopped (hI φ hφ hcφ) hβ hβ_cont
    ((dyadicTimeGrid_monotone T m).monotoneOn _) (fun j hj => dyadicTimeGrid_le_T T m hj)
    hcoeff_sm hcoeff_bdd (isStoppingTime_min_const hτ r) (fun ω => (min_le_left r (τ ω)).trans hrT)
  have hlhs_eq : (∫⁻ ω, ‖c * (I φ (min r (τ ω)) ω - J (min r (τ ω)) ω)‖ₑ ^ (2 : ℝ) ∂P) =
      ENNReal.ofReal (c ^ 2 * ∫ ω, (I φ (min r (τ ω)) ω - J (min r (τ ω)) ω) ^ 2 ∂P) := by
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hcomp.1.const_mul (c ^ 2))
      (.of_forall fun ω => mul_nonneg (sq_nonneg c) (sq_nonneg _))]
    refine lintegral_congr fun ω => ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
      Real.rpow_two, sq_abs]; congr 1; ring
  have hdisj : Set.Pairwise (range (2 ^ m) : Set ℕ) fun i j =>
      Disjoint (Set.Ioc (u i) (u (i + 1))) (Set.Ioc (u j) (u (j + 1))) := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact Set.disjoint_left.mpr fun s hsi hsj =>
        not_lt.mpr (hsi.2.trans (dyadicTimeGrid_monotone T m (Nat.succ_le_of_lt hlt))) hsj.1
    · exact Set.disjoint_left.mpr fun s hsi hsj =>
        not_lt.mpr (hsj.2.trans (dyadicTimeGrid_monotone T m (Nat.succ_le_of_lt hlt))) hsi.1
  have hH_slice (s : ℝ≥0) (ω : Ω) (k : ℕ) :
      Integrable (fun y : E => H s ω k y * η y) volume ∧
      cylElemIntegrand u (2 ^ m) K coeff s ω k = ∫ y : E, H s ω k y * η y := by
    by_cases hk : k < K
    · by_cases hex : ∃ i ∈ range (2 ^ m), s ∈ Set.Ioc (u i) (u (i + 1))
      · obtain ⟨i₀, hi₀, hs₀⟩ := hex
        have h1 : cylElemIntegrand u (2 ^ m) K coeff s ω k = coeff i₀ ω k := by
          rw [cylElemIntegrand_def, ite_eq_left hk, Finset.sum_eq_single i₀]
          · exact Set.indicator_of_mem hs₀ _
          · intro j hj hne
            exact Set.indicator_of_notMem (fun hsj =>
              Set.disjoint_left.1 (hdisj hi₀ hj hne.symm) hs₀ hsj) _
          · intro h; exact absurd hi₀ h
        have h2 (y : E) : H s ω k y =
            ∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i₀ ω k α) y := by
          dsimp only [H]
          rw [spatialElemField_eq_cylElemIntegrand, cylElemIntegrand_def, ite_eq_left hk,
            Finset.sum_eq_single i₀]
          · exact Set.indicator_of_mem hs₀ _
          · intro j hj hne
            exact Set.indicator_of_notMem (fun hsj =>
              Set.disjoint_left.1 (hdisj hi₀ hj hne.symm) hs₀ hsj) _
          · intro h; exact absurd hi₀ h
        simp_rw [h2]
        exact ⟨(boxSum_besselDuality_twoSubLap hδ0 hδ1 hh S (fun α => a i₀ ω k α) hφ hcφ).1, h1⟩
      · push Not at hex
        have h1 : cylElemIntegrand u (2 ^ m) K coeff s ω k = 0 := by
          rw [cylElemIntegrand_def, ite_eq_left hk]
          exact Finset.sum_eq_zero fun i hi => Set.indicator_of_notMem (hex i hi) _
        have h2 (y : E) : H s ω k y = 0 := by
          dsimp only [H]
          rw [spatialElemField_eq_cylElemIntegrand, cylElemIntegrand_def, ite_eq_left hk]
          exact Finset.sum_eq_zero fun i hi => Set.indicator_of_notMem (hex i hi) _
        simp_rw [h2, zero_mul, integral_zero]
        exact ⟨integrable_zero _ _ _, h1⟩
    · have h2 (y : E) : H s ω k y = 0 :=
        spatialElemField_of_ge u (2 ^ m) K h S a s ω (not_lt.mp hk) y
      simp_rw [h2, zero_mul, integral_zero]
      exact ⟨integrable_zero _ _ _, cylElemIntegrand_of_ge u (2 ^ m) K coeff s ω (not_lt.mp hk)⟩
  have hrhs_le : ENNReal.ofReal (c ^ 2 * ∫ ω,
        cylindricalBracket (fun s ω k => (∫ x : E, σ s ω k x * φ x) -
          cylElemIntegrand u (2 ^ m) K coeff s ω k) (min r (τ ω)) ω ∂P) ≤
      ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T,
        ∑' k : ℕ, ‖∫ y : E, (H s ω k y - F s ω k y) * (c * η y)‖ₑ ^ (2 : ℝ) ∂nnvolume ∂P := by
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hcomp.2.1.const_mul (c ^ 2))
      (.of_forall fun ω => mul_nonneg (sq_nonneg c) (cylindricalBracket_nonneg _ _ _))]
    refine lintegral_mono_ae ?_
    filter_upwards [hσ_ae] with ω hω
    have hsub_min : Set.Ioc (0 : ℝ≥0) (min r (τ ω)) ⊆ Set.Ioc (0 : ℝ≥0) (τ ω) :=
      Set.Ioc_subset_Ioc_right (min_le_right r (τ ω))
    have hsub_T : Set.Ioc (0 : ℝ≥0) (min r (τ ω)) ⊆ Set.Ioc (0 : ℝ≥0) T :=
      Set.Ioc_subset_Ioc_right ((min_le_left r (τ ω)).trans hrT)
    have hdual_ae : ∀ᵐ s ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) (min r (τ ω)))),
        ENNReal.ofReal (c ^ 2 * ∑' k : ℕ, ((∫ x : E, σ s ω k x * φ x) -
          cylElemIntegrand u (2 ^ m) K coeff s ω k) ^ 2) ≤
        ∑' k : ℕ, ‖∫ y : E, (H s ω k y - F s ω k y) * (c * η y)‖ₑ ^ (2 : ℝ) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_min hω,
        ae_restrict_mem measurableSet_Ioc] with s hs hs_mem
      have hsτ : s ∈ Set.Ioc (0 : ℝ≥0) (τ ω) := hsub_min hs_mem
      have hsT : s ≤ T := (hsub_T hs_mem).2
      have hk_eq (k : ℕ) : c * ((∫ x : E, σ s ω k x * φ x) -
          cylElemIntegrand u (2 ^ m) K coeff s ω k) =
          -(∫ y : E, (H s ω k y - F s ω k y) * (c * η y)) := by
        have hd := integral_besselPotentialOp_mul_besselDualityKernel_conv hδ0 (by linarith)
          (fun φ' hφ' hc' => hσ_loc φ' hφ' hc' s hsT ω k) (hs.mono fun x hx => hx k) hφ hcφ
        have hF_eq : (fun y : E => F s ω k y * η y) =
            fun y => besselPotentialOp δ (σ s ω k) y * η y := by
          ext y; simp only [F, Set.indicator_of_mem hsτ]
        have hF_int : Integrable (fun y : E => F s ω k y * η y) volume := by rw [hF_eq]; exact hd.1
        have hrew : (fun y : E => (H s ω k y - F s ω k y) * (c * η y)) =
            fun y => c * (H s ω k y * η y - F s ω k y * η y) := funext fun y => by ring
        rw [hrew, integral_const_mul, integral_sub (hH_slice s ω k).1 hF_int,
          ← (hH_slice s ω k).2, hF_eq, hd.2]; ring
      have htsum : ENNReal.ofReal (c ^ 2 * ∑' k : ℕ, ((∫ x : E, σ s ω k x * φ x) -
            cylElemIntegrand u (2 ^ m) K coeff s ω k) ^ 2) ≤
          ∑' k : ℕ, ENNReal.ofReal ((c * ((∫ x : E, σ s ω k x * φ x) -
            cylElemIntegrand u (2 ^ m) K coeff s ω k)) ^ 2) := by
        rw [← tsum_mul_left]
        by_cases hsum : Summable (fun k : ℕ => c ^ 2 * ((∫ x : E, σ s ω k x * φ x) -
            cylElemIntegrand u (2 ^ m) K coeff s ω k) ^ 2)
        · rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg (sq_nonneg c) (sq_nonneg _)) hsum]
          exact le_of_eq (tsum_congr fun k => by congr 1; ring)
        · rw [tsum_eq_zero_of_not_summable hsum, ENNReal.ofReal_zero]; exact zero_le
      refine htsum.trans_eq (tsum_congr fun k => ?_)
      rw [hk_eq k, neg_sq, Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, Real.rpow_two, sq_abs]
    have hofReal_le : ENNReal.ofReal (∫ s in Set.Ioc (0 : ℝ≥0) (min r (τ ω)),
          c ^ 2 * ∑' k : ℕ, ((∫ x : E, σ s ω k x * φ x) -
            cylElemIntegrand u (2 ^ m) K coeff s ω k) ^ 2 ∂nnvolume) ≤
        ∫⁻ s in Set.Ioc (0 : ℝ≥0) (min r (τ ω)),
          ENNReal.ofReal (c ^ 2 * ∑' k : ℕ, ((∫ x : E, σ s ω k x * φ x) -
            cylElemIntegrand u (2 ^ m) K coeff s ω k) ^ 2) ∂nnvolume := by
      by_cases hint : IntegrableOn (fun s => c ^ 2 * ∑' k : ℕ, ((∫ x : E, σ s ω k x * φ x) -
          cylElemIntegrand u (2 ^ m) K coeff s ω k) ^ 2) (Set.Ioc 0 (min r (τ ω))) nnvolume
      · exact le_of_eq (ofReal_integral_eq_lintegral_ofReal hint
          (.of_forall fun _ => mul_nonneg (sq_nonneg c) (tsum_nonneg fun _ => sq_nonneg _)))
      · rw [integral_undef hint, ENNReal.ofReal_zero]; exact zero_le
    calc ENNReal.ofReal (c ^ 2 * cylindricalBracket (fun s ω k => (∫ x : E, σ s ω k x * φ x) -
            cylElemIntegrand u (2 ^ m) K coeff s ω k) (min r (τ ω)) ω)
        = ENNReal.ofReal (∫ s in Set.Ioc (0 : ℝ≥0) (min r (τ ω)),
            c ^ 2 * ∑' k : ℕ, ((∫ x : E, σ s ω k x * φ x) -
              cylElemIntegrand u (2 ^ m) K coeff s ω k) ^ 2 ∂nnvolume) := by
          rw [cylindricalBracket_apply, integral_const_mul]
      _ ≤ ∫⁻ s in Set.Ioc (0 : ℝ≥0) (min r (τ ω)),
            ENNReal.ofReal (c ^ 2 * ∑' k : ℕ, ((∫ x : E, σ s ω k x * φ x) -
              cylElemIntegrand u (2 ^ m) K coeff s ω k) ^ 2) ∂nnvolume := hofReal_le
      _ ≤ ∫⁻ s in Set.Ioc (0 : ℝ≥0) (min r (τ ω)),
            ∑' k : ℕ, ‖∫ y : E, (H s ω k y - F s ω k y) * (c * η y)‖ₑ ^ (2 : ℝ) ∂nnvolume :=
          lintegral_mono_ae hdual_ae
      _ ≤ ∫⁻ s in Set.Ioc (0 : ℝ≥0) T,
            ∑' k : ℕ, ‖∫ y : E, (H s ω k y - F s ω k y) * (c * η y)‖ₑ ^ (2 : ℝ) ∂nnvolume :=
          lintegral_mono_set hsub_T
  have hHF_am (k : ℕ) : AEStronglyMeasurable
      (fun q : ℝ≥0 × Ω × E => H q.1 q.2.1 k q.2.2 - F q.1 q.2.1 k q.2.2)
      (nnvolume.prod (P.prod volume)) :=
    (spatialElemField_joint_stronglyMeasurable (u := u) (N := 2 ^ m) (K := K) (h := h) (S := S)
      (a := a) (fun j _ k _ α _ => (ha_sm j k α).mono (ℱ.le _)) k).aestronglyMeasurable.sub
      (stopped_besselPotential_lp_props hp hτ hτT hG_joint hG_sec hG_fin k).1
  have hK_am : AEStronglyMeasurable (fun q : ℝ≥0 × E => c * η q.2)
      ((nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)).prod volume) :=
    ((continuous_const.mul hη_cont).comp continuous_snd).aestronglyMeasurable
  rw [hlhs_eq, hcomp.2.2]
  exact hrhs_le.trans (lintegral_enorm_ell2_pair_sq_le hp hK_am
    (fun _ _ => hη_L1) (fun _ _ y => hη_bdd y) hHF_am)

/-- Almost-sure pathwise subtraction linearity of `I` on `[0, T]` stopped at `τ`. -/
private theorem ae_cylWienerIntegral_sub_stopped_all {T : ℝ≥0} {p δ : ℝ}
    (hp : 2 ≤ p) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℝ≥0))) (hτT : ∀ ω, τ ω ≤ T)
    {β : ℕ → ℝ≥0 → Ω → ℝ} (hβ : IsCylindricalPreBrownian ℱ β P)
    (hβ_cont : ∀ k ω, Continuous (fun s => β k s ω))
    {σ : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {I : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ≥0 → Ω → ℝ}
    (hI : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      IsCylindricalWienerIntegral ℱ P T β (fun s ω k => ∫ x, σ s ω k x * φ x) (I φ))
    (hσ_loc : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∀ s ≤ T, ∀ ω, ∀ k : ℕ, Integrable (fun x => σ s ω k x * φ x) volume)
    (hG_joint : ∀ k, AEStronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => besselPotentialOp δ (σ q.1 q.2.1 k) q.2.2)
      (nnvolume.prod (P.prod volume)))
    (hG_sec : ∀ s ω k, AEStronglyMeasurable (besselPotentialOp δ (σ s ω k)) volume)
    (hG_fin : ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) (τ ω),
      ∫⁻ x, (∑' k : ℕ, ‖besselPotentialOp δ (σ s ω k) x‖ₑ ^ (2 : ℝ)) ^ (p / 2)
        ∂volume ∂nnvolume ∂P < ⊤)
    (hσ_ae : ∀ᵐ ω ∂P, ∀ᵐ s ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) (τ ω))),
      ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, ∀ k : ℕ,
        Integrable (fun y => besselKernel δ (x - y) * σ s ω k y) volume)
    {m K : ℕ → ℕ} {h : ℕ → ℝ} {S : ℕ → Finset (Fin d → ℤ)}
    {a : ℕ → ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ}
    (hh : ∀ n, 0 < h n)
    (ha_sm : ∀ n j k α, StronglyMeasurable[ℱ (dyadicTimeGrid T (m n) j)]
      (fun ω => a n j ω k α))
    (ha_bdd : ∀ n, ∃ M : ℝ, ∀ j ω k α, |a n j ω k α| ≤ M)
    (happ : Tendsto (fun n => ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T,
      ∫⁻ y : EuclideanSpace ℝ (Fin d),
        (∑' k : ℕ, ‖spatialElemField (dyadicTimeGrid T (m n)) (2 ^ (m n)) (K n) (h n)
          (S n) (a n) s ω k y - (Set.Ioc (0 : ℝ≥0) (τ ω)).indicator
            (fun s => besselPotentialOp δ (σ s ω k) y) s‖ₑ ^ (2 : ℝ)) ^ (p / 2)
          ∂volume ∂nnvolume ∂P) atTop (𝓝 0))
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ₁ : ContDiff ℝ (⊤ : ℕ∞) φ₁) (hc₁ : HasCompactSupport φ₁)
    (hφ₂ : ContDiff ℝ (⊤ : ℕ∞) φ₂) (hc₂ : HasCompactSupport φ₂) :
    ∀ᵐ ω ∂P, ∀ r ≤ T,
      I φ₁ (min r (τ ω)) ω - I φ₂ (min r (τ ω)) ω =
        I (fun x => φ₁ x - φ₂ x) (min r (τ ω)) ω := by
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let E := EuclideanSpace ℝ (Fin d)
  let φ₁₂ : E → ℝ := fun x => φ₁ x - φ₂ x
  have hφ₁₂ : ContDiff ℝ (⊤ : ℕ∞) φ₁₂ := hφ₁.sub hφ₂
  have hc₁₂ : HasCompactSupport φ₁₂ := hc₁.sub hc₂
  have hbounds (φ : E → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
      ∃ K₁ K₂ : ℝ,
        (∫⁻ y : E, ‖(1 : ℝ) * (besselDualityKernel δ ⋆ fun z => 2 * φ z - Δ φ z) y‖ₑ ∂volume ≤
          ENNReal.ofReal K₁) ∧
        (∀ y : E, ‖(1 : ℝ) * (besselDualityKernel δ ⋆ fun z => 2 * φ z - Δ φ z) y‖ₑ ≤
          ENNReal.ofReal K₂) := by
    have hcont : Continuous (fun z : E => 2 * φ z - Δ φ z) :=
      (continuous_const.mul hφ.continuous).sub (hφ.of_le (by simp)).continuous_laplacian
    have hcs : HasCompactSupport (fun z : E => 2 * φ z - Δ φ z) := hc.mul_left.sub hc.laplacian
    obtain ⟨M, hM⟩ := hcont.bounded_above_of_compact_support hcs
    have hM' : ∀ z : E, |2 * φ z - Δ φ z| ≤ M := fun z => by simpa [Real.norm_eq_abs] using hM z
    have hb := besselDualityKernel_conv_bounds hδ0 hδ1
      (hcont.integrable_of_hasCompactSupport hcs) hM'
    exact ⟨_, _, by simpa only [one_mul] using hb.2.1, fun y => by
      simpa only [one_mul, Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal (hb.2.2 y)⟩
  obtain ⟨K₁₁, K₂₁, hL₁₁, hB₂₁⟩ := hbounds φ₁ hφ₁ hc₁
  obtain ⟨K₁₂, K₂₂, hL₁₂, hB₂₂⟩ := hbounds φ₂ hφ₂ hc₂
  obtain ⟨K₁₃, K₂₃, hL₁₃, hB₂₃⟩ := hbounds φ₁₂ hφ₁₂ hc₁₂
  have hτ_m : Measurable τ := measurable_of_isStoppingTime hτ
  have hat_r (r : ℝ≥0) (hrT : r ≤ T) :
      ∀ᵐ ω ∂P, I φ₁ (min r (τ ω)) ω - I φ₂ (min r (τ ω)) ω = I φ₁₂ (min r (τ ω)) ω := by
    let E_err (n : ℕ) : ℝ≥0∞ := ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E,
      (∑' k : ℕ, ‖spatialElemField (dyadicTimeGrid T (m n)) (2 ^ (m n)) (K n) (h n)
        (S n) (a n) s ω k y - (Set.Ioc (0 : ℝ≥0) (τ ω)).indicator
          (fun s => besselPotentialOp δ (σ s ω k) y) s‖ₑ ^ (2 : ℝ)) ^ (p / 2)
        ∂volume ∂nnvolume ∂P
    have hbound (n : ℕ) :
        ∫⁻ ω, ‖(I φ₁ (min r (τ ω)) ω - I φ₂ (min r (τ ω)) ω) -
            I φ₁₂ (min r (τ ω)) ω‖ₑ ^ (2 : ℝ) ∂P ≤
          4 * (ENNReal.ofReal K₁₁ * (ENNReal.ofReal ((T : ℝ) * K₁₁) ^ (p / 2 - 1) *
              ENNReal.ofReal K₂₁ * E_err n) ^ (2 / p) +
            ENNReal.ofReal K₁₂ * (ENNReal.ofReal ((T : ℝ) * K₁₂) ^ (p / 2 - 1) *
              ENNReal.ofReal K₂₂ * E_err n) ^ (2 / p) +
            ENNReal.ofReal K₁₃ * (ENNReal.ofReal ((T : ℝ) * K₁₃) ^ (p / 2 - 1) *
              ENNReal.ofReal K₂₃ * E_err n) ^ (2 / p)) := by
      let J (φ : E → ℝ) : ℝ≥0 → Ω → ℝ := cylElemIntegral β (dyadicTimeGrid T (m n))
        (2 ^ (m n)) (K n) (fun i ω k => ∫ y : E,
          (∑ α ∈ S n, (spatialBox (h n) α).indicator (fun _ => a n i ω k α) y) *
            (besselDualityKernel δ ⋆ fun z => 2 * φ z - Δ φ z) y)
      have hpt (ω : Ω) :
          ‖(I φ₁ (min r (τ ω)) ω - I φ₂ (min r (τ ω)) ω) - I φ₁₂ (min r (τ ω)) ω‖ₑ ^ (2 : ℝ) ≤
            4 * (‖(1 : ℝ) * (I φ₁ (min r (τ ω)) ω - J φ₁ (min r (τ ω)) ω)‖ₑ ^ (2 : ℝ) +
              ‖(1 : ℝ) * (I φ₂ (min r (τ ω)) ω - J φ₂ (min r (τ ω)) ω)‖ₑ ^ (2 : ℝ) +
              ‖(1 : ℝ) * (I φ₁₂ (min r (τ ω)) ω - J φ₁₂ (min r (τ ω)) ω)‖ₑ ^ (2 : ℝ)) := by
        have hJ_sub := cylElemIntegral_besselDuality_sub T hδ0 hδ1 (hh n) (m n) (K n) (S n) (a n)
          β hφ₁ hc₁ hφ₂ hc₂ (min r (τ ω)) ω
        have hrew : (I φ₁ (min r (τ ω)) ω - I φ₂ (min r (τ ω)) ω) - I φ₁₂ (min r (τ ω)) ω =
            (I φ₁ (min r (τ ω)) ω - J φ₁ (min r (τ ω)) ω) +
              (-(I φ₂ (min r (τ ω)) ω - J φ₂ (min r (τ ω)) ω) +
                -(I φ₁₂ (min r (τ ω)) ω - J φ₁₂ (min r (τ ω)) ω)) := by
          dsimp only [φ₁₂, J] at hJ_sub ⊢; linarith only [hJ_sub]
        rw [hrew]
        have htri := (eNorm_add_le (I φ₁ (min r (τ ω)) ω - J φ₁ (min r (τ ω)) ω)
          (-(I φ₂ (min r (τ ω)) ω - J φ₂ (min r (τ ω)) ω) +
            -(I φ₁₂ (min r (τ ω)) ω - J φ₁₂ (min r (τ ω)) ω))).trans
          (add_le_add_right (eNorm_add_le (-(I φ₂ (min r (τ ω)) ω - J φ₂ (min r (τ ω)) ω))
            (-(I φ₁₂ (min r (τ ω)) ω - J φ₁₂ (min r (τ ω)) ω))) _)
        simp only [eNorm_neg, one_mul] at htri ⊢
        set a₁ := ‖I φ₁ (min r (τ ω)) ω - J φ₁ (min r (τ ω)) ω‖ₑ
        set a₂ := ‖I φ₂ (min r (τ ω)) ω - J φ₂ (min r (τ ω)) ω‖ₑ
        set a₃ := ‖I φ₁₂ (min r (τ ω)) ω - J φ₁₂ (min r (τ ω)) ω‖ₑ
        calc _ ≤ (a₁ + (a₂ + a₃)) ^ (2 : ℝ) := ENNReal.rpow_le_rpow htri zero_le_two
          _ ≤ 2 * (a₁ ^ (2 : ℝ) + (a₂ + a₃) ^ (2 : ℝ)) := enorm_add_sq_le _ _
          _ ≤ 2 * (a₁ ^ (2 : ℝ) + 2 * (a₂ ^ (2 : ℝ) + a₃ ^ (2 : ℝ))) := by
              gcongr; exact enorm_add_sq_le _ _
          _ ≤ 4 * (a₁ ^ (2 : ℝ) + a₂ ^ (2 : ℝ) + a₃ ^ (2 : ℝ)) := by
              have h1 : 2 * (a₁ ^ (2 : ℝ) + 2 * (a₂ ^ (2 : ℝ) + a₃ ^ (2 : ℝ))) =
                2 * a₁ ^ (2 : ℝ) + (4 * a₂ ^ (2 : ℝ) + 4 * a₃ ^ (2 : ℝ)) := by ring
              have h2 : 4 * (a₁ ^ (2 : ℝ) + a₂ ^ (2 : ℝ) + a₃ ^ (2 : ℝ)) =
                4 * a₁ ^ (2 : ℝ) + (4 * a₂ ^ (2 : ℝ) + 4 * a₃ ^ (2 : ℝ)) := by ring
              rw [h1, h2]; gcongr; norm_num
      have hb1 := lintegral_enorm_sub_cylElem_stopped_le (K := K n) (S := S n) hrT hp hδ0 hδ1 hτ
        hτT hβ hβ_cont hI hσ_loc hG_joint hG_sec hG_fin hσ_ae (hh n) (ha_sm n) (ha_bdd n) hφ₁ hc₁
        hL₁₁ hB₂₁
      have hb2 := lintegral_enorm_sub_cylElem_stopped_le (K := K n) (S := S n) hrT hp hδ0 hδ1 hτ
        hτT hβ hβ_cont hI hσ_loc hG_joint hG_sec hG_fin hσ_ae (hh n) (ha_sm n) (ha_bdd n) hφ₂ hc₂
        hL₁₂ hB₂₂
      have hb3 := lintegral_enorm_sub_cylElem_stopped_le (K := K n) (S := S n) hrT hp hδ0 hδ1 hτ
        hτT hβ hβ_cont hI hσ_loc hG_joint hG_sec hG_fin hσ_ae (hh n) (ha_sm n) (ha_bdd n) hφ₁₂ hc₁₂
        hL₁₃ hB₂₃
      let dF (φ : E → ℝ) (ω : Ω) : ℝ≥0∞ :=
        ‖(1 : ℝ) * (I φ (min r (τ ω)) ω - J φ (min r (τ ω)) ω)‖ₑ ^ (2 : ℝ)
      have hdF_am (φ : E → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
          AEMeasurable (dF φ) P := by
        have hJ_u : StronglyMeasurable (fun q : ℝ≥0 × Ω => J φ q.1 q.2) :=
          stronglyMeasurable_uncurry_of_continuous (fun s => (stronglyAdapted_cylElemIntegral hβ
            ((dyadicTimeGrid_monotone T (m n)).monotoneOn _) (fun i _ k _ => by
              rw [funext fun ω => (boxSum_besselDuality_twoSubLap hδ0 hδ1 (hh n) (S n)
                (fun α => a n i ω k α) hφ hc).2]
              exact Finset.stronglyMeasurable_fun_sum (S n) fun α _ =>
                (ha_sm n i k α).mul_const _) s).mono (ℱ.le s))
            (fun ω => continuous_cylElemIntegral (fun k => hβ_cont k ω))
        have hJ_am : AEStronglyMeasurable (fun ω => J φ (min r (τ ω)) ω) P :=
          (hJ_u.comp_measurable
            ((measurable_const.min hτ_m).prodMk measurable_id)).aestronglyMeasurable
        have hI_am := aestronglyMeasurable_stopped_cylWiener_at hrT hτ (hI φ hφ hc)
        exact (aestronglyMeasurable_const.mul (hI_am.sub hJ_am)).eNorm.pow_const (2 : ℝ)
      calc ∫⁻ ω, ‖(I φ₁ (min r (τ ω)) ω - I φ₂ (min r (τ ω)) ω) -
              I φ₁₂ (min r (τ ω)) ω‖ₑ ^ (2 : ℝ) ∂P
          ≤ ∫⁻ ω, 4 * (dF φ₁ ω + dF φ₂ ω + dF φ₁₂ ω) ∂P := lintegral_mono hpt
        _ = 4 * ∫⁻ ω, (dF φ₁ ω + dF φ₂ ω + dF φ₁₂ ω) ∂P := lintegral_const_mul' _ _ (by norm_num)
        _ = 4 * ((∫⁻ ω, dF φ₁ ω ∂P) + (∫⁻ ω, dF φ₂ ω ∂P) + (∫⁻ ω, dF φ₁₂ ω ∂P)) := by
            rw [lintegral_add_right' _ (hdF_am φ₁₂ hφ₁₂ hc₁₂),
              lintegral_add_left' (hdF_am φ₁ hφ₁ hc₁)]
        _ ≤ _ := by gcongr
    have hterm_lim (K₁ K₂ : ℝ) : Tendsto (fun n => ENNReal.ofReal K₁ *
        (ENNReal.ofReal ((T : ℝ) * K₁) ^ (p / 2 - 1) * ENNReal.ofReal K₂ * E_err n) ^ (2 / p))
        atTop (𝓝 0) := by
      have h2p : 0 < 2 / p := by positivity
      have hfin : ENNReal.ofReal ((T : ℝ) * K₁) ^ (p / 2 - 1) * ENNReal.ofReal K₂ ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)
          ENNReal.ofReal_ne_top
      have hmul := ENNReal.Tendsto.const_mul happ (Or.inr hfin)
      rw [mul_zero] at hmul
      have hrp := (ENNReal.continuous_rpow_const (y := 2 / p)).continuousAt.tendsto.comp hmul
      simp only [Function.comp_def, ENNReal.zero_rpow_of_pos h2p] at hrp
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hrp (Or.inr ENNReal.ofReal_ne_top)
    have hrhs_lim : Tendsto (fun n => 4 * (ENNReal.ofReal K₁₁ * (ENNReal.ofReal ((T : ℝ) * K₁₁) ^
        (p / 2 - 1) * ENNReal.ofReal K₂₁ * E_err n) ^ (2 / p) +
      ENNReal.ofReal K₁₂ * (ENNReal.ofReal ((T : ℝ) * K₁₂) ^ (p / 2 - 1) *
        ENNReal.ofReal K₂₂ * E_err n) ^ (2 / p) +
      ENNReal.ofReal K₁₃ * (ENNReal.ofReal ((T : ℝ) * K₁₃) ^ (p / 2 - 1) *
        ENNReal.ofReal K₂₃ * E_err n) ^ (2 / p))) atTop (𝓝 0) := by
      have hsum := ((hterm_lim K₁₁ K₂₁).add (hterm_lim K₁₂ K₂₂)).add (hterm_lim K₁₃ K₂₃)
      simpa only [add_zero, mul_zero] using ENNReal.Tendsto.const_mul hsum (Or.inr (by norm_num))
    have hzero : ∫⁻ ω, ‖(I φ₁ (min r (τ ω)) ω - I φ₂ (min r (τ ω)) ω) -
        I φ₁₂ (min r (τ ω)) ω‖ₑ ^ (2 : ℝ) ∂P = 0 :=
      le_antisymm (ge_of_tendsto' hrhs_lim hbound) bot_le
    have hae0 := (lintegral_eq_zero_iff' ((((aestronglyMeasurable_stopped_cylWiener_at hrT hτ
      (hI φ₁ hφ₁ hc₁)).sub (aestronglyMeasurable_stopped_cylWiener_at hrT hτ (hI φ₂ hφ₂ hc₂))).sub
      (aestronglyMeasurable_stopped_cylWiener_at hrT hτ
        (hI φ₁₂ hφ₁₂ hc₁₂))).eNorm.pow_const 2)).mp hzero
    filter_upwards [hae0] with ω hω
    refine sub_eq_zero.mp (eNorm_eq_zero.mp (by_contra fun hne =>
      (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hne) eNorm_ne_top).ne' hω))
  have hgrid_all : ∀ᵐ ω ∂P, ∀ (n k : ℕ),
      I φ₁ (min (min ((k : ℝ≥0) / (2 : ℝ≥0) ^ n) T) (τ ω)) ω -
        I φ₂ (min (min ((k : ℝ≥0) / (2 : ℝ≥0) ^ n) T) (τ ω)) ω =
      I φ₁₂ (min (min ((k : ℝ≥0) / (2 : ℝ≥0) ^ n) T) (τ ω)) ω :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun k => hat_r _ (min_le_right _ _)
  filter_upwards [hgrid_all, (hI φ₁ hφ₁ hc₁).2.1, (hI φ₂ hφ₂ hc₂).2.1, (hI φ₁₂ hφ₁₂ hc₁₂).2.1]
    with ω hω hC1 hC2 hC12 r hrT
  have hmin_cont : Continuous (fun s : ℝ≥0 => min s (τ ω)) := continuous_id.min continuous_const
  have hmaps : Set.MapsTo (fun s : ℝ≥0 => min s (τ ω)) (Set.Icc 0 T) (Set.Icc 0 T) :=
    fun s hs => ⟨zero_le, (min_le_left s (τ ω)).trans hs.2⟩
  have hcL : ContinuousOn (fun s => I φ₁ (min s (τ ω)) ω - I φ₂ (min s (τ ω)) ω) (Set.Icc 0 T) :=
    (hC1.comp hmin_cont.continuousOn hmaps).sub (hC2.comp hmin_cont.continuousOn hmaps)
  have hcR : ContinuousOn (fun s => I φ₁₂ (min s (τ ω)) ω) (Set.Icc 0 T) :=
    hC12.comp hmin_cont.continuousOn hmaps
  have hmem : ∀ n, min ((Nat.floor ((r : ℝ) * (2 : ℝ) ^ n) : ℝ≥0) / (2 : ℝ≥0) ^ n) T ∈
      Set.Icc (0 : ℝ≥0) T := fun _ => ⟨zero_le, min_le_right _ _⟩
  have hL := (hcL r ⟨zero_le, hrT⟩).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_dyadicFloor_min hrT)
      (.of_forall hmem))
  have hR' := (hcR r ⟨zero_le, hrT⟩).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_dyadicFloor_min hrT)
      (.of_forall hmem))
  exact tendsto_nhds_unique hL (hR'.congr fun n => (hω n _).symm)

private lemma enorm_weakTimeAvgOp_sub_sq_le {t : ℝ≥0} (M : ℕ) {F G : ℕ → ℝ≥0 → ℝ}
    (hF : ∀ j ≤ M + 1, ContinuousOn (F j) (Set.Icc (0 : ℝ≥0) t))
    (hG : ∀ j ≤ M + 1, ContinuousOn (G j) (Set.Icc (0 : ℝ≥0) t)) :
    ‖weakTimeAvgOp t M F - weakTimeAvgOp t M G‖ₑ ^ (2 : ℝ) ≤
      2 * (‖(1 : ℝ) * (F (M + 1) t - G (M + 1) t)‖ₑ ^ (2 : ℝ) +
        ENNReal.ofReal (t : ℝ) * ∑ j ∈ range (M + 1),
          ∫⁻ r in Set.Ioc (weakTimeGrid t M j) (weakTimeGrid t M (j + 1)),
            ‖(((M + 1 : ℕ) : ℝ) / (t : ℝ)) *
              ((F (j + 1) r - F j r) - (G (j + 1) r - G j r))‖ₑ ^ (2 : ℝ) ∂nnvolume) := by
  let cM : ℝ := ((M + 1 : ℕ) : ℝ) / (t : ℝ)
  let D (j : ℕ) (r : ℝ≥0) : ℝ := cM * ((F (j + 1) r - F j r) - (G (j + 1) r - G j r))
  have hF_int (j : ℕ) (hj : j ≤ M + 1) : IntegrableOn (F j) (Set.Ioc (0 : ℝ≥0) t) nnvolume :=
    (hF j hj).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hG_int (j : ℕ) (hj : j ≤ M + 1) : IntegrableOn (G j) (Set.Ioc (0 : ℝ≥0) t) nnvolume :=
    (hG j hj).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [← weakTimeAvgOp_sub hF_int hG_int, weakTimeAvgOp_def]
  have hsum_rew :
      (∑ j ∈ range (M + 1), cM *
        ∫ r in Set.Ioc (weakTimeGrid t M j) (weakTimeGrid t M (j + 1)),
          ((F (j + 1) r - G (j + 1) r) - (F j r - G j r)) ∂nnvolume) =
      ∑ j ∈ range (M + 1),
        ∫ r in Set.Ioc (weakTimeGrid t M j) (weakTimeGrid t M (j + 1)), D j r ∂nnvolume := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← integral_const_mul]
    exact setIntegral_congr_ae measurableSet_Ioc (.of_forall fun r _ => by dsimp only [D]; ring)
  let I (j : ℕ) : Set ℝ≥0 := Set.Ioc (weakTimeGrid t M j) (weakTimeGrid t M (j + 1))
  let g (r : ℝ≥0) : ℝ≥0∞ := ∑ j ∈ range (M + 1), (I j).indicator (fun r => ‖D j r‖ₑ) r
  have hg_disj : Set.Pairwise (range (M + 1) : Set ℕ) fun i j => Disjoint (I i) (I j) := by
    intro i _ j _ hij; rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact Set.disjoint_left.mpr fun r hri hrj =>
        not_lt.mpr (hri.2.trans (weakTimeGrid_mono t M (Nat.succ_le_of_lt hlt))) hrj.1
    · exact Set.disjoint_left.mpr fun r hri hrj =>
        not_lt.mpr (hrj.2.trans (weakTimeGrid_mono t M (Nat.succ_le_of_lt hlt))) hri.1
  have hg_sq (r : ℝ≥0) : (g r) ^ (2 : ℝ) =
      ∑ j ∈ range (M + 1), (I j).indicator (fun r => ‖D j r‖ₑ ^ (2 : ℝ)) r := by
    by_cases hex : ∃ j ∈ range (M + 1), r ∈ I j
    · obtain ⟨j₀, hj₀, hr₀⟩ := hex
      have hne0 : ∀ j ∈ range (M + 1), j ≠ j₀ → r ∉ I j :=
        fun j hj hne hrj => Set.disjoint_left.1 (hg_disj hj₀ hj hne.symm) hr₀ hrj
      have h1 : g r = ‖D j₀ r‖ₑ := by
        dsimp only [g]
        rw [Finset.sum_eq_single j₀ (fun j hj hne => Set.indicator_of_notMem (hne0 j hj hne) _)
          (fun h => absurd hj₀ h), Set.indicator_of_mem hr₀]
      rw [h1, Finset.sum_eq_single j₀ (fun j hj hne => Set.indicator_of_notMem (hne0 j hj hne) _)
        (fun h => absurd hj₀ h), Set.indicator_of_mem hr₀]
    · push Not at hex
      have h1 : g r = 0 := Finset.sum_eq_zero fun j hj => Set.indicator_of_notMem (hex j hj) _
      rw [h1, ENNReal.zero_rpow_of_pos two_pos]
      exact (Finset.sum_eq_zero fun j hj => Set.indicator_of_notMem (hex j hj) _).symm
  have hD_am (j : ℕ) (hj : j ∈ range (M + 1)) :
      AEMeasurable ((I j).indicator (fun r => ‖D j r‖ₑ))
        (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)) := by
    have hj1 : j + 1 ≤ M + 1 := Nat.succ_le_of_lt (mem_range.mp hj)
    have hsub : I j ⊆ Set.Icc 0 t := fun r hr => ⟨zero_le, hr.2.trans (weakTimeGrid_le t M hj1)⟩
    have hc : ContinuousOn (fun r => ‖D j r‖ₑ) (I j) :=
      (continuous_eNorm.comp_continuousOn (continuousOn_const.mul
        (((hF (j + 1) hj1).sub (hF j ((Nat.le_succ j).trans hj1))).sub
          ((hG (j + 1) hj1).sub (hG j ((Nat.le_succ j).trans hj1)))))).mono hsub
    exact ((aemeasurable_indicator_iff measurableSet_Ioc).mpr
      (hc.aemeasurable measurableSet_Ioc)).mono_measure Measure.restrict_le_self
  have hsum_enorm :
      ‖∑ j ∈ range (M + 1), ∫ r in I j, D j r ∂nnvolume‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (t : ℝ) *
        ∑ j ∈ range (M + 1), ∫⁻ r in I j, ‖D j r‖ₑ ^ (2 : ℝ) ∂nnvolume := by
    have hsum_le : ‖∑ j ∈ range (M + 1), ∫ r in I j, D j r ∂nnvolume‖ₑ ≤
        ∫⁻ r in Set.Ioc (0 : ℝ≥0) t, g r ∂nnvolume := by
      refine ((eNorm_sum_le _ _).trans
        (Finset.sum_le_sum fun _ _ => eNorm_integral_le_lintegral_eNorm _)).trans_eq ?_
      dsimp only [g]; rw [lintegral_finsetSum' _ hD_am]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hsub : I j ⊆ Set.Ioc 0 t :=
        Set.Ioc_subset_Ioc zero_le (weakTimeGrid_le t M (Nat.succ_le_of_lt (mem_range.mp hj)))
      rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr hsub]
    have hmass : ∫⁻ _r in Set.Ioc (0 : ℝ≥0) t, (1 : ℝ≥0∞) ∂nnvolume ≤ ENNReal.ofReal (t : ℝ) := by
      rw [setLIntegral_const, one_mul, nnvolume_Ioc, tsub_zero, ENNReal.ofReal_coe_nnreal]
    have hg_am : AEMeasurable g (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)) :=
      Finset.aemeasurable_fun_sum (range (M + 1)) hD_am
    have hcs := lintegral_mul_rpow_le₁ (μ := nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t))
      (w := fun _ => 1) (f := g) one_le_two aemeasurable_const hg_am hmass
    simp only [one_mul, show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one] at hcs
    refine (ENNReal.rpow_le_rpow hsum_le zero_le_two).trans (hcs.trans_eq ?_)
    congr 1; simp_rw [hg_sq]
    have hsq_am (j : ℕ) (hj : j ∈ range (M + 1)) :
        AEMeasurable ((I j).indicator (fun r => ‖D j r‖ₑ ^ (2 : ℝ)))
          (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)) := by
      have hrew : (I j).indicator (fun r => ‖D j r‖ₑ ^ (2 : ℝ)) =
          fun r => ((I j).indicator (fun r => ‖D j r‖ₑ) r) ^ (2 : ℝ) := by
        ext r; by_cases hr : r ∈ I j <;> simp [hr, ENNReal.zero_rpow_of_pos two_pos]
      rw [hrew]; exact (hD_am j hj).pow_const (2 : ℝ)
    rw [lintegral_finsetSum' _ hsq_am]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hsub : I j ⊆ Set.Ioc 0 t :=
      Set.Ioc_subset_Ioc zero_le (weakTimeGrid_le t M (Nat.succ_le_of_lt (mem_range.mp hj)))
    rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr hsub]
  have htri : ‖(F (M + 1) t - G (M + 1) t) - ∑ j ∈ range (M + 1), cM *
      ∫ r in Set.Ioc (weakTimeGrid t M j) (weakTimeGrid t M (j + 1)),
        ((F (j + 1) r - G (j + 1) r) - (F j r - G j r)) ∂nnvolume‖ₑ ≤
      ‖(1 : ℝ) * (F (M + 1) t - G (M + 1) t)‖ₑ +
      ‖∑ j ∈ range (M + 1),
        ∫ r in Set.Ioc (weakTimeGrid t M j) (weakTimeGrid t M (j + 1)), D j r ∂nnvolume‖ₑ := by
    rw [hsum_rew, one_mul]; exact eNorm_sub_le
  exact (ENNReal.rpow_le_rpow htri zero_le_two).trans
    ((enorm_add_sq_le _ _).trans (by gcongr))

/-- **Term 1 bound**: uniform-in-`(r_idx, M)` `L²(P)` control of `weakTimeAvgOp` of `I` minus
`weakTimeAvgOp` of the stopped elementary approximation `J_n`. -/
theorem term1_weakTimeAvg_sub_elem_le {T t : ℝ≥0} (ht0 : 0 < t) (htT : t ≤ T)
    {p δ ε C_χ α_χ : ℝ} (hp : 2 ≤ p) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {χ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hχ : IsHeatCutoffSeq ψ (ε / 2) ((T : ℝ) + 2 * ε) C_χ α_χ χ)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℝ≥0))) (hτT : ∀ ω, τ ω ≤ T)
    {β : ℕ → ℝ≥0 → Ω → ℝ} (hβ : IsCylindricalPreBrownian ℱ β P)
    (hβ_cont : ∀ k ω, Continuous (fun s => β k s ω))
    {σ : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {I : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ≥0 → Ω → ℝ}
    (hI : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      IsCylindricalWienerIntegral ℱ P T β (fun s ω k => ∫ x, σ s ω k x * φ x) (I φ))
    (hσ_loc : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∀ s ≤ T, ∀ ω, ∀ k : ℕ, Integrable (fun x => σ s ω k x * φ x) volume)
    (hG_joint : ∀ k, AEStronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => besselPotentialOp δ (σ q.1 q.2.1 k) q.2.2)
      (nnvolume.prod (P.prod volume)))
    (hG_sec : ∀ s ω k, AEStronglyMeasurable (besselPotentialOp δ (σ s ω k)) volume)
    (hG_fin : ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) (τ ω),
      ∫⁻ x, (∑' k : ℕ, ‖besselPotentialOp δ (σ s ω k) x‖ₑ ^ (2 : ℝ)) ^ (p / 2)
        ∂volume ∂nnvolume ∂P < ⊤)
    (hσ_ae : ∀ᵐ ω ∂P, ∀ᵐ s ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) (τ ω))),
      ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, ∀ k : ℕ,
        Integrable (fun y => besselKernel δ (x - y) * σ s ω k y) volume)
    {m K : ℕ → ℕ} {h : ℕ → ℝ} {S : ℕ → Finset (Fin d → ℤ)}
    {a : ℕ → ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ}
    (hh : ∀ n, 0 < h n)
    (ha_sm : ∀ n j k α, StronglyMeasurable[ℱ (dyadicTimeGrid T (m n) j)]
      (fun ω => a n j ω k α))
    (ha_bdd : ∀ n, ∃ M : ℝ, ∀ j ω k α, |a n j ω k α| ≤ M)
    (happ : Tendsto (fun n => ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T,
      ∫⁻ y : EuclideanSpace ℝ (Fin d),
        (∑' k : ℕ, ‖spatialElemField (dyadicTimeGrid T (m n)) (2 ^ (m n)) (K n) (h n)
          (S n) (a n) s ω k y - (Set.Ioc (0 : ℝ≥0) (τ ω)).indicator
            (fun s => besselPotentialOp δ (σ s ω k) y) s‖ₑ ^ (2 : ℝ)) ^ (p / 2)
          ∂volume ∂nnvolume ∂P) atTop (𝓝 0))
    (n r_idx M : ℕ) :
    let E := EuclideanSpace ℝ (Fin d)
    let φ : ℕ → E → ℝ := fun j x =>
      χ r_idx x * (heatKernel ((t : ℝ) - (weakTimeGrid t M j : ℝ) + ε) ⋆ ψ) x
    let J (ψ₀ : E → ℝ) : ℝ≥0 → Ω → ℝ := cylElemIntegral β (dyadicTimeGrid T (m n))
      (2 ^ (m n)) (K n) (fun i ω k => ∫ y : E,
        (∑ α ∈ S n, (spatialBox (h n) α).indicator (fun _ => a n i ω k α) y) *
          (besselDualityKernel δ ⋆ fun z => 2 * ψ₀ z - Δ ψ₀ z) y)
    let I_R : ℝ := ∫ z : E, |besselDualityKernel δ z|
    let I_G : ℝ := ∫ z : E, Real.exp (-α_χ * ‖z‖ ^ 2)
    let K₁ : ℝ := 3 * C_χ * I_R * I_G
    let K₂ : ℝ := 3 * C_χ * I_R
    ∫⁻ ω, ‖weakTimeAvgOp t M (fun j r => I (φ j) (min r (τ ω)) ω) -
        weakTimeAvgOp t M (fun j r => J (φ j) (min r (τ ω)) ω)‖ₑ ^ (2 : ℝ) ∂P ≤
      2 * (1 + ENNReal.ofReal ((t : ℝ) ^ 2)) *
        (ENNReal.ofReal K₁ *
          (ENNReal.ofReal ((T : ℝ) * K₁) ^ (p / 2 - 1) * ENNReal.ofReal K₂ *
            ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E,
              (∑' k : ℕ, ‖spatialElemField (dyadicTimeGrid T (m n)) (2 ^ (m n)) (K n) (h n)
                (S n) (a n) s ω k y - (Set.Ioc (0 : ℝ≥0) (τ ω)).indicator
                  (fun s => besselPotentialOp δ (σ s ω k) y) s‖ₑ ^ (2 : ℝ)) ^ (p / 2)
                ∂volume ∂nnvolume ∂P) ^ (2 / p)) := by
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  intro E φ J I_R I_G K₁ K₂
  have hCχ : 0 < C_χ := hχ.1
  have hαχ : 0 < α_χ := hχ.2.1
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr ht0
  have hIR_nn : 0 ≤ I_R := integral_nonneg fun _ => abs_nonneg _
  have hIG_nn : 0 ≤ I_G := integral_nonneg fun _ => (Real.exp_pos _).le
  have hG_int : Integrable (fun z : E => Real.exp (-α_χ * ‖z‖ ^ 2)) volume :=
    integrable_exp_neg_mul_norm_sq hαχ
  have hu_mem (j : ℕ) (hj : j ≤ M + 1) :
      (t : ℝ) - (weakTimeGrid t M j : ℝ) + ε ∈ Set.Icc (ε / 2) ((T : ℝ) + 2 * ε) := by
    have h1 : (weakTimeGrid t M j : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr (weakTimeGrid_le t M hj)
    have h2 : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr htT
    have h3 : (0 : ℝ) ≤ (weakTimeGrid t M j : ℝ) := NNReal.coe_nonneg _
    exact ⟨by linarith only [h1, hε], by linarith only [h2, h3, hε]⟩
  have hφ_sm (j : ℕ) (hj : j ≤ M + 1) : ContDiff ℝ (⊤ : ℕ∞) (φ j) ∧ HasCompactSupport (φ j) :=
    ⟨(hχ.2.2.2 r_idx _ (hu_mem j hj)).1, (hχ.2.2.2 r_idx _ (hu_mem j hj)).2.1⟩
  have hgauss_eta (ψ₀ : E → ℝ) (c : ℝ) (hψ₀ : ContDiff ℝ (⊤ : ℕ∞) ψ₀) (hc₀ : HasCompactSupport ψ₀)
      (hbd : ∀ z : E, |c * (2 * ψ₀ z - Δ ψ₀ z)| ≤ 3 * C_χ * Real.exp (-α_χ * ‖z‖ ^ 2)) :
      (∫⁻ y : E, ‖c * (besselDualityKernel δ ⋆ fun z => 2 * ψ₀ z - Δ ψ₀ z) y‖ₑ ∂volume ≤
        ENNReal.ofReal K₁) ∧
      (∀ y : E, ‖c * (besselDualityKernel δ ⋆ fun z => 2 * ψ₀ z - Δ ψ₀ z) y‖ₑ ≤
        ENNReal.ofReal K₂) := by
    have hcont : Continuous (fun z : E => 2 * ψ₀ z - Δ ψ₀ z) :=
      (continuous_const.mul hψ₀.continuous).sub (hψ₀.of_le (by simp)).continuous_laplacian
    have hcs : HasCompactSupport (fun z : E => 2 * ψ₀ z - Δ ψ₀ z) := hc₀.mul_left.sub hc₀.laplacian
    have hcg_int : Integrable (fun z : E => c * (2 * ψ₀ z - Δ ψ₀ z)) volume :=
      (hcont.integrable_of_hasCompactSupport hcs).const_mul c
    have hcg_bd (z : E) : |c * (2 * ψ₀ z - Δ ψ₀ z)| ≤ 3 * C_χ := by
      have hexp : Real.exp (-α_χ * ‖z‖ ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖z‖])
      exact (hbd z).trans (by nlinarith [hCχ])
    have hb := besselDualityKernel_conv_bounds hδ0 hδ1 hcg_int hcg_bd
    have hconv_eq (y : E) : c * (besselDualityKernel δ ⋆ fun z => 2 * ψ₀ z - Δ ψ₀ z) y =
        (besselDualityKernel δ ⋆ fun z => c * (2 * ψ₀ z - Δ ψ₀ z)) y := by
      simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun z => by ring)
    have hL1_g : ∫ z : E, |c * (2 * ψ₀ z - Δ ψ₀ z)| ≤ 3 * C_χ * I_G := by
      calc ∫ z : E, |c * (2 * ψ₀ z - Δ ψ₀ z)|
          ≤ ∫ z : E, 3 * C_χ * Real.exp (-α_χ * ‖z‖ ^ 2) :=
            integral_mono hcg_int.norm (hG_int.const_mul (3 * C_χ)) hbd
        _ = 3 * C_χ * I_G := integral_const_mul _ _
    refine ⟨?_, fun y => ?_⟩
    · simp_rw [hconv_eq]
      refine hb.2.1.trans (ENNReal.ofReal_le_ofReal ?_)
      dsimp only [K₁]
      calc I_R * ∫ z : E, |c * (2 * ψ₀ z - Δ ψ₀ z)|
          ≤ I_R * (3 * C_χ * I_G) := mul_le_mul_of_nonneg_left hL1_g hIR_nn
        _ = 3 * C_χ * I_R * I_G := by ring
    · rw [hconv_eq, Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hb.2.2 y)
  have hlast_bd :
      (∫⁻ y : E,
        ‖(1 : ℝ) * (besselDualityKernel δ ⋆ fun z => 2 * φ (M + 1) z - Δ (φ (M + 1)) z) y‖ₑ
        ∂volume ≤ ENNReal.ofReal K₁) ∧
      (∀ y : E,
        ‖(1 : ℝ) * (besselDualityKernel δ ⋆ fun z => 2 * φ (M + 1) z - Δ (φ (M + 1)) z) y‖ₑ ≤
        ENNReal.ofReal K₂) := by
    refine hgauss_eta (φ (M + 1)) 1 (hφ_sm (M + 1) le_rfl).1 (hφ_sm (M + 1) le_rfl).2 fun z => ?_
    have hm := (hχ.2.2.2 r_idx _ (hu_mem (M + 1) le_rfl)).2.2.2.2.2.2.2 z
    have h1 := hm.2.2.2.2.1
    have h2 := hm.2.2.2.2.2.1
    rw [one_mul]
    calc |2 * φ (M + 1) z - Δ (φ (M + 1)) z|
        ≤ |2 * φ (M + 1) z| + |Δ (φ (M + 1)) z| := abs_sub _ _
      _ = 2 * |φ (M + 1) z| + |Δ (φ (M + 1)) z| := by rw [abs_mul, abs_of_pos two_pos]
      _ ≤ 2 * (C_χ * Real.exp (-α_χ * ‖z‖ ^ 2)) + C_χ * Real.exp (-α_χ * ‖z‖ ^ 2) := by
          dsimp only [φ]; linarith only [h1, h2]
      _ = 3 * C_χ * Real.exp (-α_χ * ‖z‖ ^ 2) := by ring
  let cM : ℝ := ((M + 1 : ℕ) : ℝ) / (t : ℝ)
  have hcM_pos : 0 < cM := by dsimp only [cM]; positivity
  have hstep_bd (j : ℕ) (hj : j ∈ range (M + 1)) :
      let dφ : E → ℝ := fun z => φ (j + 1) z - φ j z
      (∫⁻ y : E, ‖cM * (besselDualityKernel δ ⋆ fun z => 2 * dφ z - Δ dφ z) y‖ₑ ∂volume ≤
        ENNReal.ofReal K₁) ∧
      (∀ y : E, ‖cM * (besselDualityKernel δ ⋆ fun z => 2 * dφ z - Δ dφ z) y‖ₑ ≤
        ENNReal.ofReal K₂) := by
    have hj1 : j + 1 ≤ M + 1 := Nat.succ_le_of_lt (mem_range.mp hj)
    have hj0 : j ≤ M + 1 := (Nat.le_succ j).trans hj1
    refine hgauss_eta (fun z => φ (j + 1) z - φ j z) cM
      ((hφ_sm (j + 1) hj1).1.sub (hφ_sm j hj0).1) ((hφ_sm (j + 1) hj1).2.sub (hφ_sm j hj0).2)
      fun z => ?_
    have hlap : Δ (fun z => φ (j + 1) z - φ j z) z = Δ (φ (j + 1)) z - Δ (φ j) z :=
      ((hφ_sm (j + 1) hj1).1.of_le (by simp)).contDiffAt.laplacian_sub
        ((hφ_sm j hj0).1.of_le (by simp)).contDiffAt
    have hdiff_u : |((t : ℝ) - (weakTimeGrid t M (j + 1) : ℝ) + ε) -
        ((t : ℝ) - (weakTimeGrid t M j : ℝ) + ε)| = (t : ℝ) / ((M + 1 : ℕ) : ℝ) := by
      have hsub := weakTimeGrid_succ_sub_coe t M j
      have hrew : ((t : ℝ) - (weakTimeGrid t M (j + 1) : ℝ) + ε) -
          ((t : ℝ) - (weakTimeGrid t M j : ℝ) + ε) =
          -((weakTimeGrid t M (j + 1) : ℝ) - (weakTimeGrid t M j : ℝ)) := by ring
      rw [hrew, abs_neg, hsub, abs_of_pos (by positivity)]
    have h1 := hχ.abs_phi_sub_le r_idx (hu_mem (j + 1) hj1) (hu_mem j hj0) z
    have h2 := hχ.abs_lap_phi_sub_le r_idx (hu_mem (j + 1) hj1) (hu_mem j hj0) z
    rw [hdiff_u] at h1 h2
    rw [hlap, abs_mul, abs_of_pos hcM_pos]
    have htri : |2 * (φ (j + 1) z - φ j z) - (Δ (φ (j + 1)) z - Δ (φ j) z)| ≤
        3 * C_χ * Real.exp (-α_χ * ‖z‖ ^ 2) * ((t : ℝ) / ((M + 1 : ℕ) : ℝ)) := by
      have hab := abs_sub (2 * (φ (j + 1) z - φ j z)) (Δ (φ (j + 1)) z - Δ (φ j) z)
      rw [abs_mul (2 : ℝ), abs_of_pos (two_pos : (0 : ℝ) < 2)] at hab
      dsimp only [φ] at hab ⊢; linarith only [hab, h1, h2]
    have hcancel : cM * ((t : ℝ) / ((M + 1 : ℕ) : ℝ)) = 1 := by
      dsimp only [cM]; field_simp [ht_pos.ne']
    have hmul := mul_le_mul_of_nonneg_left htri hcM_pos.le
    calc cM * |2 * (φ (j + 1) z - φ j z) - (Δ (φ (j + 1)) z - Δ (φ j) z)|
        ≤ 3 * C_χ * Real.exp (-α_χ * ‖z‖ ^ 2) * (cM * ((t : ℝ) / ((M + 1 : ℕ) : ℝ))) := by
          linarith only [hmul]
      _ = 3 * C_χ * Real.exp (-α_χ * ‖z‖ ^ 2) := by rw [hcancel, mul_one]
  let E_j (j : ℕ) (r : ℝ≥0) (ω : Ω) : ℝ :=
    cM * (I (fun z => φ (j + 1) z - φ j z) (min r (τ ω)) ω -
      J (fun z => φ (j + 1) z - φ j z) (min r (τ ω)) ω)
  have hlin_all : ∀ᵐ ω ∂P,
      (∀ j ≤ M + 1, ContinuousOn (fun r => I (φ j) r ω) (Set.Icc 0 T)) ∧
      (∀ j ∈ range (M + 1), ∀ r ≤ T,
        I (φ (j + 1)) (min r (τ ω)) ω - I (φ j) (min r (τ ω)) ω =
          I (fun z => φ (j + 1) z - φ j z) (min r (τ ω)) ω) := by
    have hC : ∀ᵐ ω ∂P, ∀ j : ℕ, j ≤ M + 1 →
        ContinuousOn (fun r => I (φ j) r ω) (Set.Icc 0 T) :=
      ae_all_iff.mpr fun j => by
        by_cases hj : j ≤ M + 1
        · exact (hI (φ j) (hφ_sm j hj).1 (hφ_sm j hj).2).2.1.mono fun ω h _ => h
        · exact .of_forall fun _ h => absurd h hj
    have hL : ∀ᵐ ω ∂P, ∀ j : ℕ, j ∈ range (M + 1) → ∀ r ≤ T,
        I (φ (j + 1)) (min r (τ ω)) ω - I (φ j) (min r (τ ω)) ω =
          I (fun z => φ (j + 1) z - φ j z) (min r (τ ω)) ω :=
      ae_all_iff.mpr fun j => by
        by_cases hj : j ∈ range (M + 1)
        · have hj1 : j + 1 ≤ M + 1 := Nat.succ_le_of_lt (mem_range.mp hj)
          have hj0 : j ≤ M + 1 := (Nat.le_succ j).trans hj1
          exact (ae_cylWienerIntegral_sub_stopped_all hp hδ0 hδ1 hτ hτT hβ hβ_cont hI hσ_loc
            hG_joint hG_sec hG_fin hσ_ae hh ha_sm ha_bdd happ
            (hφ_sm (j + 1) hj1).1 (hφ_sm (j + 1) hj1).2
            (hφ_sm j hj0).1 (hφ_sm j hj0).2).mono fun ω h _ => h
        · exact .of_forall fun _ h => absurd h hj
    exact hC.and hL
  have hJ_sub (j : ℕ) (hj : j ∈ range (M + 1)) (r : ℝ≥0) (ω : Ω) :
      J (φ (j + 1)) r ω - J (φ j) r ω = J (fun z => φ (j + 1) z - φ j z) r ω := by
    have hj1 : j + 1 ≤ M + 1 := Nat.succ_le_of_lt (mem_range.mp hj)
    have hj0 : j ≤ M + 1 := (Nat.le_succ j).trans hj1
    exact cylElemIntegral_besselDuality_sub T hδ0 hδ1 (hh n) (m n) (K n) (S n) (a n) β
      (hφ_sm (j + 1) hj1).1 (hφ_sm (j + 1) hj1).2 (hφ_sm j hj0).1 (hφ_sm j hj0).2 r ω
  have hpt_ω : ∀ᵐ ω ∂P,
      ‖weakTimeAvgOp t M (fun j r => I (φ j) (min r (τ ω)) ω) -
        weakTimeAvgOp t M (fun j r => J (φ j) (min r (τ ω)) ω)‖ₑ ^ (2 : ℝ) ≤
      2 * (‖(1 : ℝ) * (I (φ (M + 1)) (min t (τ ω)) ω - J (φ (M + 1)) (min t (τ ω)) ω)‖ₑ ^ (2 : ℝ) +
        ENNReal.ofReal (t : ℝ) * ∑ j ∈ range (M + 1),
          ∫⁻ r in Set.Ioc (weakTimeGrid t M j) (weakTimeGrid t M (j + 1)),
            ‖E_j j r ω‖ₑ ^ (2 : ℝ) ∂nnvolume) := by
    filter_upwards [hlin_all] with ω ⟨hC, hL⟩
    have hmin_c : Continuous (fun r : ℝ≥0 => min r (τ ω)) := continuous_id.min continuous_const
    have hmaps : Set.MapsTo (fun r : ℝ≥0 => min r (τ ω)) (Set.Icc 0 t) (Set.Icc 0 T) :=
      fun r hr => ⟨zero_le, (min_le_left r (τ ω)).trans (hr.2.trans htT)⟩
    have hI_c (j : ℕ) (hj : j ≤ M + 1) :
        ContinuousOn (fun r => I (φ j) (min r (τ ω)) ω) (Set.Icc (0 : ℝ≥0) t) :=
      (hC j hj).comp hmin_c.continuousOn hmaps
    have hJ_c (j : ℕ) (_ : j ≤ M + 1) :
        ContinuousOn (fun r => J (φ j) (min r (τ ω)) ω) (Set.Icc (0 : ℝ≥0) t) := by
      have hc : Continuous (fun r => J (φ j) r ω) :=
        continuous_cylElemIntegral (fun k => hβ_cont k ω)
      exact (hc.comp hmin_c).continuousOn
    refine (enorm_weakTimeAvgOp_sub_sq_le M hI_c hJ_c).trans_eq ?_
    congr 2; congr 1
    refine Finset.sum_congr rfl fun j hj => setLIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    have hrT := (hr.2.trans (weakTimeGrid_le t M (Nat.succ_le_of_lt (mem_range.mp hj)))).trans htT
    dsimp only [E_j, cM]; rw [hL j hj r hrT, hJ_sub j hj (min r (τ ω)) ω]
  let err_n : ℝ≥0∞ := ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E,
    (∑' k : ℕ, ‖spatialElemField (dyadicTimeGrid T (m n)) (2 ^ (m n)) (K n) (h n)
      (S n) (a n) s ω k y - (Set.Ioc (0 : ℝ≥0) (τ ω)).indicator
        (fun s => besselPotentialOp δ (σ s ω k) y) s‖ₑ ^ (2 : ℝ)) ^ (p / 2)
      ∂volume ∂nnvolume ∂P
  let B : ℝ≥0∞ := ENNReal.ofReal K₁ *
    (ENNReal.ofReal ((T : ℝ) * K₁) ^ (p / 2 - 1) * ENNReal.ofReal K₂ * err_n) ^ (2 / p)
  have hlast_int : ∫⁻ ω, ‖(1 : ℝ) * (I (φ (M + 1)) (min t (τ ω)) ω -
      J (φ (M + 1)) (min t (τ ω)) ω)‖ₑ ^ (2 : ℝ) ∂P ≤ B :=
    lintegral_enorm_sub_cylElem_stopped_le htT hp hδ0 hδ1 hτ hτT hβ hβ_cont
      hI hσ_loc hG_joint hG_sec hG_fin hσ_ae (hh n) (ha_sm n) (ha_bdd n)
      (hφ_sm (M + 1) le_rfl).1 (hφ_sm (M + 1) le_rfl).2 hlast_bd.1 hlast_bd.2
  have hτ_m : Measurable τ := measurable_of_isStoppingTime hτ
  have hE_joint (j : ℕ) (hj : j ∈ range (M + 1)) :
      AEMeasurable (fun q : Ω × ℝ≥0 => ‖E_j j q.2 q.1‖ₑ ^ (2 : ℝ))
        (P.prod (nnvolume.restrict (Set.Ioc (weakTimeGrid t M j) (weakTimeGrid t M (j + 1))))) := by
    have hj1 : j + 1 ≤ M + 1 := Nat.succ_le_of_lt (mem_range.mp hj)
    have hj0 : j ≤ M + 1 := (Nat.le_succ j).trans hj1
    have hdφ := ((hφ_sm (j + 1) hj1).1.sub (hφ_sm j hj0).1)
    have hdc := ((hφ_sm (j + 1) hj1).2.sub (hφ_sm j hj0).2)
    have hI_am := aestronglyMeasurable_stopped_cylWiener htT hτ
      (hI (fun z => φ (j + 1) z - φ j z) hdφ hdc)
    have hJ_sm : StronglyMeasurable (fun q : ℝ≥0 × Ω =>
        J (fun z => φ (j + 1) z - φ j z) (min q.1 (τ q.2)) q.2) := by
      have hJ_u : StronglyMeasurable (fun q : ℝ≥0 × Ω =>
          J (fun z => φ (j + 1) z - φ j z) q.1 q.2) :=
        stronglyMeasurable_uncurry_of_continuous
          (fun s => (stronglyAdapted_cylElemIntegral hβ
            ((dyadicTimeGrid_monotone T (m n)).monotoneOn _)
            (fun i _ k _ => by
              have heq : (fun ω => ∫ y : E,
                  (∑ α ∈ S n, (spatialBox (h n) α).indicator (fun _ => a n i ω k α) y) *
                    (besselDualityKernel δ ⋆ fun z => 2 * (φ (j + 1) z - φ j z) -
                      Δ (fun z => φ (j + 1) z - φ j z) z) y) =
                  fun ω => ∑ α ∈ S n, a n i ω k α * ∫ y in spatialBox (h n) α,
                    (besselDualityKernel δ ⋆ fun z => 2 * (φ (j + 1) z - φ j z) -
                      Δ (fun z => φ (j + 1) z - φ j z) z) y ∂volume :=
                funext fun ω =>
                  (boxSum_besselDuality_twoSubLap hδ0 hδ1 (hh n) (S n) (fun α => a n i ω k α)
                    hdφ hdc).2
              rw [heq]
              exact Finset.stronglyMeasurable_fun_sum (S n) fun α _ =>
                (ha_sm n i k α).mul_const _) s).mono (ℱ.le s))
          (fun ω => continuous_cylElemIntegral (fun k => hβ_cont k ω))
      exact hJ_u.comp_measurable
        ((measurable_fst.min (hτ_m.comp measurable_snd)).prodMk measurable_snd)
    have hE_am : AEStronglyMeasurable (fun q : ℝ≥0 × Ω => E_j j q.1 q.2)
        ((nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)).prod P) :=
      aestronglyMeasurable_const.mul (hI_am.sub hJ_sm.aestronglyMeasurable)
    have hsub : Set.Ioc (weakTimeGrid t M j) (weakTimeGrid t M (j + 1)) ⊆ Set.Ioc 0 t :=
      Set.Ioc_subset_Ioc zero_le (weakTimeGrid_le t M hj1)
    have hE_m := hE_am.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
    exact (hE_m.comp_quasiMeasurePreserving
      Measure.measurePreserving_swap.quasiMeasurePreserving).eNorm.pow_const (2 : ℝ)
  have hsum_int :
      (∫⁻ ω, ∑ j ∈ range (M + 1),
        ∫⁻ r in Set.Ioc (weakTimeGrid t M j) (weakTimeGrid t M (j + 1)),
          ‖E_j j r ω‖ₑ ^ (2 : ℝ) ∂nnvolume ∂P) ≤
      ENNReal.ofReal (t : ℝ) * B := by
    calc ∫⁻ ω, ∑ j ∈ range (M + 1),
            ∫⁻ r in Set.Ioc (weakTimeGrid t M j) (weakTimeGrid t M (j + 1)),
              ‖E_j j r ω‖ₑ ^ (2 : ℝ) ∂nnvolume ∂P
        = ∑ j ∈ range (M + 1), ∫⁻ ω,
            ∫⁻ r in Set.Ioc (weakTimeGrid t M j) (weakTimeGrid t M (j + 1)),
              ‖E_j j r ω‖ₑ ^ (2 : ℝ) ∂nnvolume ∂P :=
          lintegral_finsetSum' _ fun j hj => (hE_joint j hj).lintegral_prod_right'
      _ = ∑ j ∈ range (M + 1),
            ∫⁻ r in Set.Ioc (weakTimeGrid t M j) (weakTimeGrid t M (j + 1)),
              (∫⁻ ω, ‖E_j j r ω‖ₑ ^ (2 : ℝ) ∂P) ∂nnvolume :=
          Finset.sum_congr rfl fun j hj => lintegral_lintegral_swap (hE_joint j hj)
      _ ≤ ∑ j ∈ range (M + 1),
            ∫⁻ _r in Set.Ioc (weakTimeGrid t M j) (weakTimeGrid t M (j + 1)), B ∂nnvolume := by
          refine Finset.sum_le_sum fun j hj => lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          have hj1 : j + 1 ≤ M + 1 := Nat.succ_le_of_lt (mem_range.mp hj)
          have hj0 : j ≤ M + 1 := (Nat.le_succ j).trans hj1
          exact lintegral_enorm_sub_cylElem_stopped_le
            ((hr.2.trans (weakTimeGrid_le t M hj1)).trans htT) hp hδ0 hδ1 hτ hτT hβ
            hβ_cont hI hσ_loc hG_joint hG_sec hG_fin hσ_ae (hh n) (ha_sm n) (ha_bdd n)
            ((hφ_sm (j + 1) hj1).1.sub (hφ_sm j hj0).1)
            ((hφ_sm (j + 1) hj1).2.sub (hφ_sm j hj0).2) (hstep_bd j hj).1 (hstep_bd j hj).2
      _ = ∑ j ∈ range (M + 1),
            B * nnvolume (Set.Ioc (weakTimeGrid t M j) (weakTimeGrid t M (j + 1))) :=
          Finset.sum_congr rfl fun j _ => setLIntegral_const _ _
      _ = ENNReal.ofReal (t : ℝ) * B := by
          rw [← Finset.mul_sum]
          have hterm (j : ℕ) :
              nnvolume (Set.Ioc (weakTimeGrid t M j) (weakTimeGrid t M (j + 1))) =
                ENNReal.ofReal ((t : ℝ) / ((M + 1 : ℕ) : ℝ)) := by
            rw [nnvolume_Ioc, ← ENNReal.ofReal_coe_nnreal,
              NNReal.coe_sub (weakTimeGrid_mono t M (Nat.le_succ j)), weakTimeGrid_succ_sub_coe]
          have hsum_vol : ∑ j ∈ range (M + 1),
              nnvolume (Set.Ioc (weakTimeGrid t M j) (weakTimeGrid t M (j + 1))) =
              ENNReal.ofReal (t : ℝ) := by
            simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            congr 1; field_simp
          rw [hsum_vol, mul_comm]
  let L : Ω → ℝ≥0∞ := fun ω =>
    ‖(1 : ℝ) * (I (φ (M + 1)) (min t (τ ω)) ω - J (φ (M + 1)) (min t (τ ω)) ω)‖ₑ ^ (2 : ℝ)
  let R : Ω → ℝ≥0∞ := fun ω => ∑ j ∈ range (M + 1),
    ∫⁻ r in Set.Ioc (weakTimeGrid t M j) (weakTimeGrid t M (j + 1)),
      ‖E_j j r ω‖ₑ ^ (2 : ℝ) ∂nnvolume
  have hR_am : AEMeasurable R P :=
    Finset.aemeasurable_fun_sum (range (M + 1)) fun j hj => (hE_joint j hj).lintegral_prod_right'
  calc ∫⁻ ω, ‖weakTimeAvgOp t M (fun j r => I (φ j) (min r (τ ω)) ω) -
          weakTimeAvgOp t M (fun j r => J (φ j) (min r (τ ω)) ω)‖ₑ ^ (2 : ℝ) ∂P
      ≤ ∫⁻ ω, 2 * (L ω + ENNReal.ofReal (t : ℝ) * R ω) ∂P := lintegral_mono_ae hpt_ω
    _ = 2 * ∫⁻ ω, (L ω + ENNReal.ofReal (t : ℝ) * R ω) ∂P := lintegral_const_mul' _ _ (by norm_num)
    _ = 2 * ((∫⁻ ω, L ω ∂P) + ENNReal.ofReal (t : ℝ) * ∫⁻ ω, R ω ∂P) := by
        rw [lintegral_add_right' L (hR_am.const_mul _),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ 2 * (B + ENNReal.ofReal (t : ℝ) * (ENNReal.ofReal (t : ℝ) * B)) := by gcongr
    _ = 2 * (1 + ENNReal.ofReal ((t : ℝ) ^ 2)) * B := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (NNReal.coe_nonneg t), ← sq]; ring

end StoppedWienerLinearityAndTerm1

end ProbabilityTheory
