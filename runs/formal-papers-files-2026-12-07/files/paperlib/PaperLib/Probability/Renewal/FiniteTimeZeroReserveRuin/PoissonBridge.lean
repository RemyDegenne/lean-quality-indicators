module

public import PaperLib.Probability.ConvexOrder.CallOption
public import PaperLib.Probability.Renewal.CramerLundberg
public import PaperLib.Probability.Renewal.FiniteTimeZeroReserveRuin.Ballot

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.OrderStatistic.Joint

/-!
# Stop-Loss Bridges and Poisson Simplex-to-Uniform Arrival Reduction

This module provides two foundational ingredients for the finite-time zero-reserve
Cramér–Takács–Seal ruin formula and its Lefèvre–Picard mixed-Poisson generalization:

1. **General truncated-expectation, CDF-integral, and stop-loss bridges**: for any almost surely
   nonnegative `AEMeasurable` random variable `X` on a probability space `(Ω, P)` and `0 < a`,
   * `1 - ∫ ω, max (1 - X ω / a) 0 ∂P = a⁻¹ * ∫ ω, min (X ω) a ∂P`,
   * `∫ ω, max (1 - X ω / a) 0 ∂P = a⁻¹ * ∫ x in Set.Ioc 0 a, P.real {ω | X ω ≤ x}`,
   * `∫ ω, min (X ω) a ∂P = (∫ ω, X ω ∂P) - ∫ ω, callPayoff a (X ω) ∂P` when `Integrable X P`.
2. **Poisson simplex-to-uniform bridge**: on the canonical infinite product space of i.i.d.
   `expMeasure lam` inter-arrival times (`0 < lam`) and i.i.d. nonnegative claims of law `μU`,
   conditioning on `N(T) = n` induces constant density `lam^n * exp (-(lam * T))` on the ordered
   arrival simplex `0 < x_0 < ⋯ < x_{n-1} ≤ T`, which reduces via
   `TauCeti.Probability.map_orderStatistics_pi` and the uniform-arrival ballot theorem
   (`ProbabilityTheory.pi_uniformMeasure_uniformArrivalSurvSet`) to both the exact Poisson count
   probability (`ProbabilityTheory.canonical_poisson_count_prob`) and the canonical zero-reserve
   survival identity (`ProbabilityTheory.canonical_poisson_surv_eq_lintegral`).

## Main declarations

* `ProbabilityTheory.one_sub_integral_max_div_eq_integral_min`,
  `ProbabilityTheory.integral_max_one_sub_div_eq_setIntegral_cdf`,
  `ProbabilityTheory.integral_min_eq_integral_sub_callPayoff`: general nonnegative random-variable
  bridges between truncated expectations, CDF integrals, and stop-loss call payoffs.
* `ProbabilityTheory.canonical_poisson_count_prob`,
  `ProbabilityTheory.canonical_poisson_surv_eq_lintegral`: canonical Poisson count mass and
  finite-horizon zero-reserve survival identity on the exponential-claim product space.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TauCeti TauCeti.Probability
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### General truncated-expectation, CDF-integral, and stop-loss bridges -/

section StopLossBridges

/-- For any almost surely nonnegative `AEMeasurable` random variable `X` on a probability space
`(Ω, P)` and `0 < a`, `1 - ∫ ω, max (1 - X ω / a) 0 ∂P = a⁻¹ * ∫ ω, min (X ω) a ∂P`. -/
theorem one_sub_integral_max_div_eq_integral_min {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {a : ℝ} (ha : 0 < a) (hX_meas : AEMeasurable X P)
    (hX_nn : ∀ᵐ ω ∂P, 0 ≤ X ω) :
    1 - ∫ ω, max (1 - X ω / a) 0 ∂P = a⁻¹ * ∫ ω, min (X ω) a ∂P := by
  have hint_max : Integrable (fun ω ↦ max (1 - X ω / a) 0) P := by
    refine (integrable_const (1 : ℝ)).mono'
      (((aemeasurable_const.sub (hX_meas.div_const a)).max aemeasurable_const).aestronglyMeasurable)
      ?_
    filter_upwards [hX_nn] with ω hω
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self 1 (div_nonneg hω ha.le)) zero_le_one
  rw [← integral_const_mul,
    show (1 : ℝ) - ∫ ω, max (1 - X ω / a) 0 ∂P =
      (∫ _ω : Ω, (1 : ℝ) ∂P) - ∫ ω, max (1 - X ω / a) 0 ∂P by simp,
    ← integral_sub (integrable_const (1 : ℝ)) hint_max]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rcases le_total (X ω) a with hle | hge
  · rw [min_eq_left hle, max_eq_left (sub_nonneg.mpr ((div_le_one ha).mpr hle))]
    field_simp [ha.ne']; ring
  · rw [min_eq_right hge, max_eq_right (sub_nonpos.mpr ((one_le_div ha).mpr hge))]
    field_simp [ha.ne']; ring

/-- For any almost surely nonnegative `AEMeasurable` random variable `X` on a probability space
`(Ω, P)` and `0 < a`,
`∫ ω, max (1 - X ω / a) 0 ∂P = a⁻¹ * ∫ x in Set.Ioc 0 a, P.real {ω | X ω ≤ x}`. -/
theorem integral_max_one_sub_div_eq_setIntegral_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {a : ℝ} (ha : 0 < a) (hX_meas : AEMeasurable X P)
    (hX_nn : ∀ᵐ ω ∂P, 0 ≤ X ω) :
    ∫ ω, max (1 - X ω / a) 0 ∂P = a⁻¹ * ∫ x in Set.Ioc 0 a, P.real {ω | X ω ≤ x} := by
  let Y : Ω → ℝ := hX_meas.mk X
  have hY_meas : Measurable Y := hX_meas.measurable_mk
  have hXY : X =ᵐ[P] Y := hX_meas.ae_eq_mk
  have hY_nn : ∀ᵐ ω ∂P, 0 ≤ Y ω := by
    filter_upwards [hX_nn, hXY] with ω h0 heq; exact heq ▸ h0
  let S : Set (Ω × ℝ) := {p | Y p.1 ≤ p.2}
  have hS_meas : MeasurableSet S := measurableSet_le (hY_meas.comp measurable_fst) measurable_snd
  let F : Ω → ℝ → ℝ≥0∞ := fun ω x ↦ S.indicator (1 : Ω × ℝ → ℝ≥0∞) (ω, x)
  have htonelli :
      (∫⁻ x in Set.Ioc 0 a, P {ω | Y ω ≤ x}) =
        ∫⁻ ω, volume (Set.Ioc 0 a ∩ Set.Ici (Y ω)) ∂P := by
    have hlhs : (∫⁻ x in Set.Ioc 0 a, P {ω | Y ω ≤ x}) =
        ∫⁻ x in Set.Ioc 0 a, ∫⁻ ω, F ω x ∂P := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
      have h1 : (fun ω ↦ F ω x) = {ω | Y ω ≤ x}.indicator (1 : Ω → ℝ≥0∞) := by ext ω; rfl
      rw [h1, lintegral_indicator_one (measurableSet_le hY_meas measurable_const)]
    have hrhs : (∫⁻ ω, volume (Set.Ioc 0 a ∩ Set.Ici (Y ω)) ∂P) =
        ∫⁻ ω, ∫⁻ x in Set.Ioc 0 a, F ω x ∂volume ∂P := by
      refine lintegral_congr fun ω ↦ ?_
      have h1 : (fun x ↦ F ω x) = (Set.Ici (Y ω)).indicator (1 : ℝ → ℝ≥0∞) := by ext x; rfl
      rw [h1, lintegral_indicator_one measurableSet_Ici, Measure.restrict_apply measurableSet_Ici,
        Set.inter_comm]
    have hF_meas : AEMeasurable (uncurry F) (P.prod (volume.restrict (Set.Ioc 0 a))) :=
      (measurable_const.indicator hS_meas).aemeasurable
    rw [hlhs, hrhs, ← lintegral_lintegral_swap hF_meas]
  have hvol_slice : ∀ᵐ ω ∂P,
      volume (Set.Ioc 0 a ∩ Set.Ici (Y ω)) = ENNReal.ofReal (max (a - Y ω) 0) := by
    filter_upwards [hY_nn] with ω hω
    rcases le_total (Y ω) a with hle | hge
    · rw [max_eq_left (sub_nonneg.mpr hle)]
      rcases eq_or_lt_of_le hω with h0 | hpos
      · rw [← h0, Set.inter_eq_left.mpr fun _ (hx : _ ∈ Set.Ioc 0 a) ↦ hx.1.le,
          Real.volume_Ioc, sub_zero]
      · have hinter : Set.Ioc 0 a ∩ Set.Ici (Y ω) = Set.Icc (Y ω) a := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
          exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨hpos.trans_le h1, h2⟩, h1⟩⟩
        rw [hinter, Real.volume_Icc]
    · rw [max_eq_right (sub_nonpos.mpr hge), ENNReal.ofReal_zero]
      have hsub : Set.Ioc 0 a ∩ Set.Ici (Y ω) ⊆ {a} := fun x ⟨hx1, hx2⟩ ↦
        Set.mem_singleton_iff.mpr (le_antisymm hx1.2 (hge.trans hx2))
      exact measure_mono_null hsub Real.volume_singleton
  have hmeas_cdf : Measurable fun x : ℝ ↦ P.real {ω | Y ω ≤ x} :=
    (show Monotone fun x : ℝ ↦ P.real {ω | Y ω ≤ x} from
      fun _ _ hxy ↦ measureReal_mono fun _ hω ↦ hω.trans hxy).measurable
  have hint_lhs : ∫⁻ x in Set.Ioc 0 a, ENNReal.ofReal (P.real {ω | X ω ≤ x}) =
      ∫⁻ ω, ENNReal.ofReal (max (a - Y ω) 0) ∂P := by
    calc ∫⁻ x in Set.Ioc 0 a, ENNReal.ofReal (P.real {ω | X ω ≤ x})
        = ∫⁻ x in Set.Ioc 0 a, P {ω | Y ω ≤ x} := by
            refine setLIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
            rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
            exact measure_congr (hXY.mono fun ω hω ↦ by simp [hω])
      _ = ∫⁻ ω, volume (Set.Ioc 0 a ∩ Set.Ici (Y ω)) ∂P := htonelli
      _ = ∫⁻ ω, ENNReal.ofReal (max (a - Y ω) 0) ∂P := lintegral_congr_ae hvol_slice
  have hcdf_eq : (fun x : ℝ ↦ P.real {ω | X ω ≤ x}) = fun x : ℝ ↦ P.real {ω | Y ω ≤ x} :=
    funext fun x ↦ measureReal_congr (hXY.mono fun ω hω ↦ by simp [hω])
  have hreal_eq : (∫ x in Set.Ioc 0 a, P.real {ω | X ω ≤ x}) = ∫ ω, max (a - Y ω) 0 ∂P := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ measureReal_nonneg)
        (hcdf_eq ▸ hmeas_cdf.aestronglyMeasurable),
      integral_eq_lintegral_of_nonneg_ae (f := fun ω ↦ max (a - Y ω) 0)
        (ae_of_all _ fun _ ↦ le_max_right _ _)
        ((measurable_const.sub hY_meas).max measurable_const).aestronglyMeasurable,
      hint_lhs]
  rw [hreal_eq, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hXY] with ω hω
  rw [hω, mul_max_of_nonneg _ _ (inv_nonneg.mpr ha.le), mul_zero]
  congr 1; field_simp [ha.ne']

/-- For any `P`-integrable random variable `X` on a finite measure space `(Ω, P)` and any strike
`a : ℝ`, `∫ ω, min (X ω) a ∂P = (∫ ω, X ω ∂P) - ∫ ω, callPayoff a (X ω) ∂P`. -/
theorem integral_min_eq_integral_sub_callPayoff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} (hX_int : Integrable X P) (a : ℝ) :
    ∫ ω, min (X ω) a ∂P = (∫ ω, X ω ∂P) - ∫ ω, callPayoff a (X ω) ∂P := by
  have hcall_int : Integrable (fun ω ↦ callPayoff a (X ω)) P := by
    refine (hX_int.norm.add (integrable_const |a|)).mono'
      (((lipschitzWith_one_callPayoff_right a).continuous.measurable.comp_aemeasurable
        hX_int.aemeasurable).aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (callPayoff_nonneg a (X ω)), callPayoff_apply]
    have hnn : 0 ≤ ‖X ω‖ + |a| := add_nonneg (norm_nonneg _) (abs_nonneg _)
    have hsub : X ω - a ≤ ‖X ω‖ + |a| :=
      (le_abs_self (X ω - a)).trans ((abs_sub (X ω) a).trans_eq (by rw [Real.norm_eq_abs]))
    exact max_le hsub hnn
  rw [← integral_sub hX_int hcall_int]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rcases le_total (X ω) a with hle | hge
  · rw [min_eq_left hle, callPayoff_of_le hle, sub_zero]
  · rw [min_eq_right hge, callPayoff_of_ge hge]; ring

end StopLossBridges

/-! ### Poisson simplex-to-uniform bridge -/

section PoissonSimplexBridge

private def partialSumFin (n : ℕ) (w : Fin n → ℝ) (k : Fin n) : ℝ :=
  ∑ j ∈ Finset.univ.filter (· ≤ k), w j

private lemma measurable_partialSumFin (n : ℕ) : Measurable (partialSumFin n) :=
  measurable_pi_iff.mpr fun _ ↦ Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j

private lemma measurePreserving_shear {α : Type*} [MeasurableSpace α] {ν : Measure α} [SFinite ν]
    {f : α → ℝ} (hf : Measurable f) :
    MeasurePreserving (fun p : ℝ × α ↦ (p.1 + f p.2, p.2))
      ((volume : Measure ℝ).prod ν) ((volume : Measure ℝ).prod ν) := by
  have hm : Measurable (fun p : ℝ × α ↦ (p.1 + f p.2, p.2)) :=
    (measurable_fst.add (hf.comp measurable_snd)).prodMk measurable_snd
  refine ⟨hm, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hm hs, Measure.prod_apply_symm (hs.preimage hm), Measure.prod_apply_symm hs]
  refine lintegral_congr fun y ↦ ?_
  have hpre : (fun x ↦ (x, y)) ⁻¹' ((fun p : ℝ × α ↦ (p.1 + f p.2, p.2)) ⁻¹' s) =
      (fun x ↦ x + f y) ⁻¹' ((fun x ↦ (x, y)) ⁻¹' s) := rfl
  rw [hpre, measure_preimage_add_right]

private lemma measurePreserving_partialSumFin (n : ℕ) :
    MeasurePreserving (partialSumFin n) (volume : Measure (Fin n → ℝ)) volume := by
  induction n with
  | zero =>
      have hid : partialSumFin 0 = id := by funext w k; exact Fin.elim0 k
      rw [hid]; exact MeasurePreserving.id _
  | succ n ih =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
      have he : MeasurePreserving e volume ((volume : Measure ℝ).prod volume) :=
        volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
      have hshear : MeasurePreserving (fun p : ℝ × (Fin n → ℝ) ↦ (p.1 + ∑ j : Fin n, p.2 j, p.2))
          ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) :=
        measurePreserving_shear (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)
      have hprod : MeasurePreserving (Prod.map id (partialSumFin n))
          ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) :=
        (MeasurePreserving.id volume).prod ih
      have hcomp : partialSumFin (n + 1) =
          e.symm ∘ Prod.map id (partialSumFin n) ∘
            (fun p : ℝ × (Fin n → ℝ) ↦ (p.1 + ∑ j : Fin n, p.2 j, p.2)) ∘ e := by
        funext w k
        simp only [Function.comp_apply, Prod.map_apply, id_eq, e,
          MeasurableEquiv.piFinSuccAbove_apply, MeasurableEquiv.piFinSuccAbove_symm_apply]
        refine Fin.lastCases ?_ (fun i ↦ ?_) k
        · simp only [partialSumFin, Fin.insertNthEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
            Fin.insertNth_apply_same, Fin.removeNth_apply, Fin.succAbove_last]
          rw [show Finset.univ.filter (· ≤ Fin.last n) = Finset.univ from
            Finset.filter_true_of_mem fun j _ ↦ Fin.le_last j, Fin.sum_univ_castSucc, add_comm]
        · simp only [partialSumFin, Fin.insertNthEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
          have hsucc : (Fin.last n).succAbove i = i.castSucc := by simp
          rw [← hsucc, Fin.insertNth_apply_succAbove, hsucc]
          have hfilt : Finset.univ.filter (· ≤ i.castSucc) =
              (Finset.univ.filter (· ≤ i)).map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
            ext j
            refine Fin.lastCases ?_ (fun l ↦ ?_) j
            · simp [(Fin.castSucc_lt_last i).not_ge]
            · simp [Fin.castSucc_le_castSucc_iff]
          rw [hfilt, Finset.sum_map]
          simp [partialSumFin, Fin.init]
      rw [hcomp]
      exact he.symm.comp (hprod.comp (hshear.comp he))

private lemma measurable_expPDF (lam : ℝ) : Measurable (exponentialPDF lam) := by
  have heq : exponentialPDF lam =
      fun x : ℝ ↦ ENNReal.ofReal (if 0 ≤ x then lam * Real.exp (-(lam * x)) else 0) :=
    funext fun x ↦ exponentialPDF_eq lam x
  rw [heq]
  exact ENNReal.measurable_ofReal.comp
    (Measurable.ite (measurableSet_le measurable_const measurable_id)
      (measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id).neg))
      measurable_const)

private lemma pi_expMeasure_eq_withDensity {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ expMeasure lam) =
      volume.withDensity fun w : Fin n → ℝ ↦ ∏ j : Fin n, exponentialPDF lam (w j) := by
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  induction n with
  | zero =>
      refine Measure.ext fun s hs ↦ ?_
      rw [withDensity_apply _ hs]
      simp only [Finset.univ_eq_empty, Finset.prod_empty, setLIntegral_one]
      have huniv : s = ∅ ∨ s = Set.univ := by
        by_cases h : (Fin.elim0 : Fin 0 → ℝ) ∈ s
        · right; ext x; simp [Subsingleton.elim x Fin.elim0, h]
        · left; ext x; simp [Subsingleton.elim x Fin.elim0, h]
      rcases huniv with rfl | rfl
      · simp
      · change (Measure.pi fun _ : Fin 0 ↦ expMeasure lam) Set.univ =
          (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ
        simp
  | succ n ih =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
      have he_exp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ expMeasure lam)
        (Fin.last n)
      have he_vol := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
      have hmeas_pdf : Measurable (exponentialPDF lam) := measurable_expPDF lam
      have hmeas_prod : Measurable fun w : Fin n → ℝ ↦ ∏ j : Fin n, exponentialPDF lam (w j) :=
        Finset.measurable_prod _ fun j _ ↦ hmeas_pdf.comp (measurable_pi_apply j)
      refine e.map_measurableEquiv_injective ?_
      rw [he_exp.map_eq, ih, expMeasure_eq_withDensity lam,
        prod_withDensity hmeas_pdf hmeas_prod]
      refine Measure.ext fun s hs ↦ ?_
      rw [Measure.map_apply e.measurable hs, withDensity_apply _ (hs.preimage e.measurable),
        withDensity_apply _ hs, ← Measure.volume_eq_prod]
      have hrhs : (∫⁻ a in e ⁻¹' s, ∏ j : Fin (n + 1), exponentialPDF lam (a j) ∂volume) =
          ∫⁻ p in s, ∏ j : Fin (n + 1), exponentialPDF lam (e.symm p j) ∂volume := by
        simpa only [e, MeasurableEquiv.symm_apply_apply] using
          he_vol.setLIntegral_comp_preimage_emb e.measurableEmbedding
            (fun p ↦ ∏ j : Fin (n + 1), exponentialPDF lam (e.symm p j)) s
      rw [hrhs]
      refine setLIntegral_congr_fun hs fun p _ ↦ ?_
      simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk]
      rw [Fin.prod_univ_castSucc, mul_comm]
      simp [Fin.insertNth_apply_same]

private lemma partialSumFin_preimage_simplex {n : ℕ} {T : ℝ} (hT : 0 ≤ T) :
    partialSumFin n ⁻¹' {y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Set.Ioc 0 T} =
      {w : Fin n → ℝ | (∀ j, 0 < w j) ∧ ∑ j : Fin n, w j ≤ T} := by
  ext w
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioc]
  cases n with
  | zero => simp [StrictMono, hT]
  | succ m =>
      have hstep : ∀ k : Fin m,
          partialSumFin (m + 1) w k.succ - partialSumFin (m + 1) w k.castSucc = w k.succ := by
        intro k
        simp only [partialSumFin]
        have hsplit : Finset.univ.filter (· ≤ k.succ) =
            insert k.succ (Finset.univ.filter (· ≤ k.castSucc)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hj
            rcases eq_or_lt_of_le hj with rfl | hlt
            · exact Or.inl rfl
            · exact Or.inr (Fin.le_castSucc_iff.mpr hlt)
          · rintro (rfl | hle)
            · exact le_rfl
            · exact hle.trans (Fin.castSucc_lt_succ (i := k)).le
        have hnot : k.succ ∉ Finset.univ.filter (· ≤ k.castSucc) := by
          simp [(Fin.castSucc_lt_succ (i := k)).not_ge]
        rw [hsplit, Finset.sum_insert hnot, add_sub_cancel_right]
      have h0 : partialSumFin (m + 1) w 0 = w 0 := by
        simp only [partialSumFin]
        rw [show Finset.univ.filter (· ≤ (0 : Fin (m + 1))) = {0} by ext j; simp,
          Finset.sum_singleton]
      have hlast : partialSumFin (m + 1) w (Fin.last m) = ∑ j : Fin (m + 1), w j := by
        simp only [partialSumFin]
        rw [Finset.filter_true_of_mem fun j _ ↦ Fin.le_last j]
      refine ⟨fun ⟨hsm, hIoc⟩ ↦ ⟨fun j ↦ ?_, hlast ▸ (hIoc (Fin.last m)).2⟩,
        fun ⟨hpos, hsum⟩ ↦ ?_⟩
      · refine Fin.cases ?_ (fun k ↦ ?_) j
        · exact h0 ▸ (hIoc 0).1
        · linarith [hstep k, hsm (Fin.castSucc_lt_succ (i := k))]
      · have hsm : StrictMono (partialSumFin (m + 1) w) :=
          Fin.strictMono_iff_lt_succ.mpr fun k ↦ by linarith [hstep k, hpos k.succ]
        refine ⟨hsm, fun i ↦ ⟨?_, ?_⟩⟩
        · exact (h0 ▸ hpos 0).trans_le (hsm.monotone (Fin.zero_le i))
        · exact (hsm.monotone (Fin.le_last i)).trans (hlast ▸ hsum)

private lemma infinitePi_map_prefix {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (m : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ ν).map (fun (w : ℕ → α) (j : Fin m) ↦ w j.val) =
      Measure.pi fun _ : Fin m ↦ ν := by
  let emb : Fin m ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  let s : Finset ℕ := Finset.univ.map emb
  let e : {x // x ∈ s} ≃ Fin m :=
    { toFun := fun x ↦ ⟨x.1, by obtain ⟨j, _, hj⟩ := Finset.mem_map.mp x.2; exact hj ▸ j.isLt⟩
      invFun := fun j ↦ ⟨j.val, Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let g : ({x // x ∈ s} → α) → (Fin m → α) := fun f j ↦ f (e.symm j)
  have hg : Measurable g := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (e.symm j)
  have hcomp : (fun (w : ℕ → α) (j : Fin m) ↦ w j.val) = g ∘ Finset.restrict s := rfl
  rw [hcomp, ← Measure.map_map hg (Finset.measurable_restrict s), Measure.infinitePi_map_restrict]
  exact (measurePreserving_piCongrLeft (fun _ : Fin m ↦ ν) e).map_eq

private lemma measurableSet_poissonCell (n : ℕ) (T : ℝ) :
    MeasurableSet {w : Fin (n + 1) → ℝ |
      (∀ j, 0 < w j) ∧ (∑ j : Fin n, w j.castSucc) ≤ T ∧ T < ∑ j : Fin (n + 1), w j} := by
  rw [show {w : Fin (n + 1) → ℝ |
        (∀ j, 0 < w j) ∧ (∑ j : Fin n, w j.castSucc) ≤ T ∧ T < ∑ j : Fin (n + 1), w j} =
      (⋂ j : Fin (n + 1), {w | 0 < w j}) ∩
        ({w | (∑ j : Fin n, w j.castSucc) ≤ T} ∩ {w | T < ∑ j : Fin (n + 1), w j}) by
    ext w; simp]
  exact (MeasurableSet.iInter fun j ↦
      measurableSet_lt measurable_const (measurable_pi_apply j)).inter
    ((measurableSet_le (Finset.measurable_sum _ fun (j : Fin n) _ ↦
      measurable_pi_apply j.castSucc) measurable_const).inter
    (measurableSet_lt measurable_const
      (Finset.measurable_sum _ fun (j : Fin (n + 1)) _ ↦ measurable_pi_apply j)))

private lemma lintegral_poisson_simplex_eq_uniform {n : ℕ} {lam T : ℝ}
    (hlam : 0 < lam) (hT : 0 < T) {g : (Fin n → ℝ) → ℝ≥0∞} (hg_meas : Measurable g)
    (hg_perm : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), g (x ∘ σ) = g x) :
    (∫⁻ w in {w : Fin (n + 1) → ℝ |
        (∀ j, 0 < w j) ∧ (∑ j : Fin n, w j.castSucc) ≤ T ∧ T < ∑ j : Fin (n + 1), w j},
        g (partialSumFin n (Fin.init w)) ∂(Measure.pi fun _ : Fin (n + 1) ↦ expMeasure lam)) =
      ENNReal.ofReal (Real.exp (-(lam * T)) * (lam * T) ^ n / n.factorial) *
        ∫⁻ x, g x ∂(Measure.pi fun _ : Fin n ↦ uniformMeasure 0 T) := by
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let _ : IsProbabilityMeasure (uniformMeasure 0 T) := isProbabilityMeasure_uniformMeasure hT
  let _ : NullSingletonClass (uniformMeasure 0 T) := by
    rw [uniformMeasure_eq_withDensity]; infer_instance
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
  let A : Set (Fin (n + 1) → ℝ) :=
    {w | (∀ j, 0 < w j) ∧ (∑ j : Fin n, w j.castSucc) ≤ T ∧ T < ∑ j : Fin (n + 1), w j}
  let B : Set (Fin n → ℝ) := {w | (∀ j, 0 < w j) ∧ ∑ j : Fin n, w j ≤ T}
  have hA_meas : MeasurableSet A := measurableSet_poissonCell n T
  have hB_meas : MeasurableSet B := by
    rw [show B = (⋂ j : Fin n, {w | 0 < w j}) ∩ {w | ∑ j : Fin n, w j ≤ T} by ext w; simp [B]]
    exact (MeasurableSet.iInter fun j ↦
        measurableSet_lt measurable_const (measurable_pi_apply j)).inter
      (measurableSet_le (Finset.measurable_sum _ fun (j : Fin n) _ ↦ measurable_pi_apply j)
        measurable_const)
  have he_mp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ expMeasure lam) (Fin.last n)
  have hstep1 :
      (∫⁻ w in A, g (partialSumFin n (Fin.init w))
          ∂(Measure.pi fun _ : Fin (n + 1) ↦ expMeasure lam)) =
        ∫⁻ w in B, ENNReal.ofReal (Real.exp (-(lam * (T - ∑ j : Fin n, w j)))) *
          g (partialSumFin n w) ∂(Measure.pi fun _ : Fin n ↦ expMeasure lam) := by
    have hcomp_meas : Measurable fun p : ℝ × (Fin n → ℝ) ↦
        A.indicator (fun z ↦ g (partialSumFin n (Fin.init z))) (e.symm p) :=
      ((hg_meas.comp ((measurable_partialSumFin n).comp
        (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.castSucc))).indicator hA_meas).comp
        e.symm.measurable
    rw [← lintegral_indicator hA_meas, ← he_mp.symm.lintegral_comp_emb e.symm.measurableEmbedding,
      lintegral_prod_symm _ hcomp_meas.aemeasurable, ← lintegral_indicator hB_meas]
    refine lintegral_congr fun w ↦ ?_
    by_cases hw : w ∈ B
    · rw [Set.indicator_of_mem hw]
      have hslice : (fun x : ℝ ↦ A.indicator (fun z ↦ g (partialSumFin n (Fin.init z)))
          (e.symm (x, w))) =
          (Set.Ioi (T - ∑ j : Fin n, w j)).indicator (fun _ ↦ g (partialSumFin n w)) := by
        ext x
        have hinit : Fin.init (e.symm (x, w)) = w := by
          ext j; simp [Fin.init, e]
        have hsum : ∑ j : Fin (n + 1), e.symm (x, w) j = (∑ j : Fin n, w j) + x := by
          rw [Fin.sum_univ_castSucc]; simp [e]
        have hmem : e.symm (x, w) ∈ A ↔ x ∈ Set.Ioi (T - ∑ j : Fin n, w j) := by
          simp only [A, Set.mem_ofPred_eq, Set.mem_Ioi, hsum]
          have hcast : ∀ j : Fin n, e.symm (x, w) j.castSucc = w j := fun j ↦ by simp [e]
          simp_rw [hcast]
          refine ⟨fun ⟨_, _, hlt⟩ ↦ by linarith, fun hx ↦ ⟨fun j ↦ ?_, hw.2, by linarith⟩⟩
          exact Fin.lastCases (by simp [e]; linarith [hw.2])
            (fun i ↦ by simpa [hcast] using hw.1 i) j
        by_cases hx : x ∈ Set.Ioi (T - ∑ j : Fin n, w j)
        · rw [Set.indicator_of_mem (hmem.mpr hx), Set.indicator_of_mem hx, hinit]
        · rw [Set.indicator_of_notMem (hmem.not.mpr hx), Set.indicator_of_notMem hx]
      rw [hslice, lintegral_indicator measurableSet_Ioi, setLIntegral_const,
        measure_Ioi_expMeasure hlam, ite_eq_left (sub_nonneg.mpr hw.2), mul_comm]
    · rw [Set.indicator_of_notMem hw]
      have hzero : ∀ x : ℝ, A.indicator (fun z ↦ g (partialSumFin n (Fin.init z)))
          (e.symm (x, w)) = 0 := fun x ↦ Set.indicator_of_notMem (fun hmem ↦ hw <| by
        have hcast : ∀ j : Fin n, e.symm (x, w) j.castSucc = w j := fun j ↦ by simp [e]
        exact ⟨fun j ↦ hcast j ▸ hmem.1 j.castSucc, by simpa [hcast] using hmem.2.1⟩) _
      simp [hzero]
  have hstep2 :
      (∫⁻ w in B, ENNReal.ofReal (Real.exp (-(lam * (T - ∑ j : Fin n, w j)))) *
          g (partialSumFin n w) ∂(Measure.pi fun _ : Fin n ↦ expMeasure lam)) =
        ENNReal.ofReal (lam ^ n * Real.exp (-(lam * T))) *
          ∫⁻ y in {y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Set.Ioc 0 T}, g y ∂volume := by
    have hmeas_int : Measurable fun w : Fin n → ℝ ↦
        ENNReal.ofReal (Real.exp (-(lam * (T - ∑ j : Fin n, w j)))) * g (partialSumFin n w) :=
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        ((measurable_const.mul (measurable_const.sub
          (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j))).neg))).mul
        (hg_meas.comp (measurable_partialSumFin n))
    have hdens_meas : Measurable fun w : Fin n → ℝ ↦ ∏ j : Fin n, exponentialPDF lam (w j) :=
      Finset.measurable_prod _ fun j _ ↦ (measurable_expPDF lam).comp (measurable_pi_apply j)
    rw [pi_expMeasure_eq_withDensity hlam n,
      setLIntegral_withDensity_eq_setLIntegral_mul _ hdens_meas hmeas_int hB_meas]
    have hcongr : EqOn (fun w : Fin n → ℝ ↦
        (∏ j : Fin n, exponentialPDF lam (w j)) *
          (ENNReal.ofReal (Real.exp (-(lam * (T - ∑ j : Fin n, w j)))) * g (partialSumFin n w)))
        (fun w : Fin n → ℝ ↦
          ENNReal.ofReal (lam ^ n * Real.exp (-(lam * T))) * g (partialSumFin n w)) B := by
      intro w hw
      dsimp only
      rw [← mul_assoc]
      congr 1
      have hprod_pdf : (∏ j : Fin n, exponentialPDF lam (w j)) =
          ENNReal.ofReal (lam ^ n * Real.exp (-(lam * ∑ j : Fin n, w j))) := by
        have hterm : ∀ j : Fin n, exponentialPDF lam (w j) =
            ENNReal.ofReal (lam * Real.exp (-(lam * w j))) := fun j ↦ by
          rw [exponentialPDF_eq, ite_eq_left (hw.1 j).le]
        rw [Finset.prod_congr rfl fun j _ ↦ hterm j,
          ← ENNReal.ofReal_prod_of_nonneg fun j _ ↦ by positivity,
          Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
      rw [hprod_pdf, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [mul_assoc, ← Real.exp_add]
      congr 2; ring
    have hg_ps : Measurable fun w : Fin n → ℝ ↦ g (partialSumFin n w) :=
      hg_meas.comp (measurable_partialSumFin n)
    change (∫⁻ w in B, (∏ j : Fin n, exponentialPDF lam (w j)) *
        (ENNReal.ofReal (Real.exp (-(lam * (T - ∑ j : Fin n, w j)))) *
          g (partialSumFin n w)) ∂volume) = _
    rw [setLIntegral_congr_fun hB_meas hcongr, lintegral_const_mul _ hg_ps]
    congr 1
    let Δ : Set (Fin n → ℝ) := {y | StrictMono y ∧ ∀ i, y i ∈ Set.Ioc 0 T}
    have hΔ_meas : MeasurableSet Δ := by
      rw [show Δ = {y | StrictMono y} ∩ ⋂ i : Fin n, (fun y : Fin n → ℝ ↦ y i) ⁻¹' Set.Ioc 0 T by
        ext y; simp [Δ]]
      exact measurableSet_setOf_strictMono.inter
        (MeasurableSet.iInter fun i ↦ measurableSet_Ioc.preimage (measurable_pi_apply i))
    rw [show B = partialSumFin n ⁻¹' Δ from (partialSumFin_preimage_simplex hT.le).symm,
      ← lintegral_indicator (hΔ_meas.preimage (measurable_partialSumFin n)),
      ← lintegral_indicator hΔ_meas,
      ← (measurePreserving_partialSumFin n).lintegral_comp (hg_meas.indicator hΔ_meas)]
    rfl
  have hstep3 :
      (∫⁻ y in {y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Set.Ioc 0 T}, g y ∂volume) =
        ENNReal.ofReal (T ^ n / n.factorial) *
          ∫⁻ x, g x ∂(Measure.pi fun _ : Fin n ↦ uniformMeasure 0 T) := by
    let μU : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ uniformMeasure 0 T
    have hμU_eq : μU = ((ENNReal.ofReal T)⁻¹ ^ n) •
        volume.restrict (Set.univ.pi fun _ : Fin n ↦ Set.Ioc 0 T) := by
      change Measure.pi (fun _ : Fin n ↦ uniformMeasure 0 T) = _
      refine Measure.pi_eq fun s hs ↦ ?_
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply (MeasurableSet.univ_pi hs),
        ← Set.pi_inter_distrib,
        show (volume : Measure (Fin n → ℝ)) (Set.univ.pi fun i ↦ s i ∩ Set.Ioc 0 T) =
          ∏ i : Fin n, volume (s i ∩ Set.Ioc 0 T) from Measure.pi_pi _ _]
      simp_rw [uniformMeasure_eq_smul, sub_zero, smul_apply, smul_eq_mul,
        Measure.restrict_apply (hs _), Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    have hsort : ∫⁻ x, g x ∂μU =
        (n.factorial : ℝ≥0∞) * ∫⁻ y in {y : Fin n → ℝ | StrictMono y}, g y ∂μU := by
      have hperm : ∀ x : Fin n → ℝ, g x = g (fun i ↦ orderStatistic i x) := fun x ↦ by
        rw [show (fun i ↦ orderStatistic i x) = x ∘ Tuple.sort x from funext fun i ↦
          orderStatistic_def i x, hg_perm]
      calc ∫⁻ x, g x ∂μU
          = ∫⁻ x, g (fun i ↦ orderStatistic i x) ∂μU := lintegral_congr hperm
        _ = ∫⁻ y, g y ∂(μU.map fun x i ↦ orderStatistic i x) :=
            (lintegral_map hg_meas (measurable_pi_iff.mpr fun i ↦ measurable_orderStatistic i)).symm
        _ = ∫⁻ y, g y ∂(n.factorial • μU.restrict {y | StrictMono y}) := by
            rw [map_orderStatistics_pi]
        _ = (n.factorial : ℝ≥0∞) * ∫⁻ y in {y : Fin n → ℝ | StrictMono y}, g y ∂μU := by
            rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞, lintegral_smul_measure, smul_eq_mul]
    have hrestrict : (μU.restrict {y | StrictMono y}) = ((ENNReal.ofReal T)⁻¹ ^ n) •
        volume.restrict {y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Set.Ioc 0 T} := by
      rw [hμU_eq, Measure.restrict_smul,
        Measure.restrict_restrict' (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc)]
      congr 2; ext y; simp
    rw [hrestrict, lintegral_smul_measure, smul_eq_mul, ← ENNReal.inv_pow] at hsort
    have hT_ne : (ENNReal.ofReal T) ^ n ≠ 0 := pow_ne_zero n (ENNReal.ofReal_pos.mpr hT).ne'
    have hT_top : (ENNReal.ofReal T) ^ n ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    have hfac_ne : (n.factorial : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hfac_top : (n.factorial : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top n.factorial
    have hinv : ENNReal.ofReal (T ^ n / n.factorial) =
        (ENNReal.ofReal T) ^ n * (n.factorial : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)),
        ENNReal.ofReal_pow hT.le, ENNReal.ofReal_natCast, ENNReal.div_eq_inv_mul, mul_comm]
    rw [hinv, hsort]
    calc ∫⁻ y in {y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Set.Ioc 0 T}, g y ∂volume
        = 1 * (1 * ∫⁻ y in {y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Set.Ioc 0 T},
            g y ∂volume) := by simp
      _ = ((ENNReal.ofReal T) ^ n * ((ENNReal.ofReal T) ^ n)⁻¹) *
            (((n.factorial : ℝ≥0∞)⁻¹ * (n.factorial : ℝ≥0∞)) *
              ∫⁻ y in {y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Set.Ioc 0 T}, g y ∂volume) := by
          rw [ENNReal.mul_inv_cancel hT_ne hT_top, ENNReal.inv_mul_cancel hfac_ne hfac_top]
      _ = _ := by ring
  rw [hstep1, hstep2, hstep3, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2; ring

/-- On the canonical infinite product of `expMeasure lam` (`0 < lam`), the event that exactly `n`
arrivals occur in `[0, T]` (`0 < T`) has measure `ENNReal.ofReal (exp (-(lam * T)) * (lam * T) ^ n
/ n!)`. -/
theorem canonical_poisson_count_prob {lam T : ℝ} (hlam : 0 < lam) (hT : 0 < T) (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ expMeasure lam)
        {w : ℕ → ℝ | (∀ k, 0 < w k) ∧ (∑ j ∈ Finset.range n, w j) ≤ T ∧
          T < ∑ j ∈ Finset.range (n + 1), w j} =
      ENNReal.ofReal (Real.exp (-(lam * T)) * (lam * T) ^ n / n.factorial) := by
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let _ : IsProbabilityMeasure (uniformMeasure 0 T) := isProbabilityMeasure_uniformMeasure hT
  let P_Δ := Measure.infinitePi fun _ : ℕ ↦ expMeasure lam
  let π : (ℕ → ℝ) → (Fin (n + 1) → ℝ) := fun w j ↦ w j.val
  have hπ_meas : Measurable π := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.val
  let A : Set (Fin (n + 1) → ℝ) :=
    {w | (∀ j, 0 < w j) ∧ (∑ j : Fin n, w j.castSucc) ≤ T ∧ T < ∑ j : Fin (n + 1), w j}
  have hA_meas : MeasurableSet A := measurableSet_poissonCell n T
  have hae_pos : ∀ᵐ w ∂P_Δ, ∀ k, 0 < w k :=
    ae_all_iff.mpr fun k ↦
      ae_pos_of_hasLaw_expMeasure
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure lam) k).hasLaw
  have hae_set : {w : ℕ → ℝ | (∀ k, 0 < w k) ∧ (∑ j ∈ Finset.range n, w j) ≤ T ∧
      T < ∑ j ∈ Finset.range (n + 1), w j} =ᵐ[P_Δ] π ⁻¹' A := by
    filter_upwards [hae_pos] with w hpos
    simp [A, π, hpos, Fin.sum_univ_eq_sum_range]
  rw [measure_congr hae_set, ← Measure.map_apply hπ_meas hA_meas, infinitePi_map_prefix]
  simpa [A] using lintegral_poisson_simplex_eq_uniform (n := n) hlam hT
    (g := fun _ : Fin n → ℝ ↦ (1 : ℝ≥0∞)) measurable_const (fun _ _ ↦ rfl)

/-- On the canonical product of i.i.d. `expMeasure lam` inter-arrivals (`0 < lam`) and i.i.d.
nonnegative claims of law `μU` (`μU (Set.Iio 0) = 0`), the zero-reserve finite-horizon survival
measure on `[0, T]` (`0 < c`, `0 < T`) equals the lower integral of
`ENNReal.ofReal (max (1 - (∑ i < N(T), U_i) / (c * T)) 0)`. -/
theorem canonical_poisson_surv_eq_lintegral {lam c T : ℝ} {μU : Measure ℝ}
    [IsProbabilityMeasure μU] (hlam : 0 < lam) (hc : 0 < c) (hT : 0 < T)
    (h_supp : μU (Set.Iio 0) = 0) :
    let P_Δ := Measure.infinitePi fun _ : ℕ ↦ expMeasure lam
    let P_U := Measure.infinitePi fun _ : ℕ ↦ μU
    let S_arr : ℕ → (ℕ → ℝ) → ℝ := fun k w ↦ ∑ j ∈ Finset.range k, w j
    let N_can : ℝ → (ℕ → ℝ) → ℕ := arrivalEpochCount S_arr
    (P_Δ.prod P_U) {p | ∀ t ∈ Set.Icc 0 T,
      (∑ i ∈ Finset.range (N_can t p.1), p.2 i) ≤ c * t} =
      ∫⁻ p, ENNReal.ofReal
        (max (1 - (∑ i ∈ Finset.range (N_can T p.1), p.2 i) / (c * T)) 0) ∂(P_Δ.prod P_U) := by
  classical
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let _ : IsProbabilityMeasure (uniformMeasure 0 T) := isProbabilityMeasure_uniformMeasure hT
  let P_Δ := Measure.infinitePi fun _ : ℕ ↦ expMeasure lam
  let P_U := Measure.infinitePi fun _ : ℕ ↦ μU
  let S_arr : ℕ → (ℕ → ℝ) → ℝ := fun k w ↦ ∑ j ∈ Finset.range k, w j
  let N_can : ℝ → (ℕ → ℝ) → ℕ := arrivalEpochCount S_arr
  let C : ℕ → Set (ℕ → ℝ) := fun n ↦
    {w | (∀ k, 0 < w k) ∧ S_arr n w ≤ T ∧ T < S_arr (n + 1) w}
  have hC_meas : ∀ n, MeasurableSet (C n) := fun n ↦ by
    rw [show C n = (⋂ k : ℕ, {w | 0 < w k}) ∩
        ({w | S_arr n w ≤ T} ∩ {w | T < S_arr (n + 1) w}) by
      ext w; simp [C]]
    exact (MeasurableSet.iInter fun k ↦
      measurableSet_lt measurable_const (measurable_pi_apply k)).inter
      ((measurableSet_le (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)
        measurable_const).inter
      (measurableSet_lt measurable_const
        (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)))
  have hC_disj : Pairwise (Disjoint on C) := fun m n hmn ↦
    Set.disjoint_left.mpr fun w hm hn ↦ by
      have hsm : StrictMono (fun k ↦ S_arr k w) := strictMono_nat_of_lt_succ fun k ↦ by
        simp only [S_arr, Finset.sum_range_succ]; linarith [hm.1 k]
      rcases lt_or_gt_of_ne hmn with hlt | hlt
      · linarith [hm.2.2, hn.2.1, hsm.monotone (show m + 1 ≤ n by omega)]
      · linarith [hn.2.2, hm.2.1, hsm.monotone (show n + 1 ≤ m by omega)]
  have hae_Δ : ∀ᵐ w ∂P_Δ, (∀ k, 0 < w k) ∧ Tendsto (fun k ↦ S_arr k w) atTop atTop := by
    have hind_Δ : iIndepFun (fun k (w : ℕ → ℝ) ↦ S_arr (k + 1) w - S_arr k w) P_Δ := by
      have hbase : iIndepFun (fun k (w : ℕ → ℝ) ↦ w k) P_Δ :=
        iIndepFun_infinitePi (P := fun _ : ℕ ↦ expMeasure lam) (X := fun _ x ↦ x)
          fun _ ↦ measurable_id
      simpa [S_arr, Finset.sum_range_succ] using hbase
    have hstep := ae_tendsto_arrival_atTop_of_exp (P := P_Δ) (T_arr := S_arr) hlam
      (fun _ ↦ Finset.sum_range_zero _) hind_Δ
      (fun k ↦ by
        simpa [S_arr, Finset.sum_range_succ] using
          (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure lam) k).hasLaw)
    filter_upwards [hstep] with w ⟨hpos, htop⟩
    exact ⟨fun k ↦ by simpa [S_arr, Finset.sum_range_succ] using hpos k, htop⟩
  have hae_cover : ∀ᵐ w ∂P_Δ, w ∈ ⋃ n : ℕ, C n := by
    filter_upwards [hae_Δ] with w ⟨hpos, htop⟩
    have hsm : StrictMono (fun k ↦ S_arr k w) := strictMono_nat_of_lt_succ fun k ↦ by
      simp only [S_arr, Finset.sum_range_succ]; linarith [hpos k]
    obtain ⟨K, hK⟩ := (tendsto_atTop.mp htop (T + 1)).exists_forall_of_atTop
    have hbdd : BddAbove {k : ℕ | S_arr k w ≤ T} :=
      ⟨K, fun k (hk : S_arr k w ≤ T) ↦ by by_contra! hgt; linarith [hK k hgt.le]⟩
    have h0 : 0 ∈ {k : ℕ | S_arr k w ≤ T} := by simp [S_arr, hT.le]
    set n := sSup {k : ℕ | S_arr k w ≤ T}
    refine Set.mem_iUnion.mpr ⟨n, hpos, Nat.sSup_mem ⟨0, h0⟩ hbdd, ?_⟩
    by_contra! hle
    exact Nat.not_succ_le_self n (le_csSup hbdd hle)
  have hN_on_C : ∀ n w, w ∈ C n → N_can T w = n ∧
      ∀ r ∈ Set.Icc 0 T, (∀ u : ℕ → ℝ,
        ∑ i ∈ Finset.range (N_can r w), u i =
          ∑ i : Fin n, (Set.Iic r).indicator (fun _ ↦ u i.val)
            (partialSumFin n (fun j : Fin n ↦ w j.val) i)) := by
    intro n w hw
    have hsm : StrictMono (fun k ↦ S_arr k w) := strictMono_nat_of_lt_succ fun k ↦ by
      simp only [S_arr, Finset.sum_range_succ]; linarith [hw.1 k]
    have hN_T : N_can T w = n := by
      change arrivalEpochCount S_arr T w = n
      rw [arrivalEpochCount_apply]
      have hset : {k : ℕ | S_arr k w ≤ T} = {k : ℕ | k ≤ n} := by
        ext k; simp only [Set.mem_ofPred_eq]
        refine ⟨fun hk ↦ ?_, fun hk ↦ (hsm.monotone hk).trans hw.2.1⟩
        by_contra! hgt
        linarith [hw.2.2, hsm.monotone (show n + 1 ≤ k by omega)]
      rw [hset]
      exact le_antisymm (csSup_le ⟨0, Nat.zero_le n⟩ fun _ hk ↦ hk)
        (le_csSup ⟨n, fun _ hk ↦ hk⟩ (Set.mem_ofPred_eq.mpr le_rfl))
    refine ⟨hN_T, fun r hr u ↦ ?_⟩
    have hbdd_r : BddAbove {k : ℕ | S_arr k w ≤ r} :=
      ⟨n, fun k (hk : S_arr k w ≤ r) ↦ by
        by_contra! hgt; linarith [hw.2.2, hr.2, hsm.monotone (show n + 1 ≤ k by omega)]⟩
    have h0_r : 0 ∈ {k : ℕ | S_arr k w ≤ r} := by simp [S_arr, hr.1]
    have hNr_le : N_can r w ≤ n := by
      rw [show N_can r w = sSup {k : ℕ | S_arr k w ≤ r} from arrivalEpochCount_apply S_arr r w]
      exact csSup_le ⟨0, h0_r⟩ fun k (hk : S_arr k w ≤ r) ↦ by
        by_contra! hgt; linarith [hw.2.2, hr.2, hsm.monotone (show n + 1 ≤ k by omega)]
    have hpart_eq : ∀ i : Fin n,
        partialSumFin n (fun j : Fin n ↦ w j.val) i = S_arr (i.val + 1) w := fun i ↦ by
      simp only [partialSumFin, S_arr]
      rw [← Fin.sum_univ_eq_sum_range (fun j ↦ w j) (i.val + 1)]
      refine Finset.sum_bij
        (fun j hj ↦ ⟨j.val, Nat.lt_succ_of_le (Fin.val_le_of_le (Finset.mem_filter.mp hj).2)⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun k _ ↦ ⟨⟨k.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_le_mk.mpr (by omega)⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    have hiff : ∀ i : Fin n, S_arr (i.val + 1) w ≤ r ↔ i.val < N_can r w := fun i ↦ by
      rw [show N_can r w = sSup {k : ℕ | S_arr k w ≤ r} from arrivalEpochCount_apply S_arr r w]
      refine ⟨fun hle ↦ Nat.lt_of_succ_le (le_csSup hbdd_r hle), fun hlt ↦ ?_⟩
      exact (hsm.monotone (Nat.succ_le_of_lt hlt)).trans (Nat.sSup_mem ⟨0, h0_r⟩ hbdd_r)
    calc ∑ i ∈ Finset.range (N_can r w), u i
        = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < N_can r w), u i.val := by
            refine Finset.sum_bij (fun k hk ↦ ⟨k, (Finset.mem_range.mp hk).trans_le hNr_le⟩)
              (fun k hk ↦ by simp [Finset.mem_range.mp hk])
              (fun _ _ _ _ h ↦ Fin.mk.inj h)
              (fun i hi ↦ ⟨i.val, Finset.mem_range.mpr (Finset.mem_filter.mp hi).2, Fin.eta i _⟩)
              (fun _ _ ↦ rfl)
      _ = ∑ i : Fin n, (Set.Iic r).indicator (fun _ ↦ u i.val)
            (partialSumFin n (fun j : Fin n ↦ w j.val) i) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hpart_eq i, Set.indicator_apply]
            simp [Set.mem_Iic, hiff i]
  have hae_U : ∀ᵐ u ∂P_U, ∀ i, 0 ≤ u i :=
    ae_all_iff.mpr fun i ↦ by
      have hmap : P_U.map (fun w : ℕ → ℝ ↦ w i) = μU :=
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μU) i).map_eq
      have hμU_nn : ∀ᵐ x ∂μU, x ∈ Set.Ici (0 : ℝ) := by
        rw [ae_iff]
        exact measure_mono_null (fun x hx ↦ Set.mem_Iio.mpr (not_le.mp hx)) h_supp
      exact (ae_map_iff (measurable_pi_apply i).aemeasurable measurableSet_Ici).mp
        (hmap.symm ▸ hμU_nn)
  let Surv : Set ((ℕ → ℝ) × (ℕ → ℝ)) :=
    {p | ∀ t ∈ Set.Icc 0 T, (∑ i ∈ Finset.range (N_can t p.1), p.2 i) ≤ c * t}
  let piece : ℕ → Set ((ℕ → ℝ) × (ℕ → ℝ)) := fun n ↦
    {p | p.1 ∈ C n ∧ (∀ i : Fin n, 0 ≤ p.2 i.val) ∧
      partialSumFin n (fun j : Fin n ↦ p.1 j.val) ∈
        uniformArrivalSurvSet T c (fun i : Fin n ↦ p.2 i.val)}
  have hpiece_meas : ∀ n, MeasurableSet (piece n) := fun n ↦ by
    have hm1 : Measurable fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦
        (partialSumFin n (fun j : Fin n ↦ p.1 j.val), fun i : Fin n ↦ p.2 i.val) :=
      ((measurable_partialSumFin n).comp
        (measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j.val).comp measurable_fst)).prodMk
        (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.val).comp measurable_snd)
    exact ((hC_meas n).preimage measurable_fst).inter
      ((measurableSet_uniformArrivalSurvSet_prod hT.le hc.le).preimage hm1)
  have hSurv_ae : Surv =ᵐ[P_Δ.prod P_U] ⋃ n : ℕ, piece n := by
    have hprod_ae : ∀ᵐ p : (ℕ → ℝ) × (ℕ → ℝ) ∂(P_Δ.prod P_U),
        p.1 ∈ (⋃ n : ℕ, C n) ∧ ∀ i, 0 ≤ p.2 i :=
      (Measure.quasiMeasurePreserving_fst.ae hae_cover).and
        (Measure.quasiMeasurePreserving_snd.ae hae_U)
    filter_upwards [hprod_ae] with ⟨w, u⟩ ⟨hw_cov, hu_nn⟩
    obtain ⟨n, hwn⟩ := Set.mem_iUnion.mp hw_cov
    simp only [Surv, Set.mem_ofPred_eq, Set.mem_iUnion, piece,
      mem_uniformArrivalSurvSet_iff]
    refine ⟨fun hsurv ↦ ⟨n, hwn, fun i ↦ hu_nn i.val, fun r hr ↦ ?_⟩,
      fun ⟨m, hwm, _, hsurv⟩ r hr ↦ ?_⟩
    · rw [← (hN_on_C n w hwn).2 r hr u]; exact hsurv r hr
    · rw [(hN_on_C m w hwm).2 r hr u]; exact hsurv r hr
  have hpiece_disj : Pairwise (Disjoint on piece) := fun m n hmn ↦
    Set.disjoint_left.mpr fun p hm hn ↦ Set.disjoint_left.mp (hC_disj hmn) hm.1 hn.1
  have hpiece_val : ∀ n : ℕ, (P_Δ.prod P_U) (piece n) =
      P_Δ (C n) * ∫⁻ u, ENNReal.ofReal
        (max (1 - (∑ i ∈ Finset.range n, u i) / (c * T)) 0) ∂P_U := by
    intro n
    let Q_n : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μU
    let _ : IsProbabilityMeasure Q_n := inferInstance
    let πU : (ℕ → ℝ) → (Fin n → ℝ) := fun u i ↦ u i.val
    have hπU_meas : Measurable πU := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
    have hπU_map : P_U.map πU = Q_n := infinitePi_map_prefix μU n
    let E_n : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
      {p | (∀ i, 0 ≤ p.2 i) ∧ p.1 ∈ uniformArrivalSurvSet T c p.2}
    have hEn_meas : MeasurableSet E_n := measurableSet_uniformArrivalSurvSet_prod hT.le hc.le
    let g : (Fin n → ℝ) → ℝ≥0∞ := fun v ↦ Q_n ((fun u ↦ (v, u)) ⁻¹' E_n)
    have hg_meas : Measurable g := measurable_measure_prodMk_left hEn_meas
    have hg_perm : ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ), g (v ∘ σ) = g v := fun σ v ↦ by
      have hmp : MeasurePreserving (fun u : Fin n → ℝ ↦ u ∘ σ.symm) Q_n Q_n := by
        convert measurePreserving_piCongrLeft (fun _ : Fin n ↦ μU) σ using 1
        funext u i; simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
      have hpre : (fun u ↦ (v ∘ σ, u)) ⁻¹' E_n =
          (fun u ↦ u ∘ σ.symm) ⁻¹' ((fun u ↦ (v, u)) ⁻¹' E_n) := by
        ext u
        simp only [Set.mem_preimage, E_n, Set.mem_ofPred_eq, Function.comp_apply]
        have hu_iff : (∀ i, 0 ≤ u i) ↔ (∀ i, 0 ≤ u (σ.symm i)) :=
          ⟨fun h i ↦ h (σ.symm i), fun h i ↦ by simpa using h (σ i)⟩
        have hcomp : (u ∘ σ.symm) ∘ σ = u := by ext i; simp
        rw [hu_iff, ← uniformArrivalSurvSet_comp_perm σ v (u ∘ σ.symm), hcomp]
      have hslice_m : MeasurableSet ((fun u ↦ (v, u)) ⁻¹' E_n) :=
        hEn_meas.preimage (measurable_const.prodMk measurable_id)
      dsimp only [g]
      rw [hpre, hmp.measure_preimage hslice_m.nullMeasurableSet]
    have hprod_eq : (P_Δ.prod P_U) (piece n) =
        ∫⁻ w in C n, g (partialSumFin n (fun j : Fin n ↦ w j.val)) ∂P_Δ := by
      rw [Measure.prod_apply (hpiece_meas n), ← lintegral_indicator (hC_meas n)]
      refine lintegral_congr fun w ↦ ?_
      by_cases hw : w ∈ C n
      · rw [Set.indicator_of_mem hw]
        have hpre : Prod.mk w ⁻¹' piece n =
            πU ⁻¹' ((fun u ↦ (partialSumFin n (fun j : Fin n ↦ w j.val), u)) ⁻¹' E_n) := by
          ext u; simp [piece, hw, E_n, πU]
        have hslice_m : MeasurableSet
            ((fun u ↦ (partialSumFin n (fun j : Fin n ↦ w j.val), u)) ⁻¹' E_n) :=
          hEn_meas.preimage (measurable_const.prodMk measurable_id)
        rw [hpre, ← Measure.map_apply hπU_meas hslice_m, hπU_map]
      · rw [Set.indicator_of_notMem hw]
        have hempty : Prod.mk w ⁻¹' piece n = ∅ := by ext u; simp [piece, hw]
        rw [hempty, measure_empty]
    let πΔ : (ℕ → ℝ) → (Fin (n + 1) → ℝ) := fun w j ↦ w j.val
    have hπΔ_meas : Measurable πΔ := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.val
    let A : Set (Fin (n + 1) → ℝ) :=
      {w | (∀ j, 0 < w j) ∧ (∑ j : Fin n, w j.castSucc) ≤ T ∧ T < ∑ j : Fin (n + 1), w j}
    have hA_meas : MeasurableSet A := measurableSet_poissonCell n T
    have hC_ae : C n =ᵐ[P_Δ] πΔ ⁻¹' A := by
      filter_upwards [hae_Δ] with w ⟨hpos, _⟩
      simp [C, A, πΔ, hpos, S_arr, Fin.sum_univ_eq_sum_range]
    have hg_init : Measurable fun z : Fin (n + 1) → ℝ ↦ g (partialSumFin n (Fin.init z)) :=
      hg_meas.comp ((measurable_partialSumFin n).comp
        (measurable_pi_iff.mpr fun (j : Fin n) ↦ measurable_pi_apply j.castSucc))
    rw [hprod_eq, setLIntegral_congr hC_ae,
      show (∫⁻ w in πΔ ⁻¹' A, g (partialSumFin n fun j : Fin n ↦ w j.val) ∂P_Δ) =
        ∫⁻ w in πΔ ⁻¹' A, g (partialSumFin n (Fin.init (πΔ w))) ∂P_Δ from rfl,
      ← setLIntegral_map hA_meas hg_init hπΔ_meas,
      infinitePi_map_prefix, lintegral_poisson_simplex_eq_uniform hlam hT hg_meas hg_perm,
      ← canonical_poisson_count_prob hlam hT n]
    congr 1
    have hballot : ∫⁻ v, g v ∂(Measure.pi fun _ : Fin n ↦ uniformMeasure 0 T) =
        ∫⁻ u, ENNReal.ofReal (max (1 - (∑ i : Fin n, u i) / (c * T)) 0) ∂Q_n := by
      calc ∫⁻ v, g v ∂(Measure.pi fun _ : Fin n ↦ uniformMeasure 0 T)
          = ((Measure.pi fun _ : Fin n ↦ uniformMeasure 0 T).prod Q_n) E_n :=
              (Measure.prod_apply hEn_meas).symm
        _ = ∫⁻ u, (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 T)
              ((fun v ↦ (v, u)) ⁻¹' E_n) ∂Q_n := Measure.prod_apply_symm hEn_meas
        _ = ∫⁻ u, ENNReal.ofReal (max (1 - (∑ i : Fin n, u i) / (c * T)) 0) ∂Q_n := by
              have hnn_m : MeasurableSet {u : Fin n → ℝ | ∀ i, 0 ≤ u i} := by
                rw [show {u : Fin n → ℝ | ∀ i, 0 ≤ u i} = ⋂ i, {u | 0 ≤ u i} by ext; simp]
                exact MeasurableSet.iInter fun i ↦
                  measurableSet_le measurable_const (measurable_pi_apply i)
              have hQn_nn : ∀ᵐ u ∂Q_n, ∀ i, 0 ≤ u i := by
                rw [← hπU_map, ae_map_iff hπU_meas.aemeasurable hnn_m]
                filter_upwards [hae_U] with u hu i; exact hu i.val
              refine lintegral_congr_ae ?_
              filter_upwards [hQn_nn] with u hu
              rw [show (fun v ↦ (v, u)) ⁻¹' E_n = uniformArrivalSurvSet T c u by
                  ext v; simp [E_n, hu],
                pi_uniformMeasure_uniformArrivalSurvSet hT hc hu]
    have hφ_m : Measurable fun u : Fin n → ℝ ↦
        ENNReal.ofReal (max (1 - (∑ i : Fin n, u i) / (c * T)) 0) :=
      ENNReal.measurable_ofReal.comp
        ((measurable_const.sub ((Finset.measurable_sum _ fun i _ ↦
          measurable_pi_apply i).div_const _)).max measurable_const)
    rw [hballot, ← hπU_map, lintegral_map hφ_m hπU_meas]
    refine lintegral_congr fun u ↦ ?_
    simp [πU, Fin.sum_univ_eq_sum_range]
  have hsum_rhs :
      (∑' n : ℕ, P_Δ (C n) * ∫⁻ u, ENNReal.ofReal
        (max (1 - (∑ i ∈ Finset.range n, u i) / (c * T)) 0) ∂P_U) =
        ∫⁻ p, ENNReal.ofReal
          (max (1 - (∑ i ∈ Finset.range (N_can T p.1), p.2 i) / (c * T)) 0) ∂(P_Δ.prod P_U) := by
    let N_meas : (ℕ → ℝ) → ℕ := fun w ↦ if h : ∃ n, w ∈ C n then Classical.choose h else 0
    have hN_meas_eq : ∀ n w, w ∈ C n → N_meas w = n := fun n w hw ↦ by
      have hex : ∃ m, w ∈ C m := ⟨n, hw⟩
      rw [show N_meas w = Classical.choose hex from dite_eq_left hex]
      by_contra hne
      exact Set.disjoint_left.mp (hC_disj hne) (Classical.choose_spec hex) hw
    have hN_meas : Measurable N_meas := measurable_to_countable' fun k ↦ by
      cases k with
      | zero =>
          have heq : N_meas ⁻¹' {0} = (⋃ m : ℕ, C (m + 1))ᶜ := by
            ext w
            simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion]
            refine ⟨fun h0 ⟨m, hwm⟩ ↦ ?_, fun hnot ↦ ?_⟩
            · rw [hN_meas_eq (m + 1) w hwm] at h0; omega
            · by_cases h0c : w ∈ C 0
              · exact hN_meas_eq 0 w h0c
              · refine dite_eq_right fun ⟨n, hwn⟩ ↦ ?_
                cases n with
                | zero => exact h0c hwn
                | succ m => exact hnot ⟨m, hwn⟩
          rw [heq]; exact (MeasurableSet.iUnion fun m ↦ hC_meas (m + 1)).compl
      | succ m =>
          have heq : N_meas ⁻¹' {m + 1} = C (m + 1) := by
            ext w; simp only [Set.mem_preimage, Set.mem_singleton_iff]
            refine ⟨fun hm ↦ ?_, fun hw ↦ hN_meas_eq (m + 1) w hw⟩
            by_cases hex : ∃ n, w ∈ C n
            · rw [show N_meas w = Classical.choose hex from dite_eq_left hex] at hm
              exact hm ▸ Classical.choose_spec hex
            · rw [show N_meas w = 0 from dite_eq_right hex] at hm; omega
          rw [heq]; exact hC_meas (m + 1)
    let f_meas : (ℕ → ℝ) × (ℕ → ℝ) → ℝ≥0∞ := fun p ↦
      ENNReal.ofReal (max (1 - (∑ i ∈ Finset.range (N_meas p.1), p.2 i) / (c * T)) 0)
    have hf_meas : Measurable f_meas := by
      have hsum_m : Measurable fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦
          ∑ i ∈ Finset.range (N_meas p.1), p.2 i :=
        (measurable_from_prod_countable_right
          (f := fun q : ℕ × (ℕ → ℝ) ↦ ∑ i ∈ Finset.range q.1, q.2 i)
          fun m ↦ Finset.measurable_sum (Finset.range m) fun i _ ↦ measurable_pi_apply i).comp
          ((hN_meas.comp measurable_fst).prodMk measurable_snd)
      exact ENNReal.measurable_ofReal.comp
        ((measurable_const.sub (hsum_m.div_const _)).max measurable_const)
    have hf_ae : (fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ ENNReal.ofReal
        (max (1 - (∑ i ∈ Finset.range (N_can T p.1), p.2 i) / (c * T)) 0)) =ᵐ[P_Δ.prod P_U]
        f_meas := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae_cover] with ⟨w, u⟩ hw_cov
      obtain ⟨n, hwn⟩ := Set.mem_iUnion.mp hw_cov
      dsimp only [f_meas]
      rw [(hN_on_C n w hwn).1, hN_meas_eq n w hwn]
    rw [lintegral_congr_ae hf_ae, lintegral_prod _ hf_meas.aemeasurable]
    have hsplit_Δ : P_Δ = Measure.sum fun n : ℕ ↦ P_Δ.restrict (C n) := by
      rw [← Measure.restrict_iUnion hC_disj hC_meas, Measure.restrict_eq_self_of_ae_mem hae_cover]
    conv_rhs => rw [hsplit_Δ, lintegral_sum_measure]
    refine tsum_congr fun n ↦ ?_
    symm
    have hcongr_n : EqOn (fun w : ℕ → ℝ ↦ ∫⁻ y, f_meas (w, y) ∂P_U)
        (fun _ ↦ ∫⁻ y, ENNReal.ofReal
          (max (1 - (∑ i ∈ Finset.range n, y i) / (c * T)) 0) ∂P_U) (C n) :=
      fun w hw ↦ by dsimp only [f_meas]; rw [hN_meas_eq n w hw]
    rw [setLIntegral_congr_fun (hC_meas n) hcongr_n, setLIntegral_const, mul_comm]
  dsimp only
  change (P_Δ.prod P_U) Surv = _
  rw [measure_congr hSurv_ae, measure_iUnion hpiece_disj hpiece_meas]
  simp_rw [hpiece_val]
  exact hsum_rhs

end PoissonSimplexBridge

end ProbabilityTheory

end
