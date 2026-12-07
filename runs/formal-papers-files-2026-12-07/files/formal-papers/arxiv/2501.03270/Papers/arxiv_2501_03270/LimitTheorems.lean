module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kosto V. Mitov, Nikolay M. Yanev, "Markov
   branching process with infinite variance and non-homogeneous immigration with infinite mean",
   arXiv:2501.03270, https://arxiv.org/abs/2501.03270v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_03270.KernelAsymptotics
public import PaperLib.Probability.MarkovBranching.LimitDistributions
public import PaperLib.Probability.MarkovBranching.StationaryImmigration

import Papers.arxiv_2501_03270.TauberianHelpers
import PaperLib.Probability.MarkovBranching.ParameterizedConvolutions
import PaperLib.Probability.MarkovBranching.TailConvolutions
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Limit Theorems for Critical MBPNPI with Finite Mean Immigration (Section 5)

Formalizes Section 5 (Theorems 5.1–5.2, Remark 5.1, and Comments 5.1–5.2) of Mitov and Yanev
(arXiv:2501.03270v1) under standard Lean axioms:
- Integrability of the stationary integrand and the stationary discrete limit law $\pi$ on
  $\mathbb{N}$ (`stationaryLimitPMF`),
- Theorem 5.1: conditional PGF, PMF, Laplace transform, and CDF limits in the
  finite-intensity, finite-mean-kernel regime $\theta \ge 1$, $\alpha / \gamma \ge 1$,
  $R < \infty$, $Q < \infty$ across the three subcases $q(t) = o(r(t))$, $r(t) = o(q(t))$, and
  $r(t) / q(t) \to d \in (0, \infty)$ (with the sharp continuity condition $x \ne 0$ in `(iii)`),
- Remark 5.1 (`remark_5_1_stationary_pgf`): integral ratio formula for the stationary PGF,
- Comment 5.1: explicit evaluation of $\int_0^s \frac{1 - g(u)}{f(u) - u}\,du$
  when $L \equiv 1/(1+\gamma)$ and $l \equiv 1$ for $\alpha > \gamma$ and at the logarithmic
  boundary $\alpha = \gamma$, plus Feller Tauberian tail decay of $D(\alpha, \gamma)$ for
  $\alpha \in (0, 1)$,
- Theorem 5.2 and Comment 5.2: boundary extensions to
  $\theta = 1$, $R(t) \to \infty$, $\alpha / \gamma > 1$ and $\theta > 1$, $\alpha / \gamma = 1$,
  $Q(t) \to \infty$.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory Topology

namespace Papers.arxiv_2501_03270

namespace IsCriticalMBPNPI

variable {μ : ℝ} {ν η : PMF ℕ} {r : ℝ → ℝ} {γ α θ : ℝ} {L l LR : ℝ → ℝ}

/-! ### 1. Stationary Integrand, Stationary Limit PMF, and Private Asymptotic Helpers -/

private lemma tsum_nu_mean_eq_one (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) :
    ∑' k : ℕ, (k : ℝ) * (ν k).toReal = 1 := by
  have hm := h.offspringMean_eq_one
  rw [offspringMean_def, integral_countable h.hasFiniteOffspringMean.2] at hm
  simpa [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    smul_eq_mul, mul_comm] using hm

private lemma qZero_pos (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) {u : ℝ} (hu : 0 ≤ u) :
    0 < qZero μ ν η u := by
  change 0 < branchingImmigrationQ μ ν η u 0
  rw [branchingImmigrationQ_def]
  exact sub_pos.mpr (h.pgf_eta_lt_one
    ⟨continuousBranchingPGF_nonneg μ ν u le_rfl,
      continuousBranchingPGF_one_time_lt_one h.hμ ν hu ⟨le_rfl, zero_lt_one⟩⟩)

private def qZeroExt (μ : ℝ) (ν η : PMF ℕ) (u : ℝ) : ℝ :=
  if 0 ≤ u then qZero μ ν η u else 0

private lemma qZeroExt_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    qZeroExt μ ν η u = qZero μ ν η u :=
  ite_eq_left hu

private lemma integrableOn_qZeroExt
    (hQ_int : IntegrableOn (qZero μ ν η) (Ioi 0) volume) :
    IntegrableOn (qZeroExt μ ν η) (Ioi 0) volume :=
  hQ_int.congr_fun (fun _ hu ↦ (qZeroExt_of_nonneg hu.le).symm) measurableSet_Ioi

private lemma setIntegral_Ioi_qZeroExt :
    ∫ u in Ioi (0 : ℝ), qZeroExt μ ν η u = qTotal μ ν η :=
  setIntegral_congr_fun measurableSet_Ioi fun _ hu ↦ qZeroExt_of_nonneg hu.le

private lemma isRegularlyVarying_qZeroExt (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) :
    IsRegularlyVarying (qZeroExt μ ν η) (-(α / γ)) := by
  rw [← neg_div]
  exact h.isRegularlyVarying_qZero.congr
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ hu ↦ (qZeroExt_of_nonneg hu).symm)

private lemma qTotal_pos (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hQ_int : IntegrableOn (qZero μ ν η) (Ioi 0) volume) :
    0 < qTotal μ ν η := by
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun u _ ↦ h.q_nonneg u ⟨le_rfl, zero_le_one⟩)
    hQ_int).mpr ?_
  have hsub : Ioi (0 : ℝ) ⊆ Function.support (qZero μ ν η) ∩ Ioi 0 := fun u hu ↦
    ⟨(h.qZero_pos hu.le).ne', hu⟩
  exact lt_of_lt_of_le (by simp) (measure_mono hsub)

private lemma rTotal_pos (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hR_int : IntegrableOn r (Ioi 0) volume) :
    0 < ∫ u in Ioi (0 : ℝ), r u := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((eventually_gt_atTop (0 : ℝ)).and h.isRegularlyVarying_r.1)
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ h.hr_nn u hu.le) hR_int).mpr ?_
  have hsub : Ioo T (T + 1) ⊆ Function.support r ∩ Ioi 0 := fun u hu ↦
    ⟨(hT u hu.1.le).2.ne', (hT T le_rfl).1.trans hu.1⟩
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (by linarith)

/-- Integrability of $(1 - g(u)) / (\mu (f(u) - u))$ on $(0, 1)$ whenever
$Q = \int_0^\infty q(u)\,du < \infty$ (Proposition 3.1 / Remark 5.1). -/
theorem integrableOn_stationaryIntegrand (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hQ_int : IntegrableOn (qZero μ ν η) (Ioi 0) volume) :
    IntegrableOn (fun u ↦ (1 - TauCeti.Probability.pgf id η.toMeasure u) /
      (μ * (TauCeti.Probability.pgf id ν.toMeasure u - u))) (Ioo 0 1) volume := by
  have hQ_pos : 0 < qTotal μ ν η := h.qTotal_pos hQ_int
  have hp := (h.proposition_3_1 hQ_int).2
  have hint_01 : IntervalIntegrable (fun u ↦ (1 - TauCeti.Probability.pgf id η.toMeasure u) /
      (μ * (TauCeti.Probability.pgf id ν.toMeasure u - u))) volume 0 1 := by
    by_contra hnot
    rw [intervalIntegral.integral_undef hnot] at hp
    linarith
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint_01).mono_set
    Ioo_subset_Ioc_self

/-- The limiting stationary discrete probability distribution $\pi$ on $\mathbb{N}$ in
Theorem 5.1-(i) and Theorem 5.2-(i), with $\pi(\{0\}) = 0$ and PGF $1 - \Delta(s) / Q$. -/
def stationaryLimitPMF (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hQ_int : IntegrableOn (qZero μ ν η) (Ioi 0) volume) : PMF ℕ :=
  stationaryImmigrationPMF ν η μ h.tsum_nu_mean_eq_one h.nu_one_lt_one h.eta_zero_lt_one h.hμ
    (h.integrableOn_stationaryIntegrand hQ_int)

/-- The probability generating function of `h.stationaryLimitPMF hQ_int` on $[0, 1]$ equals
$1 - \Delta(s) / Q$. -/
theorem pgf_stationaryLimitPMF (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hQ_int : IntegrableOn (qZero μ ν η) (Ioi 0) volume)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    TauCeti.Probability.pgf id (h.stationaryLimitPMF hQ_int).toMeasure s =
      1 - deltaTotal μ ν η s / qTotal μ ν η := by
  have hp := h.proposition_3_1 hQ_int
  rw [stationaryLimitPMF,
    pgf_stationaryImmigrationPMF ν η μ h.tsum_nu_mean_eq_one h.nu_one_lt_one h.eta_zero_lt_one
      h.hμ (h.integrableOn_stationaryIntegrand hQ_int) hs,
    (hp.1 s hs).2, hp.2]

/-- Integrability of $q(t)$ on $(0, \infty)$ whenever $\alpha / \gamma > 1$. -/
theorem integrableOn_qZero_of_one_lt_div (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hαγ : 1 < α / γ) : IntegrableOn (qZero μ ν η) (Ioi 0) volume := by
  let q_ext : ℝ → ℝ := fun t ↦ if 0 ≤ t then qZero μ ν η t else 0
  let L_Q : ℝ → ℝ := fun t ↦ if 0 < t then t ^ (α / γ) * qZero μ ν η t else 0
  have hq_meas : Measurable q_ext := h.measurable_q_Ici ⟨le_rfl, zero_le_one⟩
  have hq_loc : LocallyIntegrableOn q_ext (Ici 0) volume :=
    h.locallyIntegrableOn_qZero.congr
      ((ae_restrict_mem measurableSet_Ici).mono fun t ht ↦ (ite_eq_left ht).symm)
  have hLQ_sv : IsSlowlyVarying L_Q := by
    have h1 : IsSlowlyVarying (fun t ↦ t ^ (α / γ) * qZero μ ν η t) := by
      simpa only [neg_div, neg_neg] using
        isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp h.isRegularlyVarying_qZero
    exact h1.congr ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ (ite_eq_left ht).symm)
  have hint := integrableOn_Ioi_of_gt_one hαγ hLQ_sv hq_meas hq_loc fun t ht ↦ by
    dsimp only [q_ext, L_Q]
    rw [ite_eq_left ht.le, ite_eq_left ht, ← mul_assoc, ← Real.rpow_add ht, neg_add_cancel,
      Real.rpow_zero, one_mul]
  exact hint.congr_fun (fun t ht ↦ ite_eq_left ht.le) measurableSet_Ioi

private lemma qZero_tendsto_zero (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) :
    Tendsto (qZero μ ν η) atTop (𝓝 0) := by
  let q_ext : ℝ → ℝ := fun t ↦ if 0 ≤ t then qZero μ ν η t else 0
  have hq_rv : IsRegularlyVarying q_ext (-α / γ) :=
    h.isRegularlyVarying_qZero.congr
      ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ (ite_eq_left ht).symm)
  have hneg : -α / γ < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr h.hα.1) h.hγ.1
  exact (hq_rv.tendsto_nhds_zero_of_neg (h.measurable_q_Ici ⟨le_rfl, zero_le_one⟩) hneg).congr'
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ ite_eq_left ht)

private lemma eventually_integral_r_pos (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) :
    ∀ᶠ t in atTop, 0 < ∫ u in (0 : ℝ)..t, r u :=
  eventually_pos_integral_of_rpow_mul h.hLR h.hr_loc h.hr_nn h.hr_eq

private lemma eventually_prob_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ImmigrationMark} (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r)) :
    ∀ᶠ t in atTop, P {ω | 0 < immigrationBranchingCount t (N ω)} ≠ 0 := by
  have _ := hN.isProbabilityMeasure
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((eventually_gt_atTop (0 : ℝ)).and h.isRegularlyVarying_r.1)
  filter_upwards [eventually_ge_atTop (T + 1)] with t ht
  have hT_pos : 0 < T := (hT T le_rfl).1
  have ht_pos : 0 < t := by linarith
  have hint_t : IntervalIntegrable (fun u ↦ r (t - u) * qZero μ ν η u) volume 0 t :=
    convolution_intervalIntegrable h.hr_meas h.hr_loc h.antitoneOn_qZero
      (fun u _ ↦ h.q_nonneg u ⟨le_rfl, zero_le_one⟩) ht_pos.le
  have hI0_pos : 0 < branchingImmigrationI μ ν η r t 0 := by
    rw [branchingImmigrationI_def]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint_t.mono_set (uIcc_subset_uIcc_left
        (Icc_subset_uIcc (a := (0 : ℝ)) (b := t) ⟨zero_le_one, by linarith⟩)))
      (hint_t.mono_set (uIcc_subset_uIcc_right
        (Icc_subset_uIcc (a := (0 : ℝ)) (b := t) ⟨zero_le_one, by linarith⟩)))
    have h_tail_nn : 0 ≤ ∫ u in (1 : ℝ)..t, r (t - u) * qZero μ ν η u :=
      intervalIntegral.integral_nonneg (by linarith) fun u hu ↦
        mul_nonneg (h.hr_nn _ (sub_nonneg.mpr hu.2)) (h.qZero_pos (zero_le_one.trans hu.1)).le
    have h_head_pos : 0 < ∫ u in (0 : ℝ)..1, r (t - u) * qZero μ ν η u := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      refine (setIntegral_pos_iff_support_of_nonneg_ae
        ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦
          mul_nonneg (h.hr_nn _ (sub_nonneg.mpr (hu.2.trans (by linarith))))
            (h.qZero_pos hu.1.le).le)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
          (hint_t.mono_set (uIcc_subset_uIcc_left
            (Icc_subset_uIcc (a := (0 : ℝ)) (b := t) ⟨zero_le_one, by linarith⟩))))).mpr ?_
      have hsub : Ioc (0 : ℝ) 1 ⊆
          Function.support (fun u ↦ r (t - u) * qZero μ ν η u) ∩ Ioc 0 1 := fun u hu ↦
        ⟨mul_ne_zero (hT (t - u) (by linarith [hu.2])).2.ne' (h.qZero_pos hu.1.le).ne', hu⟩
      exact lt_of_lt_of_le (by simp) (measure_mono hsub)
    change 0 < ∫ u in (0 : ℝ)..t, r (t - u) * qZero μ ν η u
    linarith
  have hreal_pos : 0 < P.real {ω | 0 < immigrationBranchingCount t (N ω)} := by
    rw [h.prob_pos_eq hN ht_pos.le, immigrationPGF_def]
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hI0_pos))
  intro hzero
  rw [measureReal_def, hzero, ENNReal.toReal_zero] at hreal_pos
  exact lt_irrefl 0 hreal_pos

private lemma abs_one_sub_exp_neg_sub_le_sq {x : ℝ} (hx : 0 ≤ x) :
    |(1 - Real.exp (-x)) - x| ≤ x ^ 2 := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h2 : Real.exp (-x) ≤ 1 - x + x ^ 2 := by
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · simp
    · have hexp_pos : 0 < Real.exp x := Real.exp_pos x
      rw [Real.exp_neg x, inv_le_iff_one_le_mul₀ hexp_pos]
      have h_lin : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
      have h_nonneg : 0 ≤ 1 - x + x ^ 2 := by nlinarith
      nlinarith [sq_nonneg x, mul_nonneg hx_pos.le (sq_nonneg x)]
  rw [abs_le]
  constructor <;> linarith

private lemma tendsto_div_of_div_tendsto_zero {a b : ℝ → ℝ} {L : ℝ}
    (hb_pos : ∀ᶠ t in atTop, 0 < b t) (hb0 : Tendsto b atTop (𝓝 0))
    (ha_nn : ∀ᶠ t in atTop, 0 ≤ a t)
    (hdiv : Tendsto (fun t ↦ a t / b t) atTop (𝓝 L)) :
    Tendsto (fun t ↦ (1 - Real.exp (-a t)) / b t) atTop (𝓝 L) := by
  have ha0 : Tendsto a atTop (𝓝 0) := by
    have hmul : Tendsto (fun t ↦ (a t / b t) * b t) atTop (𝓝 (L * 0)) := hdiv.mul hb0
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [hb_pos] with t hbt
    exact div_mul_cancel₀ _ hbt.ne'
  have h_err : Tendsto (fun t ↦ ((1 - Real.exp (-a t)) - a t) / b t) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hdiv.mul ha0) (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hb_pos, ha_nn] with t hbt hat
    calc ‖((1 - Real.exp (-a t)) - a t) / b t‖
        = |(1 - Real.exp (-a t)) - a t| / b t := by rw [Real.norm_eq_abs, abs_div, abs_of_pos hbt]
      _ ≤ a t ^ 2 / b t := div_le_div_of_nonneg_right (abs_one_sub_exp_neg_sub_le_sq hat) hbt.le
      _ = a t / b t * a t := by ring
  have hsum := hdiv.add h_err
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hb_pos] with t hbt
  field_simp [hbt.ne']
  ring

private lemma tendsto_zero_kernel_ratio_scaled (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun t ↦
      branchingImmigrationQ μ ν η 0 (Real.exp (-lam / branchingScaleW ν (μ * t))) /
        qZero μ ν η t) atTop (𝓝 (lam ^ α)) := by
  let s : ℝ → ℝ := fun t ↦ Real.exp (-lam / branchingScaleW ν (μ * t))
  have hW_top : Tendsto (fun t ↦ branchingScaleW ν (μ * t)) atTop atTop :=
    h.tendsto_scaleW_atTop.comp (tendsto_id.const_mul_atTop h.hμ)
  have hs_mem : ∀ t : ℝ, s t ∈ Ico (0 : ℝ) 1 := fun t ↦
    ⟨(Real.exp_pos _).le, Real.exp_lt_one_iff.mpr
      (div_neg_of_neg_of_pos (neg_lt_zero.mpr hlam)
        (zero_lt_one.trans_le (one_le_branchingScaleW ν (μ * t))))⟩
  have h_one_sub_s : Tendsto (fun t ↦ (1 - s t) * branchingScaleW ν (μ * t)) atTop (𝓝 lam) := by
    have h_exp_lim : Tendsto (fun x : ℝ ↦ (1 - Real.exp (-x)) / x) (𝓝[>] 0) (𝓝 1) := by
      have hd : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x)) 1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).neg.exp).const_sub 1
      exact (hd.tendsto_slope_zero.mono_left
        (nhdsWithin_mono (0 : ℝ) fun _ (hx : _ ∈ Ioi (0 : ℝ)) ↦ ne_of_gt hx)).congr'
        (eventually_mem_nhdsWithin.mono fun x _ ↦ by simp [div_eq_mul_inv, mul_comm])
    have h_pos_arg : Tendsto (fun t ↦ lam / branchingScaleW ν (μ * t)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hW_top).const_mul lam)
        (Eventually.of_forall fun t ↦
          div_pos hlam (zero_lt_one.trans_le (one_le_branchingScaleW ν (μ * t))))
    have h_mul := (h_exp_lim.comp h_pos_arg).const_mul lam
    rw [mul_one] at h_mul
    refine h_mul.congr fun t ↦ ?_
    have hW_pos : 0 < branchingScaleW ν (μ * t) :=
      zero_lt_one.trans_le (one_le_branchingScaleW ν (μ * t))
    dsimp only [s, Function.comp_apply]
    rw [show -lam / branchingScaleW ν (μ * t) = -(lam / branchingScaleW ν (μ * t)) by ring]
    field_simp [hW_pos.ne']
  let l_meas : ℝ → ℝ := fun x ↦
    if 1 ≤ x then x ^ α * (1 - TauCeti.Probability.pgf id η.toMeasure (1 - x⁻¹)) else 0
  have hl_meas_fun : Measurable l_meas := by
    have hcont : ContinuousOn (fun x : ℝ ↦
        x ^ α * (1 - TauCeti.Probability.pgf id η.toMeasure (1 - x⁻¹))) (Ici 1) := by
      refine (Real.continuous_rpow_const h.hα.1.le).continuousOn.mul
        (continuousOn_const.sub ((continuousOn_pmf_pgf_Icc η).comp
          (continuousOn_const.sub (continuousOn_id.inv₀ fun x hx ↦
            (zero_lt_one.trans_le hx).ne'))
          fun x hx ↦ ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ hx),
            sub_le_self 1 (inv_nonneg.mpr (zero_le_one.trans hx))⟩))
    have h_eq : l_meas = Function.extend (Subtype.val : Ici (1 : ℝ) → ℝ)
        (fun x : Ici (1 : ℝ) ↦
          x.1 ^ α * (1 - TauCeti.Probability.pgf id η.toMeasure (1 - x.1⁻¹))) (fun _ ↦ 0) := by
      ext x
      by_cases hx : 1 ≤ x
      · have hmem : x ∈ Ici (1 : ℝ) := hx
        dsimp only [l_meas]
        simp [hx, Subtype.val_injective.extend_apply _ _ ⟨x, hmem⟩]
      · dsimp only [l_meas]; simp [hx]
    rw [h_eq]
    exact (MeasurableEmbedding.subtype_coe measurableSet_Ici).measurable_extend
      (continuousOn_iff_continuous_domRestrict.mp hcont).measurable measurable_const
  have hl_eq_meas : l =ᶠ[atTop] l_meas := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hsx : 1 - x⁻¹ ∈ Ico (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ hx.le),
        sub_lt_self 1 (inv_pos.mpr (zero_lt_one.trans hx))⟩
    dsimp only [l_meas]
    rw [ite_eq_left hx.le, h.hg (1 - x⁻¹) hsx, show 1 - (1 - x⁻¹) = x⁻¹ by ring, inv_inv,
      sub_sub_cancel, Real.inv_rpow (zero_lt_one.trans hx).le, mul_inv_cancel_left₀
        (Real.rpow_pos_of_pos (zero_lt_one.trans hx) α).ne']
  have hl_sv : IsSlowlyVarying l_meas := h.hl.congr hl_eq_meas
  have hunif := hl_sv.tendstoUniformlyOn_div hl_meas_fun
    (a := lam⁻¹ / 2) (b := 2 * lam⁻¹) (half_pos (inv_pos.mpr hlam))
  have h_inv_ratio : Tendsto (fun t ↦ (1 - s t)⁻¹ / branchingScaleW ν (μ * t))
      atTop (𝓝 lam⁻¹) := by
    have h_inv := h_one_sub_s.inv₀ hlam.ne'
    refine h_inv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
    have hW_pos : 0 < branchingScaleW ν (μ * t) :=
      zero_lt_one.trans_le (one_le_branchingScaleW ν (μ * t))
    field_simp [(sub_pos.mpr (hs_mem t).2).ne', hW_pos.ne']
  have hl_ratio : Tendsto (fun t ↦ l (1 - s t)⁻¹ / l (branchingScaleW ν (μ * t)))
      atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop] at h_inv_ratio ⊢
    intro ε hε
    obtain ⟨U₁, hU₁⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif ε hε)
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp <|
      (hW_top.eventually_gt_atTop (max 1 U₁)).and <|
      (eventually_atTop.mpr (h_inv_ratio (lam⁻¹ / 2) (half_pos (inv_pos.mpr hlam))))
    refine ⟨T₁, fun t ht ↦ ?_⟩
    obtain ⟨hWt_gt, hrat_b⟩ := hT₁ t ht
    have hWt1 : 1 < branchingScaleW ν (μ * t) := (le_max_left 1 U₁).trans_lt hWt_gt
    have hWt_pos : 0 < branchingScaleW ν (μ * t) := zero_lt_one.trans hWt1
    have h1st_gt : 1 < (1 - s t)⁻¹ :=
      (one_lt_inv₀ (sub_pos.mpr (hs_mem t).2)).mpr (sub_lt_self 1 (Real.exp_pos _))
    rw [Real.dist_eq, abs_lt] at hrat_b
    have hmem : (1 - s t)⁻¹ / branchingScaleW ν (μ * t) ∈ Icc (lam⁻¹ / 2) (2 * lam⁻¹) :=
      ⟨by linarith, by linarith⟩
    have hu := hU₁ _ ((le_max_right 1 U₁).trans_lt hWt_gt).le _ hmem
    rw [div_mul_cancel₀ _ hWt_pos.ne'] at hu
    have heq1 : l (1 - s t)⁻¹ = l_meas (1 - s t)⁻¹ := by
      dsimp only [l_meas]
      rw [ite_eq_left h1st_gt.le, inv_inv, sub_sub_cancel, h.hg (s t) (hs_mem t), sub_sub_cancel,
        Real.inv_rpow (sub_nonneg.mpr (hs_mem t).2.le),
        inv_mul_cancel_left₀ (Real.rpow_pos_of_pos (sub_pos.mpr (hs_mem t).2) α).ne']
    have heq2 : l (branchingScaleW ν (μ * t)) = l_meas (branchingScaleW ν (μ * t)) := by
      have hsW : 1 - (branchingScaleW ν (μ * t))⁻¹ ∈ Ico (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ hWt1.le), sub_lt_self 1 (inv_pos.mpr hWt_pos)⟩
      dsimp only [l_meas]
      rw [ite_eq_left hWt1.le, h.hg (1 - (branchingScaleW ν (μ * t))⁻¹) hsW,
        show 1 - (1 - (branchingScaleW ν (μ * t))⁻¹) = (branchingScaleW ν (μ * t))⁻¹ by ring,
        inv_inv, sub_sub_cancel, Real.inv_rpow hWt_pos.le,
        mul_inv_cancel_left₀ (Real.rpow_pos_of_pos hWt_pos α).ne']
    rwa [heq1, heq2, dist_comm]
  have h_pow_lim : Tendsto (fun t ↦ ((1 - s t) * branchingScaleW ν (μ * t)) ^ α)
      atTop (𝓝 (lam ^ α)) :=
    ((continuous_id.continuousAt.rpow_const (Or.inl hlam.ne')).tendsto.comp h_one_sub_s)
  have h_prod := h_pow_lim.mul hl_ratio
  rw [mul_one] at h_prod
  refine h_prod.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    hW_top.eventually_gt_atTop (1 : ℝ)] with t ht hWt1
  have hWt_pos : 0 < branchingScaleW ν (μ * t) := zero_lt_one.trans hWt1
  rw [branchingImmigrationQ_def, continuousBranchingPGF_zero_time h.hμ ν (s t),
    h.hg (s t) (hs_mem t), sub_sub_cancel, h.qZero_eq_inv_psi_W ht,
    h.immigrantScalePsi_eq hWt1, inv_div,
    Real.mul_rpow (sub_nonneg.mpr (hs_mem t).2.le) hWt_pos.le]
  dsimp only [s]
  field_simp [(h.l_pos hWt1).ne', hWt_pos.ne']

private lemma tendsto_scaled_I_div_integral_r_mul_qZero
    (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) (hθ : 1 ≤ θ) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun t ↦
      branchingImmigrationI μ ν η r t (Real.exp (-lam / branchingScaleW ν (μ * t))) /
        ((∫ u in (0 : ℝ)..t, r u) * qZero μ ν η t))
      atTop (𝓝 (lam ^ α / (1 + lam ^ γ) ^ (α / γ))) := by
  let s : ℝ → ℝ := fun t ↦ Real.exp (-lam / branchingScaleW ν (μ * t))
  have hs_mem : ∀ t : ℝ, s t ∈ Ico (0 : ℝ) 1 := fun t ↦
    ⟨(Real.exp_pos _).le, Real.exp_lt_one_iff.mpr
      (div_neg_of_neg_of_pos (neg_lt_zero.mpr hlam)
        (zero_lt_one.trans_le (one_le_branchingScaleW ν (μ * t))))⟩
  have h_conv := tendsto_convolution_div_of_ge_one hθ h.hα.1 h.hγ.1 hlam h.hr_meas h.hr_loc h.hr_nn
    h.isRegularlyVarying_r h.isRegularlyVarying_qZero.1
    (fun t _ u _ ↦ h.q_nonneg u (Ico_subset_Icc_self (hs_mem t)))
    (fun t _ _ _ ↦ h.q_anti_arg _ ⟨le_rfl, zero_le_one⟩ (Ico_subset_Icc_self (hs_mem t))
      (hs_mem t).1)
    (fun t _ ↦ h.antitoneOn_q (Ico_subset_Icc_self (hs_mem t)))
    (h.tendsto_zero_kernel_ratio_scaled hlam)
    (fun c hc ↦ h.lemma_3_2 hlam hc)
  simpa only [branchingImmigrationI_def] using h_conv

private lemma tendsto_one_sub_pgf_div_r_of_integrable
    (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) (hθ : 1 ≤ θ) (hαγ : 1 ≤ α / γ)
    (hQ_int : IntegrableOn (qZero μ ν η) (Ioi 0) volume)
    (h_small : Tendsto (fun t ↦ (∫ u in (0 : ℝ)..t, r u) * qZero μ ν η t / r t) atTop (𝓝 0))
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    Tendsto (fun t ↦ (1 - immigrationPGF μ ν η r t s) / r t) atTop
      (𝓝 (deltaTotal μ ν η s)) := by
  let q_ext : ℝ → ℝ := qZeroExt μ ν η
  let f_ext : ℝ → ℝ := fun u ↦ if 0 ≤ u then branchingImmigrationQ μ ν η u s else 0
  have hq_int' : IntegrableOn q_ext (Ioi 0) volume := integrableOn_qZeroExt hQ_int
  have hq_rv : IsRegularlyVarying q_ext (-(α / γ)) := h.isRegularlyVarying_qZeroExt
  have hf_eq : f_ext ~[atTop] q_ext :=
    (isEquivalent_iff_tendsto_one hq_rv.eventually_ne_zero).mpr
      ((h.lemma_3_1 hs).congr' ((eventually_ge_atTop (0 : ℝ)).mono fun u hu ↦ by
        dsimp only [Pi.div_apply, f_ext, q_ext]; rw [ite_eq_left hu, qZeroExt_of_nonneg hu]))
  have h_conv := (convolution_tail_isEquivalent_of_integrable h.hθ hαγ h.hr_meas h.hr_loc h.hr_nn
    h.isRegularlyVarying_r (h.measurable_q_Ici (Ico_subset_Icc_self hs))
    ((h.locallyIntegrableOn_q (Ico_subset_Icc_self hs)).congr
      ((ae_restrict_mem measurableSet_Ici).mono fun u hu ↦ (ite_eq_left hu).symm))
    ((h.antitoneOn_q (Ico_subset_Icc_self hs)).congr fun u hu ↦ (ite_eq_left hu).symm)
    (fun u hu ↦ by rw [ite_eq_left hu]; exact h.q_nonneg u (Ico_subset_Icc_self hs))
    hq_int' hq_rv
    (fun u hu ↦ by
      dsimp only [f_ext, q_ext]; rw [ite_eq_left hu, qZeroExt_of_nonneg hu]
      exact h.q_anti_arg u ⟨le_rfl, zero_le_one⟩ (Ico_subset_Icc_self hs) hs.1)
    hf_eq).1 hθ
  have h_int_f : ∫ u in Ioi (0 : ℝ), f_ext u = deltaTotal μ ν η s :=
    setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ite_eq_left hu.le
  have h_model_div : Tendsto
      (fun t ↦ ((∫ u in (0 : ℝ)..t, r u) * q_ext t + (∫ u in Ioi (0 : ℝ), f_ext u) * r t) / r t)
      atTop (𝓝 (deltaTotal μ ν η s)) := by
    have h_eq :
        (fun t ↦ ((∫ u in (0 : ℝ)..t, r u) * q_ext t + (∫ u in Ioi (0 : ℝ), f_ext u) * r t) / r t)
          =ᶠ[atTop] fun t ↦
            (∫ u in (0 : ℝ)..t, r u) * qZero μ ν η t / r t + deltaTotal μ ν η s := by
      filter_upwards [eventually_ge_atTop (0 : ℝ), h.isRegularlyVarying_r.eventually_ne_zero] with
        t ht hrt
      dsimp only [q_ext, qZeroExt]; rw [ite_eq_left ht, h_int_f]
      field_simp [hrt]
    have h_lim := h_small.add (tendsto_const_nhds (x := deltaTotal μ ν η s))
    rw [zero_add] at h_lim
    exact h_lim.congr' (EventuallyEq.symm h_eq)
  have h_rhs_pos : ∀ᶠ t in atTop,
      0 < (∫ u in (0 : ℝ)..t, r u) * q_ext t + (∫ u in Ioi (0 : ℝ), f_ext u) * r t := by
    filter_upwards [eventually_ge_atTop (0 : ℝ), h.eventually_integral_r_pos,
      h.isRegularlyVarying_r.1, h.isRegularlyVarying_qZero.1] with t ht hRt hrt hqt
    dsimp only [q_ext, qZeroExt]; rw [ite_eq_left ht, h_int_f]
    have hΔ_nn : 0 ≤ deltaTotal μ ν η s :=
      setIntegral_nonneg measurableSet_Ioi fun u _ ↦ h.q_nonneg u (Ico_subset_Icc_self hs)
    exact add_pos_of_pos_of_nonneg (mul_pos hRt hqt) (mul_nonneg hΔ_nn hrt.le)
  have h_ratio := (isEquivalent_iff_tendsto_one (h_rhs_pos.mono fun _ ht ↦ ht.ne')).mp h_conv
  have h_I_div : Tendsto (fun t ↦ branchingImmigrationI μ ν η r t s / r t) atTop
      (𝓝 (deltaTotal μ ν η s)) := by
    have h_prod := h_ratio.mul h_model_div
    rw [one_mul] at h_prod
    refine h_prod.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ), h_rhs_pos,
      h.isRegularlyVarying_r.eventually_ne_zero] with t ht hpos hrt
    have h_int_eq : (∫ u in (0 : ℝ)..t, r (t - u) * f_ext u) =
        branchingImmigrationI μ ν η r t s := by
      rw [branchingImmigrationI_def]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le ht] at hu
      dsimp only [f_ext]; rw [ite_eq_left hu.1]
    dsimp only [Pi.mul_apply, Pi.div_apply]
    rw [h_int_eq]
    field_simp [hrt, hpos.ne']
  have h_I_nn : ∀ᶠ t in atTop, 0 ≤ branchingImmigrationI μ ν η r t s := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [branchingImmigrationI_def]
    exact intervalIntegral.integral_nonneg ht fun u hu ↦
      mul_nonneg (h.hr_nn _ (sub_nonneg.mpr hu.2)) (h.q_nonneg u (Ico_subset_Icc_self hs))
  refine (tendsto_div_of_div_tendsto_zero h.isRegularlyVarying_r.1 h.hr_tendsto_zero h_I_nn
    h_I_div).congr fun t ↦ ?_
  rw [immigrationPGF_def]

private lemma tendsto_condPGF_and_PMF_of_integral_r_mul_qZero_tendsto_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure ImmigrationMark}
    (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    (hθ : 1 ≤ θ) (hαγ : 1 ≤ α / γ) (hQ_int : IntegrableOn (qZero μ ν η) (Ioi 0) volume)
    (h_small : Tendsto (fun t ↦ (∫ u in (0 : ℝ)..t, r u) * qZero μ ν η t / r t) atTop (𝓝 0)) :
    (∀ s ∈ Ico (0 : ℝ) 1,
      Tendsto (fun t ↦
        TauCeti.Probability.pgf (fun ω ↦ immigrationBranchingCount t (N ω))
          (P[| {ω | 0 < immigrationBranchingCount t (N ω)}]) s)
        atTop (𝓝 (1 - deltaTotal μ ν η s / qTotal μ ν η))) ∧
    (∀ k : ℕ,
      Tendsto (fun t ↦
        (P[| {ω | 0 < immigrationBranchingCount t (N ω)}]).real
          {ω | immigrationBranchingCount t (N ω) = k})
        atTop (𝓝 ((h.stationaryLimitPMF hQ_int k).toReal))) := by
  have _ := hN.isProbabilityMeasure
  have hQ_pos : 0 < qTotal μ ν η := h.qTotal_pos hQ_int
  have h_pgf_ratio : ∀ s ∈ Ico (0 : ℝ) 1,
      Tendsto (fun t ↦ 1 - (1 - immigrationPGF μ ν η r t s) / (1 - immigrationPGF μ ν η r t 0))
        atTop (𝓝 (1 - deltaTotal μ ν η s / qTotal μ ν η)) := by
    intro s hs
    have hs_lim := h.tendsto_one_sub_pgf_div_r_of_integrable hθ hαγ hQ_int h_small hs
    have h0_lim := h.tendsto_one_sub_pgf_div_r_of_integrable hθ hαγ hQ_int h_small
      ⟨le_rfl, zero_lt_one⟩
    have h_sub := (tendsto_const_nhds (x := (1 : ℝ))).sub (hs_lim.div h0_lim hQ_pos.ne')
    refine h_sub.congr' ?_
    filter_upwards [h.isRegularlyVarying_r.eventually_ne_zero] with t hrt
    dsimp only [Pi.div_apply]
    rw [div_div_div_cancel_right₀ hrt]
  have hpos_ev := h.eventually_prob_pos hN
  refine ⟨fun s hs ↦ ?_, fun k ↦ ?_⟩
  · refine (h_pgf_ratio s hs).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ), hpos_ev] with t ht hpos
    have hpos_real : 0 < P.real {ω | 0 < immigrationBranchingCount t (N ω)} :=
      ENNReal.toReal_pos hpos (measure_ne_top P _)
    exact (h.condPGF_eq hN ht hpos_real (Ico_subset_Icc_self hs)).symm
  · let Φ : ℝ → ℝ → ℝ := fun t s ↦ if 0 ≤ t then immigrationPGF μ ν η r t s else 1
    simpa only [one_mul] using
      tendsto_condPMF_of_pgf P (fun t ω ↦ immigrationBranchingCount t (N ω))
      (fun t ↦ (measurable_immigrationBranchingCount t).comp hN.measurable) Φ
      (fun t s hs ↦ by
        dsimp only [Φ]
        split_ifs with ht
        · exact (h.sevastyanov_yanev_pgf_eq hN ht (Ico_subset_Icc_self hs)).symm
        · have ht_le : t ≤ 0 := le_of_not_ge ht
          simp [ht_le, TauCeti.Probability.pgf_def])
      hpos_ev (h.stationaryLimitPMF hQ_int) zero_le_one (le_rfl : (1 : ℝ) ≤ 1)
      (fun s hs ↦ by
        rw [one_mul, h.pgf_stationaryLimitPMF hQ_int (Ico_subset_Icc_self hs)]
        refine (h_pgf_ratio s hs).congr' ?_
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        dsimp only [Φ]
        rw [ite_eq_left ht, ite_eq_left ht]) k

private lemma tendsto_condLaplace_and_cdf_of_I0_isEquivalent
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure ImmigrationMark}
    (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    (hθ : 1 ≤ θ) (hR_int : IntegrableOn r (Ioi 0) volume)
    (h_I0_div : Tendsto (fun t ↦ branchingImmigrationI μ ν η r t 0 /
      ((∫ u in (0 : ℝ)..t, r u) * qZero μ ν η t)) atTop (𝓝 1)) :
    (∀ lam : ℝ, 0 ≤ lam →
      Tendsto (fun t ↦
        1 - (1 - immigrationPGF μ ν η r t (Real.exp (-lam / branchingScaleW ν (μ * t)))) /
          (1 - immigrationPGF μ ν η r t 0))
        atTop (𝓝 (∫ x, Real.exp (-(lam * x)) ∂(branchingPowerLimitMeasure α γ)))) ∧
    (∀ x : ℝ,
      Tendsto (fun t ↦
        cdf ((P[| {ω | 0 < immigrationBranchingCount t (N ω)}]).map
          (fun ω ↦ (immigrationBranchingCount t (N ω) : ℝ) / branchingScaleW ν (μ * t))) x)
        atTop (𝓝 (cdf (branchingPowerLimitMeasure α γ) x))) := by
  have _ := hN.isProbabilityMeasure
  have _ := isProbabilityMeasure_branchingPowerLimitMeasure h.hα h.hγ
  have hR_lim : Tendsto (fun t ↦ ∫ u in (0 : ℝ)..t, r u) atTop
      (𝓝 (∫ u in Ioi (0 : ℝ), r u)) :=
    intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ)) hR_int tendsto_id
  have hRq_pos : ∀ᶠ t in atTop, 0 < (∫ u in (0 : ℝ)..t, r u) * qZero μ ν η t := by
    filter_upwards [h.eventually_integral_r_pos, h.isRegularlyVarying_qZero.1] with t hRt hqt
    exact mul_pos hRt hqt
  have hRq_zero : Tendsto (fun t ↦ (∫ u in (0 : ℝ)..t, r u) * qZero μ ν η t) atTop (𝓝 0) := by
    simpa using hR_lim.mul h.qZero_tendsto_zero
  have h_I0_nn : ∀ᶠ t in atTop, 0 ≤ branchingImmigrationI μ ν η r t 0 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [branchingImmigrationI_def]
    exact intervalIntegral.integral_nonneg ht fun u hu ↦
      mul_nonneg (h.hr_nn _ (sub_nonneg.mpr hu.2)) (h.q_nonneg u ⟨le_rfl, zero_le_one⟩)
  have h_den_lim : Tendsto (fun t ↦ (1 - immigrationPGF μ ν η r t 0) /
      ((∫ u in (0 : ℝ)..t, r u) * qZero μ ν η t)) atTop (𝓝 1) :=
    (tendsto_div_of_div_tendsto_zero hRq_pos hRq_zero h_I0_nn h_I0_div).congr fun _ ↦ by
      rw [immigrationPGF_def]
  have hlap : ∀ lam : ℝ, 0 ≤ lam →
      Tendsto (fun t ↦
        1 - (1 - immigrationPGF μ ν η r t (Real.exp (-lam / branchingScaleW ν (μ * t)))) /
          (1 - immigrationPGF μ ν η r t 0))
        atTop (𝓝 (∫ x, Real.exp (-(lam * x)) ∂(branchingPowerLimitMeasure α γ))) := by
    intro lam hlam
    rw [integral_exp_neg_mul_branchingPowerLimitMeasure h.hα h.hγ hlam]
    rcases eq_or_lt_of_le hlam with rfl | hlam_pos
    · rw [Real.zero_rpow h.hα.1.ne', zero_div, sub_zero]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
      have h1 : immigrationPGF μ ν η r t (Real.exp (-0 / branchingScaleW ν (μ * t))) = 1 := by
        simp [immigrationPGF_def, branchingImmigrationI_def, branchingImmigrationQ_def,
          continuousBranchingPGF_one_arg h.hμ ν, TauCeti.Probability.pgf_one]
      rw [h1, sub_self, zero_div, sub_zero]
    · have h_num_I := h.tendsto_scaled_I_div_integral_r_mul_qZero hθ hlam_pos
      have h_num_nn : ∀ᶠ t in atTop,
          0 ≤ branchingImmigrationI μ ν η r t (Real.exp (-lam / branchingScaleW ν (μ * t))) := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        rw [branchingImmigrationI_def]
        exact intervalIntegral.integral_nonneg ht fun u hu ↦
          mul_nonneg (h.hr_nn _ (sub_nonneg.mpr hu.2))
            (h.q_nonneg u ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
              (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam)
                (zero_le_one.trans (one_le_branchingScaleW ν (μ * t))))⟩)
      have h_num_lim : Tendsto (fun t ↦
          (1 - immigrationPGF μ ν η r t (Real.exp (-lam / branchingScaleW ν (μ * t)))) /
            ((∫ u in (0 : ℝ)..t, r u) * qZero μ ν η t))
          atTop (𝓝 (lam ^ α / (1 + lam ^ γ) ^ (α / γ))) :=
        (tendsto_div_of_div_tendsto_zero hRq_pos hRq_zero h_num_nn h_num_I).congr fun _ ↦ by
          rw [immigrationPGF_def]
      have h_div := h_num_lim.div h_den_lim one_ne_zero
      rw [div_one] at h_div
      have h_sub := (tendsto_const_nhds (x := (1 : ℝ))).sub h_div
      refine h_sub.congr' ?_
      filter_upwards [hRq_pos] with t hRqt
      dsimp only [Pi.div_apply]
      rw [div_div_div_cancel_right₀ hRqt.ne']
  refine ⟨hlap, fun x ↦ ?_⟩
  exact tendsto_condNormalizedLaw_cdf_eventually P (fun t ω ↦ immigrationBranchingCount t (N ω))
    (fun t ↦ (measurable_immigrationBranchingCount t).comp hN.measurable)
    (fun t ↦ branchingScaleW ν (μ * t))
    (Eventually.of_forall fun t ↦ zero_lt_one.trans_le (one_le_branchingScaleW ν (μ * t)))
    (immigrationPGF μ ν η r)
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht s hs ↦
      (h.sevastyanov_yanev_pgf_eq hN ht hs).symm)
    (h.eventually_prob_pos hN)
    (branchingPowerLimitMeasure α γ) inferInstance (branchingPowerLimitMeasure_Iio_zero α γ)
    hlap ((continuous_cdf_branchingPowerLimitMeasure h.hα h.hγ).continuousAt)

/-! ### 2. Theorem 5.1 -/

/-- **Theorem 5.1-(i)**: When $\theta \ge 1$, $\alpha / \gamma \ge 1$,
$R = \int_0^\infty r(t)\,dt < \infty$, $Q = \int_0^\infty q(t)\,dt < \infty$, and
$q(t) = o(r(t))$, the conditional law of $Y(t) \mid Y(t) > 0$ converges to the stationary discrete
distribution `h.stationaryLimitPMF hQ_int` with PGF $1 - \Delta(s) / Q$. -/
theorem theorem_5_1_i {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ImmigrationMark} (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    (hθ : 1 ≤ θ) (hαγ : 1 ≤ α / γ)
    (hR_int : IntegrableOn r (Ioi 0) volume)
    (hQ_int : IntegrableOn (qZero μ ν η) (Ioi 0) volume)
    (hqr : qZero μ ν η =o[atTop] r) :
    (∀ s ∈ Ico (0 : ℝ) 1,
      Tendsto (fun t ↦
        TauCeti.Probability.pgf (fun ω ↦ immigrationBranchingCount t (N ω))
          (P[| {ω | 0 < immigrationBranchingCount t (N ω)}]) s)
        atTop (𝓝 (1 - deltaTotal μ ν η s / qTotal μ ν η))) ∧
    (∀ k : ℕ,
      Tendsto (fun t ↦
        (P[| {ω | 0 < immigrationBranchingCount t (N ω)}]).real
          {ω | immigrationBranchingCount t (N ω) = k})
        atTop (𝓝 ((h.stationaryLimitPMF hQ_int k).toReal))) := by
  have hR_lim : Tendsto (fun t ↦ ∫ u in (0 : ℝ)..t, r u) atTop
      (𝓝 (∫ u in Ioi (0 : ℝ), r u)) :=
    intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ)) hR_int tendsto_id
  have hqr_zero : Tendsto (fun t ↦ qZero μ ν η t / r t) atTop (𝓝 0) :=
    (isLittleO_iff_tendsto'
      (h.isRegularlyVarying_r.eventually_ne_zero.mono fun _ ht h0 ↦ absurd h0 ht)).mp hqr
  have h_small : Tendsto (fun t ↦ (∫ u in (0 : ℝ)..t, r u) * qZero μ ν η t / r t) atTop (𝓝 0) := by
    simpa [mul_div_assoc] using hR_lim.mul hqr_zero
  exact h.tendsto_condPGF_and_PMF_of_integral_r_mul_qZero_tendsto_zero hN hθ hαγ hQ_int h_small

/-- **Theorem 5.1-(ii)**: When $\theta \ge 1$, $\alpha / \gamma \ge 1$,
$R = \int_0^\infty r(t)\,dt < \infty$, $Q = \int_0^\infty q(t)\,dt < \infty$, and
$r(t) = o(q(t))$, the normalized conditional law of $Y(t) / W(\mu t) \mid Y(t) > 0$ converges to
$D(\alpha, \gamma)$ (`branchingPowerLimitMeasure α γ`) in Laplace transform and CDF for all
$x \in \mathbb{R}$. -/
theorem theorem_5_1_ii {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ImmigrationMark} (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    (hθ : 1 ≤ θ) (hαγ : 1 ≤ α / γ)
    (hR_int : IntegrableOn r (Ioi 0) volume)
    (hQ_int : IntegrableOn (qZero μ ν η) (Ioi 0) volume)
    (hrq : r =o[atTop] qZero μ ν η) :
    (∀ lam : ℝ, 0 ≤ lam →
      Tendsto (fun t ↦
        1 - (1 - immigrationPGF μ ν η r t (Real.exp (-lam / branchingScaleW ν (μ * t)))) /
          (1 - immigrationPGF μ ν η r t 0))
        atTop (𝓝 (∫ x, Real.exp (-(lam * x)) ∂(branchingPowerLimitMeasure α γ)))) ∧
    (∀ x : ℝ,
      Tendsto (fun t ↦
        cdf ((P[| {ω | 0 < immigrationBranchingCount t (N ω)}]).map
          (fun ω ↦ (immigrationBranchingCount t (N ω) : ℝ) / branchingScaleW ν (μ * t))) x)
        atTop (𝓝 (cdf (branchingPowerLimitMeasure α γ) x))) := by
  let q_ext : ℝ → ℝ := qZeroExt μ ν η
  have hq_int' : IntegrableOn q_ext (Ioi 0) volume := integrableOn_qZeroExt hQ_int
  have hq_rv : IsRegularlyVarying q_ext (-(α / γ)) := h.isRegularlyVarying_qZeroExt
  have h_conv := (convolution_tail_isEquivalent_of_integrable h.hθ hαγ h.hr_meas h.hr_loc h.hr_nn
    h.isRegularlyVarying_r (h.measurable_q_Ici ⟨le_rfl, zero_le_one⟩)
    (h.locallyIntegrableOn_qZero.congr
      ((ae_restrict_mem measurableSet_Ici).mono fun u hu ↦ (ite_eq_left hu).symm))
    (h.antitoneOn_qZero.congr fun u hu ↦ (ite_eq_left hu).symm)
    (fun u hu ↦ by rw [ite_eq_left hu]; exact (h.qZero_pos hu).le)
    hq_int' hq_rv (fun _ _ ↦ le_rfl) Asymptotics.IsEquivalent.refl).1 hθ
  have h_int_q : ∫ u in Ioi (0 : ℝ), q_ext u = qTotal μ ν η := setIntegral_Ioi_qZeroExt
  have hR_lim : Tendsto (fun t ↦ ∫ u in (0 : ℝ)..t, r u) atTop
      (𝓝 (∫ u in Ioi (0 : ℝ), r u)) :=
    intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ)) hR_int tendsto_id
  have hR_pos := h.rTotal_pos hR_int
  have hrq_zero : Tendsto (fun t ↦ r t / qZero μ ν η t) atTop (𝓝 0) :=
    (isLittleO_iff_tendsto'
      (h.isRegularlyVarying_qZero.eventually_ne_zero.mono fun _ ht h0 ↦ absurd h0 ht)).mp hrq
  have h_rhs_pos : ∀ᶠ t in atTop,
      0 < (∫ u in (0 : ℝ)..t, r u) * q_ext t + (∫ u in Ioi (0 : ℝ), q_ext u) * r t := by
    filter_upwards [eventually_ge_atTop (0 : ℝ), h.eventually_integral_r_pos,
      h.isRegularlyVarying_r.1, h.isRegularlyVarying_qZero.1] with t ht hRt hrt hqt
    dsimp only [q_ext]; rw [qZeroExt_of_nonneg ht, h_int_q]
    exact add_pos_of_pos_of_nonneg (mul_pos hRt hqt) (mul_nonneg (h.qTotal_pos hQ_int).le hrt.le)
  have h_model_div : Tendsto
      (fun t ↦ ((∫ u in (0 : ℝ)..t, r u) * q_ext t + (∫ u in Ioi (0 : ℝ), q_ext u) * r t) /
        ((∫ u in (0 : ℝ)..t, r u) * qZero μ ν η t)) atTop (𝓝 1) := by
    have h_lim : Tendsto
        (fun t ↦ 1 + qTotal μ ν η * (r t / qZero μ ν η t) / ∫ u in (0 : ℝ)..t, r u)
        atTop (𝓝 (1 + qTotal μ ν η * 0 / ∫ u in Ioi (0 : ℝ), r u)) :=
      tendsto_const_nhds.add ((hrq_zero.const_mul (qTotal μ ν η)).div hR_lim hR_pos.ne')
    rw [mul_zero, zero_div, add_zero] at h_lim
    refine h_lim.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ), h.eventually_integral_r_pos,
      h.isRegularlyVarying_qZero.eventually_ne_zero] with t ht hRt hqt
    dsimp only [q_ext]; rw [qZeroExt_of_nonneg ht, h_int_q]
    field_simp [hRt.ne', hqt]
  have h_I0_div : Tendsto (fun t ↦ branchingImmigrationI μ ν η r t 0 /
      ((∫ u in (0 : ℝ)..t, r u) * qZero μ ν η t)) atTop (𝓝 1) := by
    have h_rat := (isEquivalent_iff_tendsto_one (h_rhs_pos.mono fun _ ht ↦ ht.ne')).mp h_conv
    have h_prod := h_rat.mul h_model_div
    rw [one_mul] at h_prod
    refine h_prod.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ), h_rhs_pos, h.eventually_integral_r_pos,
      h.isRegularlyVarying_qZero.eventually_ne_zero] with t ht hpos hRt hqt
    have h_int_eq :
        (∫ u in (0 : ℝ)..t, r (t - u) * if 0 ≤ u then branchingImmigrationQ μ ν η u 0 else 0) =
          branchingImmigrationI μ ν η r t 0 := by
      rw [branchingImmigrationI_def]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le ht] at hu
      rw [ite_eq_left hu.1]
    dsimp only [Pi.mul_apply, Pi.div_apply]
    rw [h_int_eq]
    field_simp [hpos.ne', hRt.ne', hqt]
  exact h.tendsto_condLaplace_and_cdf_of_I0_isEquivalent hN hθ hR_int h_I0_div

/-- **Theorem 5.1-(iii)** (Section 5, eqs. `(20)`–`(21)`): When $\theta \ge 1$,
$\alpha / \gamma \ge 1$, $R < \infty$, $Q < \infty$, and $r(t) / q(t) \to d \in (0, \infty)$,
letting $w = \frac{d Q}{d Q + R}$:
- `(20)` the unnormalized conditional PGF and singleton probabilities converge to
  $w (1 - \Delta(s) / Q)$ and $w \, \pi(\{k\})$;
- `(21)` the normalized conditional law of $Y(t) / W(\mu t) \mid Y(t) > 0$ converges to the
  zero-inflated mixture $w \delta_0 + (1 - w) D(\alpha, \gamma)$
  (`branchingZeroMixturePowerLimitMeasure w α γ`) in Laplace transform for $\lambda \ge 0$ and in
  CDF at every continuity point $x \ne 0$. -/
theorem theorem_5_1_iii {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ImmigrationMark} (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    (hθ : 1 ≤ θ) (hαγ : 1 ≤ α / γ)
    (hR_int : IntegrableOn r (Ioi 0) volume)
    (hQ_int : IntegrableOn (qZero μ ν η) (Ioi 0) volume)
    {d : ℝ} (hd : 0 < d)
    (hrq : Tendsto (fun t ↦ r t / qZero μ ν η t) atTop (𝓝 d)) :
    let w := d * qTotal μ ν η / (d * qTotal μ ν η + ∫ u in Ioi (0 : ℝ), r u)
    (∀ s ∈ Ico (0 : ℝ) 1,
      Tendsto (fun t ↦
        TauCeti.Probability.pgf (fun ω ↦ immigrationBranchingCount t (N ω))
          (P[| {ω | 0 < immigrationBranchingCount t (N ω)}]) s)
        atTop (𝓝 (w * (1 - deltaTotal μ ν η s / qTotal μ ν η)))) ∧
    (∀ k : ℕ,
      Tendsto (fun t ↦
        (P[| {ω | 0 < immigrationBranchingCount t (N ω)}]).real
          {ω | immigrationBranchingCount t (N ω) = k})
        atTop (𝓝 (w * (h.stationaryLimitPMF hQ_int k).toReal))) ∧
    (∀ lam : ℝ, 0 ≤ lam →
      Tendsto (fun t ↦
        1 - (1 - immigrationPGF μ ν η r t (Real.exp (-lam / branchingScaleW ν (μ * t)))) /
          (1 - immigrationPGF μ ν η r t 0))
        atTop (𝓝 (∫ x, Real.exp (-(lam * x)) ∂(branchingZeroMixturePowerLimitMeasure w α γ)))) ∧
    (∀ x : ℝ, x ≠ 0 →
      Tendsto (fun t ↦
        cdf ((P[| {ω | 0 < immigrationBranchingCount t (N ω)}]).map
          (fun ω ↦ (immigrationBranchingCount t (N ω) : ℝ) / branchingScaleW ν (μ * t))) x)
        atTop (𝓝 (cdf (branchingZeroMixturePowerLimitMeasure w α γ) x))) := by
  intro w
  have _ := hN.isProbabilityMeasure
  have hQ_pos : 0 < qTotal μ ν η := h.qTotal_pos hQ_int
  have hR_pos : 0 < ∫ u in Ioi (0 : ℝ), r u := h.rTotal_pos hR_int
  have hden_pos : 0 < d * qTotal μ ν η + ∫ u in Ioi (0 : ℝ), r u :=
    add_pos (mul_pos hd hQ_pos) hR_pos
  have hw_mem : w ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (mul_nonneg hd.le hQ_pos.le) hden_pos.le,
      (div_le_one hden_pos).mpr (le_add_of_nonneg_right hR_pos.le)⟩
  have h1w : 1 - w = (∫ u in Ioi (0 : ℝ), r u) / (d * qTotal μ ν η + ∫ u in Ioi (0 : ℝ), r u) := by
    dsimp only [w]; field_simp [hden_pos.ne']; ring
  have _ := isProbabilityMeasure_branchingZeroMixturePowerLimitMeasure hw_mem h.hα h.hγ
  have hR_lim : Tendsto (fun t ↦ ∫ u in (0 : ℝ)..t, r u) atTop
      (𝓝 (∫ u in Ioi (0 : ℝ), r u)) :=
    intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ)) hR_int tendsto_id
  let q_ext : ℝ → ℝ := qZeroExt μ ν η
  have hq_int' : IntegrableOn q_ext (Ioi 0) volume := integrableOn_qZeroExt hQ_int
  have hq_rv : IsRegularlyVarying q_ext (-(α / γ)) := h.isRegularlyVarying_qZeroExt
  have h_one_sub_div_q : ∀ s ∈ Ico (0 : ℝ) 1,
      Tendsto (fun t ↦ (1 - immigrationPGF μ ν η r t s) / qZero μ ν η t) atTop
        (𝓝 ((∫ u in Ioi (0 : ℝ), r u) + d * deltaTotal μ ν η s)) := by
    intro s hs
    let f_ext : ℝ → ℝ := fun u ↦ if 0 ≤ u then branchingImmigrationQ μ ν η u s else 0
    have hf_eq : f_ext ~[atTop] q_ext :=
      (isEquivalent_iff_tendsto_one hq_rv.eventually_ne_zero).mpr
        ((h.lemma_3_1 hs).congr' ((eventually_ge_atTop (0 : ℝ)).mono fun u hu ↦ by
          dsimp only [Pi.div_apply, f_ext, q_ext]; rw [ite_eq_left hu, qZeroExt_of_nonneg hu]))
    have h_conv := (convolution_tail_isEquivalent_of_integrable h.hθ hαγ h.hr_meas h.hr_loc h.hr_nn
      h.isRegularlyVarying_r (h.measurable_q_Ici (Ico_subset_Icc_self hs))
      ((h.locallyIntegrableOn_q (Ico_subset_Icc_self hs)).congr
        ((ae_restrict_mem measurableSet_Ici).mono fun u hu ↦ (ite_eq_left hu).symm))
      ((h.antitoneOn_q (Ico_subset_Icc_self hs)).congr fun u hu ↦ (ite_eq_left hu).symm)
      (fun u hu ↦ by rw [ite_eq_left hu]; exact h.q_nonneg u (Ico_subset_Icc_self hs))
      hq_int' hq_rv
      (fun u hu ↦ by
        dsimp only [f_ext, q_ext]; rw [ite_eq_left hu, qZeroExt_of_nonneg hu]
        exact h.q_anti_arg u ⟨le_rfl, zero_le_one⟩ (Ico_subset_Icc_self hs) hs.1)
      hf_eq).1 hθ
    have h_int_f : ∫ u in Ioi (0 : ℝ), f_ext u = deltaTotal μ ν η s :=
      setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ite_eq_left hu.le
    have hΔ_nn : 0 ≤ deltaTotal μ ν η s :=
      setIntegral_nonneg measurableSet_Ioi fun u _ ↦ h.q_nonneg u (Ico_subset_Icc_self hs)
    have h_rhs_pos : ∀ᶠ t in atTop,
        0 < (∫ u in (0 : ℝ)..t, r u) * q_ext t + (∫ u in Ioi (0 : ℝ), f_ext u) * r t := by
      filter_upwards [eventually_ge_atTop (0 : ℝ), h.eventually_integral_r_pos,
        h.isRegularlyVarying_r.1, h.isRegularlyVarying_qZero.1] with t ht hRt hrt hqt
      dsimp only [q_ext, qZeroExt]; rw [ite_eq_left ht, h_int_f]
      exact add_pos_of_pos_of_nonneg (mul_pos hRt hqt) (mul_nonneg hΔ_nn hrt.le)
    have h_model_div : Tendsto
        (fun t ↦ ((∫ u in (0 : ℝ)..t, r u) * q_ext t + (∫ u in Ioi (0 : ℝ), f_ext u) * r t) /
          qZero μ ν η t) atTop (𝓝 ((∫ u in Ioi (0 : ℝ), r u) + d * deltaTotal μ ν η s)) := by
      have h_lim := hR_lim.add (hrq.const_mul (deltaTotal μ ν η s))
      rw [mul_comm (deltaTotal μ ν η s) d] at h_lim
      refine h_lim.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ),
        h.isRegularlyVarying_qZero.eventually_ne_zero] with t ht hqt
      dsimp only [q_ext, qZeroExt]; rw [ite_eq_left ht, h_int_f]
      field_simp [hqt]
    have h_I_div : Tendsto (fun t ↦ branchingImmigrationI μ ν η r t s / qZero μ ν η t) atTop
        (𝓝 ((∫ u in Ioi (0 : ℝ), r u) + d * deltaTotal μ ν η s)) := by
      have h_rat := (isEquivalent_iff_tendsto_one (h_rhs_pos.mono fun _ ht ↦ ht.ne')).mp h_conv
      have h_prod := h_rat.mul h_model_div
      rw [one_mul] at h_prod
      refine h_prod.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ), h_rhs_pos,
        h.isRegularlyVarying_qZero.eventually_ne_zero] with t ht hpos hqt
      have h_int_eq : (∫ u in (0 : ℝ)..t, r (t - u) * f_ext u) =
          branchingImmigrationI μ ν η r t s := by
        rw [branchingImmigrationI_def]
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [uIcc_of_le ht] at hu
        dsimp only [f_ext]
        rw [ite_eq_left hu.1]
      dsimp only [Pi.mul_apply, Pi.div_apply]
      rw [h_int_eq]
      field_simp [hpos.ne', hqt]
    have h_I_nn : ∀ᶠ t in atTop, 0 ≤ branchingImmigrationI μ ν η r t s := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [branchingImmigrationI_def]
      exact intervalIntegral.integral_nonneg ht fun u hu ↦
        mul_nonneg (h.hr_nn _ (sub_nonneg.mpr hu.2)) (h.q_nonneg u (Ico_subset_Icc_self hs))
    refine (tendsto_div_of_div_tendsto_zero h.isRegularlyVarying_qZero.1 h.qZero_tendsto_zero
      h_I_nn h_I_div).congr fun _ ↦ by rw [immigrationPGF_def]
  have h0_lim : Tendsto (fun t ↦ (1 - immigrationPGF μ ν η r t 0) / qZero μ ν η t) atTop
      (𝓝 (d * qTotal μ ν η + ∫ u in Ioi (0 : ℝ), r u)) := by
    have h0 := h_one_sub_div_q 0 ⟨le_rfl, zero_lt_one⟩
    rw [add_comm] at h0
    exact h0
  have h_pgf_ratio : ∀ s ∈ Ico (0 : ℝ) 1,
      Tendsto (fun t ↦ 1 - (1 - immigrationPGF μ ν η r t s) / (1 - immigrationPGF μ ν η r t 0))
        atTop (𝓝 (w * (1 - deltaTotal μ ν η s / qTotal μ ν η))) := by
    intro s hs
    have h_sub :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub ((h_one_sub_div_q s hs).div h0_lim hden_pos.ne')
    have h_alg : 1 - ((∫ u in Ioi (0 : ℝ), r u) + d * deltaTotal μ ν η s) /
        (d * qTotal μ ν η + ∫ u in Ioi (0 : ℝ), r u) =
        w * (1 - deltaTotal μ ν η s / qTotal μ ν η) := by
      dsimp only [w]; field_simp [hden_pos.ne', hQ_pos.ne']; ring
    rw [h_alg] at h_sub
    refine h_sub.congr' ?_
    filter_upwards [h.isRegularlyVarying_qZero.eventually_ne_zero] with t hqt
    dsimp only [Pi.div_apply]
    rw [div_div_div_cancel_right₀ hqt]
  have hpos_ev := h.eventually_prob_pos hN
  have hlap : ∀ lam : ℝ, 0 ≤ lam →
      Tendsto (fun t ↦
        1 - (1 - immigrationPGF μ ν η r t (Real.exp (-lam / branchingScaleW ν (μ * t)))) /
          (1 - immigrationPGF μ ν η r t 0))
        atTop (𝓝 (∫ x, Real.exp (-(lam * x)) ∂(branchingZeroMixturePowerLimitMeasure w α γ))) := by
    intro lam hlam
    rw [integral_exp_neg_mul_branchingZeroMixturePowerLimitMeasure hw_mem h.hα h.hγ hlam]
    rcases eq_or_lt_of_le hlam with rfl | hlam_pos
    · rw [Real.zero_rpow h.hα.1.ne', zero_div, sub_zero, mul_one, add_sub_cancel]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
      have h1 : immigrationPGF μ ν η r t (Real.exp (-0 / branchingScaleW ν (μ * t))) = 1 := by
        simp [immigrationPGF_def, branchingImmigrationI_def, branchingImmigrationQ_def,
          continuousBranchingPGF_one_arg h.hμ ν, TauCeti.Probability.pgf_one]
      rw [h1, sub_self, zero_div, sub_zero]
    · have h_scaled := h.tendsto_scaled_I_div_integral_r_mul_qZero hθ hlam_pos
      have h_I_div_q : Tendsto (fun t ↦
          branchingImmigrationI μ ν η r t (Real.exp (-lam / branchingScaleW ν (μ * t))) /
            qZero μ ν η t)
          atTop (𝓝 ((∫ u in Ioi (0 : ℝ), r u) * (lam ^ α / (1 + lam ^ γ) ^ (α / γ)))) := by
        refine (hR_lim.mul h_scaled).congr' ?_
        filter_upwards [h.eventually_integral_r_pos] with t hRt
        rw [← mul_div_assoc, mul_div_mul_left _ _ hRt.ne']
      have h_num_nn : ∀ᶠ t in atTop,
          0 ≤ branchingImmigrationI μ ν η r t (Real.exp (-lam / branchingScaleW ν (μ * t))) := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        rw [branchingImmigrationI_def]
        exact intervalIntegral.integral_nonneg ht fun u hu ↦
          mul_nonneg (h.hr_nn _ (sub_nonneg.mpr hu.2))
            (h.q_nonneg u ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
              (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam)
                (zero_le_one.trans (one_le_branchingScaleW ν (μ * t))))⟩)
      have h_num_lim : Tendsto (fun t ↦
          (1 - immigrationPGF μ ν η r t (Real.exp (-lam / branchingScaleW ν (μ * t)))) /
            qZero μ ν η t)
          atTop (𝓝 ((∫ u in Ioi (0 : ℝ), r u) * (lam ^ α / (1 + lam ^ γ) ^ (α / γ)))) :=
        (tendsto_div_of_div_tendsto_zero h.isRegularlyVarying_qZero.1 h.qZero_tendsto_zero
          h_num_nn h_I_div_q).congr fun _ ↦ by rw [immigrationPGF_def]
      have h_sub := (tendsto_const_nhds (x := (1 : ℝ))).sub (h_num_lim.div h0_lim hden_pos.ne')
      have h_alg : 1 - (∫ u in Ioi (0 : ℝ), r u) * (lam ^ α / (1 + lam ^ γ) ^ (α / γ)) /
          (d * qTotal μ ν η + ∫ u in Ioi (0 : ℝ), r u) =
          w + (1 - w) * (1 - lam ^ α / (1 + lam ^ γ) ^ (α / γ)) := by
        rw [← div_mul_eq_mul_div, ← h1w]
        ring
      rw [h_alg] at h_sub
      refine h_sub.congr' ?_
      filter_upwards [h.isRegularlyVarying_qZero.eventually_ne_zero] with t hqt
      dsimp only [Pi.div_apply]
      rw [div_div_div_cancel_right₀ hqt]
  refine ⟨fun s hs ↦ ?_, fun k ↦ ?_, hlap, fun x hx ↦ ?_⟩
  · refine (h_pgf_ratio s hs).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ), hpos_ev] with t ht hpos
    have hpos_real : 0 < P.real {ω | 0 < immigrationBranchingCount t (N ω)} :=
      ENNReal.toReal_pos hpos (measure_ne_top P _)
    exact (h.condPGF_eq hN ht hpos_real (Ico_subset_Icc_self hs)).symm
  · let Φ : ℝ → ℝ → ℝ := fun t s ↦ if 0 ≤ t then immigrationPGF μ ν η r t s else 1
    refine tendsto_condPMF_of_pgf P (fun t ω ↦ immigrationBranchingCount t (N ω))
      (fun t ↦ (measurable_immigrationBranchingCount t).comp hN.measurable) Φ
      (fun t s hs ↦ by
        dsimp only [Φ]
        split_ifs with ht
        · exact (h.sevastyanov_yanev_pgf_eq hN ht (Ico_subset_Icc_self hs)).symm
        · have ht_le : t ≤ 0 := le_of_not_ge ht
          simp [ht_le, TauCeti.Probability.pgf_def])
      hpos_ev (h.stationaryLimitPMF hQ_int) hw_mem.1 hw_mem.2
      (fun s hs ↦ by
        rw [h.pgf_stationaryLimitPMF hQ_int (Ico_subset_Icc_self hs)]
        refine (h_pgf_ratio s hs).congr' ?_
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        dsimp only [Φ]
        rw [ite_eq_left ht, ite_eq_left ht]) k
  · exact tendsto_condNormalizedLaw_cdf_eventually P (fun t ω ↦ immigrationBranchingCount t (N ω))
      (fun t ↦ (measurable_immigrationBranchingCount t).comp hN.measurable)
      (fun t ↦ branchingScaleW ν (μ * t))
      (Eventually.of_forall fun t ↦ zero_lt_one.trans_le (one_le_branchingScaleW ν (μ * t)))
      (immigrationPGF μ ν η r)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht s hs ↦
        (h.sevastyanov_yanev_pgf_eq hN ht hs).symm)
      hpos_ev (branchingZeroMixturePowerLimitMeasure w α γ) inferInstance
      (branchingZeroMixturePowerLimitMeasure_Iio_zero w α γ) hlap
      (continuousAt_cdf_branchingZeroMixturePowerLimitMeasure_of_ne_zero hw_mem h.hα h.hγ hx)

/-! ### 3. Remark 5.1 and Comment 5.1 -/

/-- **Remark 5.1**: Integral ratio representation of the limiting stationary PGF:
$$1 - \frac{\Delta(s)}{Q} = \left(\int_0^s \frac{1 - g(u)}{\mu (f(u) - u)}\,du\right) \Big/
  \left(\int_0^1 \frac{1 - g(u)}{\mu (f(u) - u)}\,du\right), \qquad s \in [0, 1].$$ -/
theorem remark_5_1_stationary_pgf (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hQ_int : IntegrableOn (qZero μ ν η) (Ioi 0) volume)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    1 - deltaTotal μ ν η s / qTotal μ ν η =
      (∫ u in (0 : ℝ)..s, (1 - TauCeti.Probability.pgf id η.toMeasure u) /
        (μ * (TauCeti.Probability.pgf id ν.toMeasure u - u))) /
      (∫ u in (0 : ℝ)..1, (1 - TauCeti.Probability.pgf id η.toMeasure u) /
        (μ * (TauCeti.Probability.pgf id ν.toMeasure u - u))) := by
  let ψ : ℝ → ℝ := fun u ↦ (1 - TauCeti.Probability.pgf id η.toMeasure u) /
    (μ * (TauCeti.Probability.pgf id ν.toMeasure u - u))
  have hp := h.proposition_3_1 hQ_int
  have hint_01 : IntervalIntegrable ψ volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (h.integrableOn_stationaryIntegrand hQ_int).congr_set_ae Ioo_ae_eq_Ioc.symm
  have h_split := intervalIntegral.integral_add_adjacent_intervals
    (hint_01.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc hs)))
    (hint_01.mono_set (uIcc_subset_uIcc_right (Icc_subset_uIcc hs)))
  have hQ_pos : 0 < qTotal μ ν η := h.qTotal_pos hQ_int
  have hQ_eq : qTotal μ ν η = ∫ u in (0 : ℝ)..1, ψ u := hp.2
  have hΔ_eq : deltaTotal μ ν η s = ∫ u in s..1, ψ u := (hp.1 s hs).2
  change 1 - deltaTotal μ ν η s / qTotal μ ν η = (∫ u in (0 : ℝ)..s, ψ u) / (∫ u in (0 : ℝ)..1, ψ u)
  rw [hQ_eq] at hQ_pos
  rw [hΔ_eq, hQ_eq]
  field_simp [hQ_pos.ne']
  linarith

private lemma explicit_integrand_eq (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hL : L = fun _ ↦ 1 / (1 + γ)) (hl : l = fun _ ↦ 1) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    (1 - TauCeti.Probability.pgf id η.toMeasure u) /
      (TauCeti.Probability.pgf id ν.toMeasure u - u) =
      (1 + γ) * (1 - u) ^ (α - γ - 1) := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have h1γ : 0 < 1 + γ := by linarith [h.hγ.1]
  rw [h.hf u hu, h.hg u hu, hL, hl]
  simp only [add_sub_cancel_left, sub_sub_cancel, mul_one]
  have hrpow : (1 - u) ^ α / (1 - u) ^ (γ + 1) = (1 - u) ^ (α - γ - 1) := by
    rw [← Real.rpow_sub h1u]; congr 1; ring
  calc (1 - u) ^ α / ((1 - u) ^ (γ + 1) * (1 / (1 + γ)))
      = (1 + γ) * ((1 - u) ^ α / (1 - u) ^ (γ + 1)) := by field_simp [h1γ.ne']
    _ = (1 + γ) * (1 - u) ^ (α - γ - 1) := by rw [hrpow]

/-- **Comment 5.1** (Section 5, power-law case $\alpha > \gamma$): When
$L(s) \equiv 1 / (1 + \gamma)$ and $l(s) \equiv 1$, for every $s \in [0, 1)$,
$$\int_0^s \frac{1 - g(u)}{f(u) - u}\,du = \frac{1 + \gamma}{\alpha - \gamma}
  \bigl(1 - (1 - s)^{\alpha - \gamma}\bigr).$$ -/
theorem comment_5_1_explicit_power_law (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hL : L = fun _ ↦ 1 / (1 + γ)) (hl : l = fun _ ↦ 1) (hαγ : γ < α)
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    ∫ u in (0 : ℝ)..s,
      (1 - TauCeti.Probability.pgf id η.toMeasure u) /
        (TauCeti.Probability.pgf id ν.toMeasure u - u) =
      (1 + γ) / (α - γ) * (1 - (1 - s) ^ (α - γ)) := by
  have hαγ_pos : 0 < α - γ := sub_pos.mpr hαγ
  have h_congr : ∫ u in (0 : ℝ)..s,
      (1 - TauCeti.Probability.pgf id η.toMeasure u) /
        (TauCeti.Probability.pgf id ν.toMeasure u - u) =
      ∫ u in (0 : ℝ)..s, (1 + γ) * (1 - u) ^ (α - γ - 1) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hs.1] at hu
    exact h.explicit_integrand_eq hL hl ⟨hu.1, hu.2.trans_lt hs.2⟩
  rw [h_congr]
  let F : ℝ → ℝ := fun u ↦ -((1 + γ) / (α - γ)) * (1 - u) ^ (α - γ)
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) s, HasDerivAt F ((1 + γ) * (1 - u) ^ (α - γ - 1)) u := by
    intro u hu
    rw [uIcc_of_le hs.1] at hu
    have h1u : 0 < 1 - u := sub_pos.mpr (hu.2.trans_lt hs.2)
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := by
      have hd : HasDerivAt ((fun _ : ℝ ↦ (1 : ℝ)) - id) (0 - 1) u :=
        (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
      rw [zero_sub] at hd
      exact hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (α - γ))
        ((α - γ) * (1 - u) ^ (α - γ - 1) * (-1)) u :=
      (Real.hasDerivAt_rpow_const (Or.inl h1u.ne')).comp u h1
    refine (h2.const_mul (-((1 + γ) / (α - γ)))).congr_deriv ?_
    field_simp [hαγ_pos.ne']
  have hint : IntervalIntegrable (fun u ↦ (1 + γ) * (1 - u) ^ (α - γ - 1)) volume 0 s := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs.1]
    refine ContinuousOn.integrableOn_Icc (ContinuousOn.mul continuousOn_const ?_)
    exact (continuousOn_const.sub continuousOn_id).rpow_const fun u hu ↦
      Or.inl (sub_pos.mpr (hu.2.trans_lt hs.2)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  rw [sub_zero, Real.one_rpow]
  ring

/-- **Comment 5.1** (Section 5, logarithmic boundary $\alpha = \gamma$): When
$L(s) \equiv 1 / (1 + \gamma)$ and $l(s) \equiv 1$, for every $s \in [0, 1)$,
$$\int_0^s \frac{1 - g(u)}{f(u) - u}\,du = (1 + \gamma) \log \frac{1}{1 - s}.$$ -/
theorem comment_5_1_log_boundary (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hL : L = fun _ ↦ 1 / (1 + γ)) (hl : l = fun _ ↦ 1) (hαγ : α = γ)
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    ∫ u in (0 : ℝ)..s,
      (1 - TauCeti.Probability.pgf id η.toMeasure u) /
        (TauCeti.Probability.pgf id ν.toMeasure u - u) =
      (1 + γ) * Real.log (1 - s)⁻¹ := by
  have h_congr : ∫ u in (0 : ℝ)..s,
      (1 - TauCeti.Probability.pgf id η.toMeasure u) /
        (TauCeti.Probability.pgf id ν.toMeasure u - u) =
      ∫ u in (0 : ℝ)..s, (1 + γ) * (1 - u)⁻¹ := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hs.1] at hu
    rw [h.explicit_integrand_eq hL hl ⟨hu.1, hu.2.trans_lt hs.2⟩, hαγ,
      show γ - γ - 1 = (-1 : ℝ) by ring, Real.rpow_neg_one]
  rw [h_congr]
  let F : ℝ → ℝ := fun u ↦ -(1 + γ) * Real.log (1 - u)
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) s, HasDerivAt F ((1 + γ) * (1 - u)⁻¹) u := by
    intro u hu
    rw [uIcc_of_le hs.1] at hu
    have h1u : 0 < 1 - u := sub_pos.mpr (hu.2.trans_lt hs.2)
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := by
      have hd : HasDerivAt ((fun _ : ℝ ↦ (1 : ℝ)) - id) (0 - 1) u :=
        (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
      rw [zero_sub] at hd
      exact hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) ((-1) / (1 - u)) u :=
      h1.log h1u.ne'
    refine (h2.const_mul (-(1 + γ))).congr_deriv ?_
    field_simp [h1u.ne']
  have hint : IntervalIntegrable (fun u ↦ (1 + γ) * (1 - u)⁻¹) volume 0 s := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs.1]
    refine ContinuousOn.integrableOn_Icc (ContinuousOn.mul continuousOn_const ?_)
    exact (continuousOn_const.sub continuousOn_id).inv₀ fun u hu ↦
      (sub_pos.mpr (hu.2.trans_lt hs.2)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  rw [sub_zero, Real.log_one, mul_zero, sub_zero, Real.log_inv]
  ring

/-- **Comment 5.1-(ii)** (Section 5, Feller Tauberian tail decay): When $\alpha \in (0, 1)$,
the limiting distribution $D(\alpha, \gamma)$ satisfies
$1 - D(\alpha, \gamma; x) \sim x^{-\alpha} / \Gamma(1 - \alpha)$ as $x \to \infty$
(Feller, Vol. 2, Ch. XIII, `(5.20)`). -/
theorem comment_5_1_ii_tail (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) (hα1 : α < 1) :
    (fun x : ℝ ↦ 1 - cdf (branchingPowerLimitMeasure α γ) x) ~[atTop]
      (fun x ↦ x ^ (-α) / Real.Gamma (1 - α)) := by
  have _ := isProbabilityMeasure_branchingPowerLimitMeasure h.hα h.hγ
  have h_lim : Tendsto (fun lam : ℝ ↦
      (1 - ∫ x, Real.exp (-(lam * x)) ∂branchingPowerLimitMeasure α γ) / lam ^ α)
      (𝓝[>] 0) (𝓝 1) := by
    have hγ0 : Tendsto (fun lam : ℝ ↦ lam ^ γ) (𝓝[>] 0) (𝓝 0) := by
      have h0 := ((continuousAt_id (x := (0 : ℝ))).rpow_const (Or.inr h.hγ.1.le)).tendsto
      rw [id, Real.zero_rpow h.hγ.1.ne'] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have h_base : Tendsto (fun lam : ℝ ↦ 1 + lam ^ γ) (𝓝[>] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hγ0
    have h_den : Tendsto (fun lam : ℝ ↦ (1 + lam ^ γ) ^ (α / γ)) (𝓝[>] 0) (𝓝 1) := by
      simpa using h_base.rpow_const (Or.inl one_ne_zero)
    have h_div := (tendsto_const_nhds (x := (1 : ℝ))).div h_den one_ne_zero
    rw [div_one] at h_div
    refine h_div.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
    dsimp only [Pi.div_apply]
    rw [integral_exp_neg_mul_branchingPowerLimitMeasure h.hα h.hγ hlam.le, sub_sub_cancel,
      div_div_cancel_left₀ (Real.rpow_pos_of_pos hlam α).ne', one_div]
  simpa using feller_tauberian_tail_of_div_tendsto
    (branchingPowerLimitMeasure_Iio_zero α γ) ⟨h.hα.1, hα1⟩ one_pos h_lim

/-! ### 4. Theorem 5.2 and Comment 5.2 -/

private lemma measurable_intervalIntegral_Ici {f : ℝ → ℝ}
    (hf_loc : LocallyIntegrableOn f (Ici 0) volume) :
    Measurable (fun t ↦ if 0 ≤ t then ∫ u in (0 : ℝ)..t, f u else 0) := by
  have hcont : ContinuousOn (fun t ↦ ∫ u in (0 : ℝ)..t, f u) (Ici 0) := by
    intro t₀ (ht₀ : 0 ≤ t₀)
    have h_int : IntegrableOn f (Icc 0 (t₀ + 1)) volume :=
      (hf_loc.mono_set Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc
    have hprim := (intervalIntegral.continuousOn_primitive_interval (a := 0) (b := t₀ + 1)
      (by rwa [uIcc_of_le (by linarith)])).mono Icc_subset_uIcc
    have hmem_nhds : Icc 0 (t₀ + 1) ∈ 𝓝[Ici 0] t₀ := by
      have hsub : Ici (0 : ℝ) ∩ Iic (t₀ + 1) ⊆ Icc 0 (t₀ + 1) := fun _ hx ↦ ⟨hx.1, hx.2⟩
      exact Filter.mem_of_superset (inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith))) hsub
    exact (hprim t₀ ⟨ht₀, by linarith⟩).mono_of_mem_nhdsWithin hmem_nhds
  have h_eq : (fun t ↦ if 0 ≤ t then ∫ u in (0 : ℝ)..t, f u else 0) =
      Function.extend (Subtype.val : Ici (0 : ℝ) → ℝ)
        (fun x : Ici (0 : ℝ) ↦ ∫ u in (0 : ℝ)..x.1, f u) (fun _ ↦ 0) := by
    ext t
    by_cases ht : 0 ≤ t
    · have hmem : t ∈ Ici (0 : ℝ) := ht
      simp [ht, Subtype.val_injective.extend_apply _ _ ⟨t, hmem⟩]
    · simp [ht]
  rw [h_eq]
  exact (MeasurableEmbedding.subtype_coe measurableSet_Ici).measurable_extend
    (continuousOn_iff_continuous_domRestrict.mp hcont).measurable measurable_const

private lemma tendsto_integral_r_mul_qZero_div_r_zero_of_eq_one
    (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) (hθ : θ = 1) (hαγ : 1 < α / γ) :
    Tendsto (fun t ↦ (∫ u in (0 : ℝ)..t, r u) * qZero μ ν η t / r t) atTop (𝓝 0) := by
  let R_ext : ℝ → ℝ := fun t ↦ if 0 ≤ t then ∫ u in (0 : ℝ)..t, r u else 0
  let q_ext : ℝ → ℝ := fun t ↦ if 0 ≤ t then qZero μ ν η t else 0
  have hR_sv : IsSlowlyVarying R_ext :=
    (isSlowlyVarying_integral_of_ge_one hθ.ge h.hLR h.hr_meas h.hr_loc h.hr_nn h.hr_eq).congr
      ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ (ite_eq_left ht).symm)
  have hq_rv : IsRegularlyVarying q_ext (-α / γ) :=
    h.isRegularlyVarying_qZero.congr
      ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ (ite_eq_left ht).symm)
  have h_prod_rv : IsRegularlyVarying (fun t ↦ R_ext t * q_ext t / r t)
      (0 + (-α / γ - -θ)) :=
    (hR_sv.isRegularlyVarying.mul (hq_rv.div h.isRegularlyVarying_r)).congr
      (Eventually.of_forall fun t ↦ (mul_div_assoc _ _ _).symm)
  have h_meas : Measurable (fun t ↦ R_ext t * q_ext t / r t) :=
    ((measurable_intervalIntegral_Ici h.hr_loc).mul
      (h.measurable_q_Ici ⟨le_rfl, zero_le_one⟩)).div h.hr_meas
  have h_neg : 0 + (-α / γ - -θ) < 0 := by
    rw [hθ, neg_div]
    linarith
  exact (h_prod_rv.tendsto_nhds_zero_of_neg h_meas h_neg).congr'
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
      dsimp only [R_ext, q_ext]; rw [ite_eq_left ht, ite_eq_left ht])

private lemma tendsto_integral_qZero_mul_r_div_qZero_zero_of_div_eq_one
    (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) (hθ : 1 < θ) (hαγ : α / γ = 1) :
    Tendsto (fun t ↦ (∫ u in (0 : ℝ)..t, qZero μ ν η u) * r t / qZero μ ν η t) atTop (𝓝 0) := by
  let Q_ext : ℝ → ℝ := fun t ↦ if 0 ≤ t then ∫ u in (0 : ℝ)..t, qZero μ ν η u else 0
  let q_ext : ℝ → ℝ := fun t ↦ if 0 ≤ t then qZero μ ν η t else 0
  let L_Q : ℝ → ℝ := fun t ↦ if 0 < t then t ^ (α / γ) * qZero μ ν η t else 0
  have hq_meas : Measurable q_ext := h.measurable_q_Ici ⟨le_rfl, zero_le_one⟩
  have hq_loc : LocallyIntegrableOn q_ext (Ici 0) volume :=
    h.locallyIntegrableOn_qZero.congr
      ((ae_restrict_mem measurableSet_Ici).mono fun t ht ↦ (ite_eq_left ht).symm)
  have hLQ_sv : IsSlowlyVarying L_Q := by
    have h1 : IsSlowlyVarying (fun t ↦ t ^ (α / γ) * qZero μ ν η t) := by
      simpa only [neg_div, neg_neg] using
        isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp h.isRegularlyVarying_qZero
    exact h1.congr ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ (ite_eq_left ht).symm)
  have hQ_sv : IsSlowlyVarying Q_ext := by
    have hQ0 := isSlowlyVarying_integral_of_ge_one hαγ.ge hLQ_sv hq_meas hq_loc
      (fun t ht ↦ by dsimp only [q_ext, qZeroExt]; rw [ite_eq_left ht]; exact (h.qZero_pos ht).le)
      (fun t ht ↦ by
        dsimp only [q_ext, L_Q]
        rw [ite_eq_left ht.le, ite_eq_left ht, ← mul_assoc, ← Real.rpow_add ht, neg_add_cancel,
          Real.rpow_zero, one_mul])
    refine hQ0.congr ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    dsimp only [Q_ext]
    rw [ite_eq_left ht]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le ht] at hu
    dsimp only [q_ext, qZeroExt]
    rw [ite_eq_left hu.1]
  have hq_rv : IsRegularlyVarying q_ext (-α / γ) :=
    h.isRegularlyVarying_qZero.congr
      ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ (ite_eq_left ht).symm)
  have h_prod_rv : IsRegularlyVarying (fun t ↦ Q_ext t * r t / q_ext t)
      (0 + (-θ - -α / γ)) :=
    (hQ_sv.isRegularlyVarying.mul (h.isRegularlyVarying_r.div hq_rv)).congr
      (Eventually.of_forall fun t ↦ (mul_div_assoc _ _ _).symm)
  have h_meas : Measurable (fun t ↦ Q_ext t * r t / q_ext t) :=
    ((measurable_intervalIntegral_Ici h.locallyIntegrableOn_qZero).mul h.hr_meas).div hq_meas
  have h_neg : 0 + (-θ - -α / γ) < 0 := by
    have : -α / γ = -1 := by rw [neg_div, hαγ]
    linarith
  exact (h_prod_rv.tendsto_nhds_zero_of_neg h_meas h_neg).congr'
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
      dsimp only [Q_ext, q_ext]; rw [ite_eq_left ht, ite_eq_left ht])

/-- **Theorem 5.2-(i)**: At the boundary $\theta = 1$ with
$R(t) = \int_0^t r(u)\,du \to \infty$ and $\alpha / \gamma > 1$ (so $Q < \infty$ while
$R(t) q(t) = o(r(t))$), the conditional law of $Y(t) \mid Y(t) > 0$ still converges to the
stationary discrete distribution `h.stationaryLimitPMF (h.integrableOn_qZero_of_one_lt_div hαγ)`
with PGF $1 - \Delta(s) / Q$. -/
theorem theorem_5_2_i {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ImmigrationMark} (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    (hθ : θ = 1) (_hR_top : Tendsto (cumIntensity r) atTop atTop)
    (hαγ : 1 < α / γ) :
    let hQ_int := h.integrableOn_qZero_of_one_lt_div hαγ
    (∀ s ∈ Ico (0 : ℝ) 1,
      Tendsto (fun t ↦
        TauCeti.Probability.pgf (fun ω ↦ immigrationBranchingCount t (N ω))
          (P[| {ω | 0 < immigrationBranchingCount t (N ω)}]) s)
        atTop (𝓝 (1 - deltaTotal μ ν η s / qTotal μ ν η))) ∧
    (∀ k : ℕ,
      Tendsto (fun t ↦
        (P[| {ω | 0 < immigrationBranchingCount t (N ω)}]).real
          {ω | immigrationBranchingCount t (N ω) = k})
        atTop (𝓝 ((h.stationaryLimitPMF hQ_int k).toReal))) := by
  intro hQ_int
  exact h.tendsto_condPGF_and_PMF_of_integral_r_mul_qZero_tendsto_zero hN hθ.ge hαγ.le hQ_int
    (h.tendsto_integral_r_mul_qZero_div_r_zero_of_eq_one hθ hαγ)

/-- **Theorem 5.2-(ii)**: At the boundary $\theta > 1$ and $\alpha / \gamma = 1$
with $Q(t) = \int_0^t q(u)\,du \to \infty$ (so $R < \infty$ while $Q(t) r(t) = o(q(t))$), the
normalized conditional law of $Y(t) / W(\mu t) \mid Y(t) > 0$ still converges to
$D(\alpha, \gamma)$ (`branchingPowerLimitMeasure α γ`) in Laplace transform and CDF for all
$x \in \mathbb{R}$. -/
theorem theorem_5_2_ii {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ImmigrationMark} (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    (hθ : 1 < θ) (hαγ : α / γ = 1)
    (hQ_top : Tendsto (cumQ μ ν η) atTop atTop) :
    (∀ lam : ℝ, 0 ≤ lam →
      Tendsto (fun t ↦
        1 - (1 - immigrationPGF μ ν η r t (Real.exp (-lam / branchingScaleW ν (μ * t)))) /
          (1 - immigrationPGF μ ν η r t 0))
        atTop (𝓝 (∫ x, Real.exp (-(lam * x)) ∂(branchingPowerLimitMeasure α γ)))) ∧
    (∀ x : ℝ,
      Tendsto (fun t ↦
        cdf ((P[| {ω | 0 < immigrationBranchingCount t (N ω)}]).map
          (fun ω ↦ (immigrationBranchingCount t (N ω) : ℝ) / branchingScaleW ν (μ * t))) x)
        atTop (𝓝 (cdf (branchingPowerLimitMeasure α γ) x))) := by
  have hR_int : IntegrableOn r (Ioi 0) volume :=
    integrableOn_Ioi_of_gt_one hθ h.hLR h.hr_meas h.hr_loc h.hr_eq
  have hR_lim : Tendsto (fun t ↦ ∫ u in (0 : ℝ)..t, r u) atTop
      (𝓝 (∫ u in Ioi (0 : ℝ), r u)) :=
    intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ)) hR_int tendsto_id
  have hR_pos := h.rTotal_pos hR_int
  let q_ext : ℝ → ℝ := fun u ↦ if 0 ≤ u then qZero μ ν η u else 0
  have hq_meas : Measurable q_ext := h.measurable_q_Ici ⟨le_rfl, zero_le_one⟩
  have hq_loc : LocallyIntegrableOn q_ext (Ici 0) volume :=
    h.locallyIntegrableOn_qZero.congr
      ((ae_restrict_mem measurableSet_Ici).mono fun u hu ↦ (ite_eq_left hu).symm)
  have hq_anti : AntitoneOn q_ext (Ici 0) :=
    h.antitoneOn_qZero.congr fun u hu ↦ (ite_eq_left hu).symm
  have hq_nn : ∀ u ≥ 0, 0 ≤ q_ext u := fun u hu ↦ by
    dsimp only [q_ext, qZeroExt]; rw [ite_eq_left hu]; exact (h.qZero_pos hu).le
  have hq_rv : IsRegularlyVarying q_ext (-(α / γ)) := by
    rw [← neg_div]
    exact h.isRegularlyVarying_qZero.congr
      ((eventually_ge_atTop (0 : ℝ)).mono fun _ hu ↦ (ite_eq_left hu).symm)
  have hQ_ext_top : Tendsto (fun t ↦ ∫ u in (0 : ℝ)..t, q_ext u) atTop atTop := by
    refine hQ_top.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le ht] at hu
    dsimp only [q_ext, qZeroExt]; rw [ite_eq_left hu.1]
  have h_conv := convolution_tail_isEquivalent_of_divergent hθ.le hαγ.ge h.hr_meas h.hr_loc
    h.hr_nn h.isRegularlyVarying_r hq_meas hq_loc hq_anti hq_nn hq_loc hq_nn hq_rv
    hQ_ext_top Asymptotics.IsEquivalent.refl
  have hQr_zero := h.tendsto_integral_qZero_mul_r_div_qZero_zero_of_div_eq_one hθ hαγ
  have h_rhs_pos : ∀ᶠ t in atTop,
      0 < (∫ u in (0 : ℝ)..t, r u) * q_ext t + (∫ u in (0 : ℝ)..t, q_ext u) * r t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), h.eventually_integral_r_pos,
      h.isRegularlyVarying_r.1, h.isRegularlyVarying_qZero.1] with t ht hRt hrt hqt
    dsimp only [q_ext, qZeroExt]; rw [ite_eq_left ht.le]
    have hQt_nn : 0 ≤ ∫ u in (0 : ℝ)..t, q_ext u :=
      intervalIntegral.integral_nonneg ht.le fun u hu ↦ hq_nn u hu.1
    exact add_pos_of_pos_of_nonneg (mul_pos hRt hqt) (mul_nonneg hQt_nn hrt.le)
  have h_model_div : Tendsto
      (fun t ↦ ((∫ u in (0 : ℝ)..t, r u) * q_ext t + (∫ u in (0 : ℝ)..t, q_ext u) * r t) /
        ((∫ u in (0 : ℝ)..t, r u) * qZero μ ν η t)) atTop (𝓝 1) := by
    have h_lim : Tendsto
        (fun t ↦ 1 + ((∫ u in (0 : ℝ)..t, qZero μ ν η u) * r t / qZero μ ν η t) /
          ∫ u in (0 : ℝ)..t, r u)
        atTop (𝓝 (1 + 0 / ∫ u in Ioi (0 : ℝ), r u)) :=
      tendsto_const_nhds.add (hQr_zero.div hR_lim hR_pos.ne')
    rw [zero_div, add_zero] at h_lim
    refine h_lim.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ), h.eventually_integral_r_pos,
      h.isRegularlyVarying_qZero.eventually_ne_zero] with t ht hRt hqt
    have hQt_eq : (∫ u in (0 : ℝ)..t, q_ext u) = ∫ u in (0 : ℝ)..t, qZero μ ν η u := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le ht] at hu
      dsimp only [q_ext, qZeroExt]; rw [ite_eq_left hu.1]
    dsimp only [q_ext, qZeroExt]; rw [ite_eq_left ht, hQt_eq]
    field_simp [hRt.ne', hqt]
  have h_I0_div : Tendsto (fun t ↦ branchingImmigrationI μ ν η r t 0 /
      ((∫ u in (0 : ℝ)..t, r u) * qZero μ ν η t)) atTop (𝓝 1) := by
    have h_rat := (isEquivalent_iff_tendsto_one (h_rhs_pos.mono fun _ ht ↦ ht.ne')).mp h_conv
    have h_prod := h_rat.mul h_model_div
    rw [one_mul] at h_prod
    refine h_prod.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ), h_rhs_pos, h.eventually_integral_r_pos,
      h.isRegularlyVarying_qZero.eventually_ne_zero] with t ht hpos hRt hqt
    have h_int_eq : (∫ u in (0 : ℝ)..t, r (t - u) * q_ext u) =
        branchingImmigrationI μ ν η r t 0 := by
      rw [branchingImmigrationI_def]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le ht] at hu
      dsimp only [q_ext, qZeroExt]; rw [ite_eq_left hu.1]; rfl
    dsimp only [Pi.mul_apply, Pi.div_apply]
    rw [h_int_eq]
    field_simp [hpos.ne', hRt.ne', hqt]
  exact h.tendsto_condLaplace_and_cdf_of_I0_isEquivalent hN hθ.le hR_int h_I0_div

/-- **Comment 5.2**: Structural unification of Theorems 5.1-(i)–(ii) and
5.2-(i)–(ii):
- Whenever $\theta \ge 1$, $Q < \infty$, and $R(t) q(t) = o(r(t))$ (covering both $R < \infty$ in
  Theorem 5.1-(i) and $R(t) \to \infty$ with $\alpha / \gamma > 1$ in Theorem 5.2-(i)), the
  conditional distribution converges to `stationaryLimitPMF`;
- Whenever $\theta \ge 1$, $R < \infty$, and $I(t; 0) \sim R(t) q(t)$ (covering both $Q < \infty$
  in Theorem 5.1-(ii) and $Q(t) \to \infty$ with $\theta > 1$, $\alpha / \gamma = 1$ in
  Theorem 5.2-(ii)), the normalized conditional law converges to
  `branchingPowerLimitMeasure α γ`. -/
theorem comment_5_2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ImmigrationMark} (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    (hθ : 1 ≤ θ) (hαγ : 1 ≤ α / γ) :
    (∀ (hQ_int : IntegrableOn (qZero μ ν η) (Ioi 0) volume),
      Tendsto (fun t ↦ cumIntensity r t * qZero μ ν η t / r t) atTop (𝓝 0) →
      (∀ s ∈ Ico (0 : ℝ) 1,
        Tendsto (fun t ↦
          TauCeti.Probability.pgf (fun ω ↦ immigrationBranchingCount t (N ω))
            (P[| {ω | 0 < immigrationBranchingCount t (N ω)}]) s)
          atTop (𝓝 (1 - deltaTotal μ ν η s / qTotal μ ν η))) ∧
      (∀ k : ℕ,
        Tendsto (fun t ↦
          (P[| {ω | 0 < immigrationBranchingCount t (N ω)}]).real
            {ω | immigrationBranchingCount t (N ω) = k})
          atTop (𝓝 ((h.stationaryLimitPMF hQ_int k).toReal)))) ∧
    (IntegrableOn r (Ioi 0) volume →
      Tendsto (fun t ↦ branchingImmigrationI μ ν η r t 0 /
        (cumIntensity r t * qZero μ ν η t)) atTop (𝓝 1) →
      (∀ lam : ℝ, 0 ≤ lam →
        Tendsto (fun t ↦
          1 - (1 - immigrationPGF μ ν η r t (Real.exp (-lam / branchingScaleW ν (μ * t)))) /
            (1 - immigrationPGF μ ν η r t 0))
          atTop (𝓝 (∫ x, Real.exp (-(lam * x)) ∂(branchingPowerLimitMeasure α γ)))) ∧
      (∀ x : ℝ,
        Tendsto (fun t ↦
          cdf ((P[| {ω | 0 < immigrationBranchingCount t (N ω)}]).map
            (fun ω ↦ (immigrationBranchingCount t (N ω) : ℝ) / branchingScaleW ν (μ * t))) x)
          atTop (𝓝 (cdf (branchingPowerLimitMeasure α γ) x)))) :=
  ⟨fun hQ_int h_small ↦
      h.tendsto_condPGF_and_PMF_of_integral_r_mul_qZero_tendsto_zero hN hθ hαγ hQ_int h_small,
    fun hR_int h_I0_div ↦
      h.tendsto_condLaplace_and_cdf_of_I0_isEquivalent hN hθ hR_int h_I0_div⟩

end IsCriticalMBPNPI

end Papers.arxiv_2501_03270
