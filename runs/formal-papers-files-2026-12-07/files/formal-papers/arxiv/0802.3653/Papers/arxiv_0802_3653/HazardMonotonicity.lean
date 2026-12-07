module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony B. Morton, "A Note on Walking
   Versus Waiting", arXiv:0802.3653 (v1), https://arxiv.org/abs/0802.3653. Original paper
   copyright (c) 2008 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0802_3653.Basic
public import Papers.arxiv_0802_3653.ProbabilityAndHazard
public import TauCeti.Probability.Distributions.Weibull.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Single-Stop Walking Versus Waiting: Hazard Monotonicity and Optimality

Global endpoint reduction for strictly rising appearance rates, interior minimum optimality for
strictly falling appearance rates, and concrete rising- and falling-hazard arrival models.

## Main declarations

- `expectedTravelTime_gt_min_endpoints_of_strictMonoOn_appearanceRate` and
  `expectedTravelTime_ge_min_endpoints_of_strictMonoOn_appearanceRate`: when $\lambda(t)$ is
  strictly increasing on $(a, b)$, any interior waiting threshold $T_W \in (a, b)$ gives strictly
  larger expected travel time than $\min(E[T_t](a), E[T_t](b))$.
- `expectedTravelTime_gt_min_B_A_of_strictMonoOn_appearanceRate_Ioi`,
  `expectedTravelTime_ge_min_B_A_of_strictMonoOn_appearanceRate_Ioi`, and
  `expectedTravelTime_gt_min_B_A_of_strictMonoOn_appearanceRate_Ioo`: global optimality of
  Strategy A or Strategy B across $[0, \infty)$ for densities with strictly increasing appearance
  rate on $(0, \infty)$ or $(0, T)$.
- `expectedTravelTime_lt_endpoints_of_strictAntiOn_appearanceRate`,
  `expectedTravelTime_lt_of_strictAntiOn_appearanceRate_Ioi`,
  `strictAntiOn_expectedTravelTime_of_inv_lt_appearanceRate`, and
  `strictMonoOn_expectedTravelTime_of_appearanceRate_lt_inv`: uniqueness and global optimality of
  an interior stationary threshold $T_W^*$ under a strictly falling appearance rate, plus boundary
  monotonicity when $\lambda(t)$ stays above or below $1 / T_\delta$.
- `expectedTravelTime_gt_min_B_A_weibullTwo` and
  `expectedTravelTime_lt_B_A_lomaxTwo_witness`: concrete non-vacuity witnesses using the Weibull
  ($k = 2$) rising-hazard density `TauCeti.Probability.weibullPDFReal 2 1` and the Lomax
  falling-hazard density `lomaxTwoDensity`.

## Source correspondence

Formalizes lines 157–160 and 184–188 of `main.tex`
(`arXiv:0802.3653v1`):
- Lines 157, 159–160 (rising appearance rate global optimality):
  `expectedTravelTime_gt_min_endpoints_of_strictMonoOn_appearanceRate`,
  `expectedTravelTime_ge_min_endpoints_of_strictMonoOn_appearanceRate`,
  `expectedTravelTime_gt_min_B_A_of_strictMonoOn_appearanceRate_Ioi`,
  `expectedTravelTime_ge_min_B_A_of_strictMonoOn_appearanceRate_Ioi`,
  `expectedTravelTime_gt_min_B_A_of_strictMonoOn_appearanceRate_Ioo`.
- Lines 157, 184–188 (falling appearance rate interior minimum vs. continuing to wait):
  `expectedTravelTime_lt_endpoints_of_strictAntiOn_appearanceRate`,
  `expectedTravelTime_lt_of_strictAntiOn_appearanceRate_Ioi`,
  `strictAntiOn_expectedTravelTime_of_inv_lt_appearanceRate`,
  `strictMonoOn_expectedTravelTime_of_appearanceRate_lt_inv`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_0802_3653

/-! ### Continuity and global derivative calculus helpers -/

private theorem continuousOn_expectedTravelTime {p : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hint : IntervalIntegrable p volume 0 b) (d vw vb : ℝ) :
    ContinuousOn (expectedTravelTime p d vw vb) (Set.Icc a b) := by
  have hb : 0 ≤ b := ha.trans hab
  have hint_u : IntegrableOn p (Set.uIcc 0 b) volume := by
    rw [Set.uIcc_of_le hb]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hb).mp hint
  have hint_g : IntegrableOn (fun τ ↦ (d / vb + τ) * p τ) (Set.uIcc 0 b) volume := by
    have hmul : ContinuousOn (fun τ : ℝ ↦ d / vb + τ) (Set.Icc 0 b) :=
      continuousOn_const.add continuousOn_id
    rw [Set.uIcc_of_le hb] at hint_u ⊢
    exact hint_u.continuousOn_mul hmul isCompact_Icc
  have hc1 : ContinuousOn (fun t ↦ ∫ τ in (0 : ℝ)..t, (d / vb + τ) * p τ) (Set.Icc a b) :=
    (intervalIntegral.continuousOn_primitive_interval hint_g).mono
      (by rw [Set.uIcc_of_le hb]; exact Set.Icc_subset_Icc_left ha)
  have hc2 : ContinuousOn (fun t ↦ ∫ τ in (0 : ℝ)..t, p τ) (Set.Icc a b) :=
    (intervalIntegral.continuousOn_primitive_interval hint_u).mono
      (by rw [Set.uIcc_of_le hb]; exact Set.Icc_subset_Icc_left ha)
  exact hc1.add ((continuousOn_const.sub hc2).mul (continuousOn_const.add continuousOn_id))

private theorem hasDerivAt_expectedTravelTime_on_Ioo {p : ℝ → ℝ} {a b x : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hint : IntervalIntegrable p volume 0 b) (hcont : ContinuousOn p (Set.Ioo a b))
    (hx : x ∈ Set.Ioo a b) (d vw vb : ℝ) :
    HasDerivAt (expectedTravelTime p d vw vb)
      (survivalProb p x - travelTimeDiff d vw vb * p x) x := by
  have hx_mem : x ∈ Set.uIcc (0 : ℝ) b := by
    rw [Set.uIcc_of_le (ha.trans hab)]
    exact ⟨ha.trans hx.1.le, hx.2.le⟩
  have hint_x : IntervalIntegrable p volume 0 x := hint.mono_set (Set.uIcc_subset_uIcc_left hx_mem)
  have hmeas_x : StronglyMeasurableAtFilter p (𝓝 x) :=
    ⟨Set.Ioo a b, Ioo_mem_nhds hx.1 hx.2,
      hcont.aestronglyMeasurable measurableSet_Ioo⟩
  exact hasDerivAt_expectedTravelTime hint_x hmeas_x
    (hcont.continuousAt (Ioo_mem_nhds hx.1 hx.2)) d vw vb

private theorem expectedTravelTime_deriv_pos_of_appearanceRate_lt {p : ℝ → ℝ} {d vw vb x : ℝ}
    (htd : 0 < travelTimeDiff d vw vb) (hRx : 0 < survivalProb p x)
    (hlam : appearanceRate p x < (travelTimeDiff d vw vb)⁻¹) :
    0 < survivalProb p x - travelTimeDiff d vw vb * p x := by
  rw [appearanceRate_def, div_lt_iff₀ hRx] at hlam
  have hmul : travelTimeDiff d vw vb * p x < survivalProb p x := by
    calc travelTimeDiff d vw vb * p x
        < travelTimeDiff d vw vb * ((travelTimeDiff d vw vb)⁻¹ * survivalProb p x) :=
          mul_lt_mul_of_pos_left hlam htd
      _ = survivalProb p x := mul_inv_cancel_left₀ htd.ne' _
  linarith

private theorem expectedTravelTime_deriv_neg_of_inv_lt_appearanceRate {p : ℝ → ℝ} {d vw vb x : ℝ}
    (htd : 0 < travelTimeDiff d vw vb) (hRx : 0 < survivalProb p x)
    (hlam : (travelTimeDiff d vw vb)⁻¹ < appearanceRate p x) :
    survivalProb p x - travelTimeDiff d vw vb * p x < 0 := by
  rw [appearanceRate_def, lt_div_iff₀ hRx] at hlam
  have hmul : survivalProb p x < travelTimeDiff d vw vb * p x := by
    calc survivalProb p x
        = travelTimeDiff d vw vb * ((travelTimeDiff d vw vb)⁻¹ * survivalProb p x) :=
          (mul_inv_cancel_left₀ htd.ne' _).symm
      _ < travelTimeDiff d vw vb * p x := mul_lt_mul_of_pos_left hlam htd
  linarith

/-! ### Global endpoint optimality for rising appearance rates -/

/-- When the appearance rate $\lambda(t)$ is strictly increasing on $(a, b)$ with $0 \le a < b$
and $T_\delta > 0$, the expected travel time at every interior wait threshold $T_W \in (a, b)$ is
strictly greater than the minimum of the endpoint expected travel times at $a$ and $b$. -/
theorem expectedTravelTime_gt_min_endpoints_of_strictMonoOn_appearanceRate {p : ℝ → ℝ}
    {a b d vw vb tw : ℝ} (ha : 0 ≤ a) (hab : a < b) (htd : 0 < travelTimeDiff d vw vb)
    (hR : ∀ t ∈ Set.Ioo a b, 0 < survivalProb p t)
    (hint : IntervalIntegrable p volume 0 b) (hcont : ContinuousOn p (Set.Ioo a b))
    (hmono : StrictMonoOn (appearanceRate p) (Set.Ioo a b)) (htw : tw ∈ Set.Ioo a b) :
    min (expectedTravelTime p d vw vb a) (expectedTravelTime p d vw vb b) <
      expectedTravelTime p d vw vb tw := by
  have hE_cont : ContinuousOn (expectedTravelTime p d vw vb) (Set.Icc a b) :=
    continuousOn_expectedTravelTime ha hab.le hint d vw vb
  rcases le_or_gt (appearanceRate p tw) (travelTimeDiff d vw vb)⁻¹ with hle | hgt
  · have hmono_left : StrictMonoOn (expectedTravelTime p d vw vb) (Set.Icc a tw) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos
        (f' := fun x ↦ survivalProb p x - travelTimeDiff d vw vb * p x) (convex_Icc a tw)
        (hE_cont.mono (Set.Icc_subset_Icc_right htw.2.le)) ?_ ?_
      · intro x hx
        rw [interior_Icc] at hx
        exact (hasDerivAt_expectedTravelTime_on_Ioo ha hab.le hint hcont
          ⟨hx.1, hx.2.trans htw.2⟩ d vw vb).hasDerivWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hx_ab : x ∈ Set.Ioo a b := ⟨hx.1, hx.2.trans htw.2⟩
        exact expectedTravelTime_deriv_pos_of_appearanceRate_lt htd (hR x hx_ab)
          ((hmono hx_ab htw hx.2).trans_le hle)
    have hlt_a : expectedTravelTime p d vw vb a < expectedTravelTime p d vw vb tw :=
      hmono_left ⟨le_rfl, htw.1.le⟩ ⟨htw.1.le, le_rfl⟩ htw.1
    exact lt_of_le_of_lt (min_le_left _ _) hlt_a
  · have hanti_right : StrictAntiOn (expectedTravelTime p d vw vb) (Set.Icc tw b) := by
      refine strictAntiOn_of_hasDerivWithinAt_neg
        (f' := fun x ↦ survivalProb p x - travelTimeDiff d vw vb * p x) (convex_Icc tw b)
        (hE_cont.mono (Set.Icc_subset_Icc_left htw.1.le)) ?_ ?_
      · intro x hx
        rw [interior_Icc] at hx
        exact (hasDerivAt_expectedTravelTime_on_Ioo ha hab.le hint hcont
          ⟨htw.1.trans hx.1, hx.2⟩ d vw vb).hasDerivWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hx_ab : x ∈ Set.Ioo a b := ⟨htw.1.trans hx.1, hx.2⟩
        exact expectedTravelTime_deriv_neg_of_inv_lt_appearanceRate htd (hR x hx_ab)
          (hgt.trans (hmono htw hx_ab hx.1))
    have hlt_b : expectedTravelTime p d vw vb b < expectedTravelTime p d vw vb tw :=
      hanti_right ⟨le_rfl, htw.2.le⟩ ⟨htw.2.le, le_rfl⟩ htw.2
    exact lt_of_le_of_lt (min_le_right _ _) hlt_b

/-- When the appearance rate $\lambda(t)$ is strictly increasing on $(a, b)$ with $0 \le a < b$
and $T_\delta > 0$, the expected travel time on $[a, b]$ is bounded below by the minimum of its
values at the endpoints $a$ and $b$. -/
theorem expectedTravelTime_ge_min_endpoints_of_strictMonoOn_appearanceRate {p : ℝ → ℝ}
    {a b d vw vb tw : ℝ} (ha : 0 ≤ a) (hab : a < b) (htd : 0 < travelTimeDiff d vw vb)
    (hR : ∀ t ∈ Set.Ioo a b, 0 < survivalProb p t)
    (hint : IntervalIntegrable p volume 0 b) (hcont : ContinuousOn p (Set.Ioo a b))
    (hmono : StrictMonoOn (appearanceRate p) (Set.Ioo a b)) (htw : tw ∈ Set.Icc a b) :
    min (expectedTravelTime p d vw vb a) (expectedTravelTime p d vw vb b) ≤
      expectedTravelTime p d vw vb tw := by
  rcases eq_or_lt_of_le htw.1 with rfl | hlt_a
  · exact min_le_left _ _
  · rcases eq_or_lt_of_le htw.2 with rfl | hlt_b
    · exact min_le_right _ _
    · exact (expectedTravelTime_gt_min_endpoints_of_strictMonoOn_appearanceRate
        ha hab htd hR hint hcont hmono ⟨hlt_a, hlt_b⟩).le

/-- Full-horizon rising-hazard reduction: if $p$ is an arrival density with finite mean and a
strictly increasing appearance rate on $(0, \infty)$, then every finite positive waiting threshold
$T_W > 0$ yields strictly worse expected travel time than $\min(E_B[T_t], E_A[T_t])$. -/
theorem expectedTravelTime_gt_min_B_A_of_strictMonoOn_appearanceRate_Ioi {p : ℝ → ℝ}
    (hp : IsArrivalDensity p) (hint : IntegrableOn (fun τ ↦ τ * p τ) (Set.Ioi 0))
    {d vw vb tw : ℝ} (htd : 0 < travelTimeDiff d vw vb)
    (hR : ∀ t ∈ Set.Ioi 0, 0 < survivalProb p t) (hcont : ContinuousOn p (Set.Ioi 0))
    (hmono : StrictMonoOn (appearanceRate p) (Set.Ioi 0)) (htw : 0 < tw) :
    min (expectedTravelTimeB d vw) (expectedTravelTimeA p d vb) <
      expectedTravelTime p d vw vb tw := by
  rcases le_or_gt (appearanceRate p tw) (travelTimeDiff d vw vb)⁻¹ with hle | hgt
  · have hE_cont : ContinuousOn (expectedTravelTime p d vw vb) (Set.Icc 0 tw) :=
      continuousOn_expectedTravelTime le_rfl htw.le (hp.intervalIntegrable le_rfl htw.le) d vw vb
    have hmono_left : StrictMonoOn (expectedTravelTime p d vw vb) (Set.Icc 0 tw) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos
        (f' := fun x ↦ survivalProb p x - travelTimeDiff d vw vb * p x) (convex_Icc 0 tw)
        hE_cont ?_ ?_
      · intro x hx
        rw [interior_Icc] at hx
        exact (hasDerivAt_expectedTravelTime_on_Ioo le_rfl htw.le
          (hp.intervalIntegrable le_rfl htw.le) (hcont.mono Set.Ioo_subset_Ioi_self)
          hx d vw vb).hasDerivWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        exact expectedTravelTime_deriv_pos_of_appearanceRate_lt htd (hR x hx.1)
          ((hmono hx.1 htw hx.2).trans_le hle)
    have hlt_B : expectedTravelTimeB d vw < expectedTravelTime p d vw vb tw := by
      rw [← expectedTravelTime_zero p d vw vb]
      exact hmono_left ⟨le_rfl, htw.le⟩ ⟨htw.le, le_rfl⟩ htw
    exact lt_of_le_of_lt (min_le_left _ _) hlt_B
  · have hanti_of : ∀ c, tw + 1 ≤ c →
        StrictAntiOn (expectedTravelTime p d vw vb) (Set.Icc tw c) := by
      intro c hc
      have hE_cont : ContinuousOn (expectedTravelTime p d vw vb) (Set.Icc tw c) :=
        continuousOn_expectedTravelTime htw.le (by linarith)
          (hp.intervalIntegrable le_rfl (by linarith)) d vw vb
      refine strictAntiOn_of_hasDerivWithinAt_neg
        (f' := fun x ↦ survivalProb p x - travelTimeDiff d vw vb * p x) (convex_Icc tw c)
        hE_cont ?_ ?_
      · intro x hx
        rw [interior_Icc] at hx
        exact (hasDerivAt_expectedTravelTime_on_Ioo htw.le (by linarith)
          (hp.intervalIntegrable le_rfl (by linarith))
          (hcont.mono (Set.Ioo_subset_Ioi_self.trans (Set.Ioi_subset_Ioi htw.le)))
          hx d vw vb).hasDerivWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        exact expectedTravelTime_deriv_neg_of_inv_lt_appearanceRate htd (hR x (htw.trans hx.1))
          (hgt.trans (hmono htw (htw.trans hx.1) hx.1))
    have hlt_one : expectedTravelTime p d vw vb (tw + 1) < expectedTravelTime p d vw vb tw :=
      (hanti_of (tw + 1) le_rfl) ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    have hev_le : ∀ᶠ c in Filter.atTop,
        expectedTravelTime p d vw vb c ≤ expectedTravelTime p d vw vb (tw + 1) := by
      filter_upwards [eventually_ge_atTop (tw + 1)] with c hc
      rcases eq_or_lt_of_le hc with rfl | hlt_c
      · exact le_rfl
      · exact ((hanti_of c hc) ⟨by linarith, hc⟩ ⟨by linarith, le_rfl⟩ hlt_c).le
    have hle_A : expectedTravelTimeA p d vb ≤ expectedTravelTime p d vw vb (tw + 1) :=
      le_of_tendsto (tendsto_expectedTravelTime_atTop hp hint d vw vb) hev_le
    exact lt_of_le_of_lt (min_le_right _ _) (hle_A.trans_lt hlt_one)

/-- Nonnegative-threshold form of
`expectedTravelTime_gt_min_B_A_of_strictMonoOn_appearanceRate_Ioi`.
For every $T_W \ge 0$, Strategy C is no better than $\min(E_B[T_t], E_A[T_t])$. -/
theorem expectedTravelTime_ge_min_B_A_of_strictMonoOn_appearanceRate_Ioi {p : ℝ → ℝ}
    (hp : IsArrivalDensity p) (hint : IntegrableOn (fun τ ↦ τ * p τ) (Set.Ioi 0))
    {d vw vb tw : ℝ} (htd : 0 < travelTimeDiff d vw vb)
    (hR : ∀ t ∈ Set.Ioi 0, 0 < survivalProb p t) (hcont : ContinuousOn p (Set.Ioi 0))
    (hmono : StrictMonoOn (appearanceRate p) (Set.Ioi 0)) (htw : 0 ≤ tw) :
    min (expectedTravelTimeB d vw) (expectedTravelTimeA p d vb) ≤
      expectedTravelTime p d vw vb tw := by
  rcases eq_or_lt_of_le htw with rfl | hpos
  · rw [expectedTravelTime_zero]
    exact min_le_left _ _
  · exact (expectedTravelTime_gt_min_B_A_of_strictMonoOn_appearanceRate_Ioi
      hp hint htd hR hcont hmono hpos).le

/-- Finite-horizon rising-hazard reduction: if $p$ is an arrival density supported on $[0, T]$
($p(t) = 0$ for $t \ge T$) with strictly increasing appearance rate on $(0, T)$, then
$E[T_t](T_W) = E_A[T_t]$ for $T_W \ge T$ and $E[T_t](T_W) > \min(E_B[T_t], E_A[T_t])$ for all
$T_W \in (0, T)$. -/
theorem expectedTravelTime_gt_min_B_A_of_strictMonoOn_appearanceRate_Ioo {p : ℝ → ℝ}
    (hp : IsArrivalDensity p) {T : ℝ} (hT : 0 < T) (hp_supp : ∀ t, T ≤ t → p t = 0)
    {d vw vb : ℝ} (htd : 0 < travelTimeDiff d vw vb)
    (hR : ∀ t ∈ Set.Ioo 0 T, 0 < survivalProb p t) (hcont : ContinuousOn p (Set.Ioo 0 T))
    (hmono : StrictMonoOn (appearanceRate p) (Set.Ioo 0 T)) :
    (∀ tw, T ≤ tw → expectedTravelTime p d vw vb tw = expectedTravelTimeA p d vb) ∧
      (∀ tw ∈ Set.Ioo 0 T,
        min (expectedTravelTimeB d vw) (expectedTravelTimeA p d vb) <
          expectedTravelTime p d vw vb tw) ∧
      (∀ tw, 0 ≤ tw →
        min (expectedTravelTimeB d vw) (expectedTravelTimeA p d vb) ≤
          expectedTravelTime p d vw vb tw) := by
  have hint_tail_p : ∀ tw, T ≤ tw → ∫ τ in Set.Ioi tw, p τ = 0 := fun tw htw ↦
    setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ hp_supp τ (htw.trans hτ.le)
  have hIoc_p : ∀ tw, T ≤ tw → ∫ τ in (0 : ℝ)..tw, p τ = 1 := by
    intro tw htw
    have hsplit := MeasureTheory.setIntegral_union
      (Set.Ioc_disjoint_Ioi_same (a := (0 : ℝ)) (b := tw)) measurableSet_Ioi
      (hp.integrableOn.mono_set Set.Ioc_subset_Ioi_self)
      (hp.integrableOn.mono_set (Set.Ioi_subset_Ioi (hT.le.trans htw)))
    rw [Set.Ioc_union_Ioi_eq_Ioi (hT.le.trans htw), hp.integral_Ioi_eq_one,
      hint_tail_p tw htw, add_zero, ← intervalIntegral.integral_of_le (hT.le.trans htw)] at hsplit
    exact hsplit.symm
  have htp_int_Ioc : ∀ tw, 0 ≤ tw → IntegrableOn (fun τ ↦ τ * p τ) (Set.Ioc 0 tw) := by
    intro tw htw
    have hcc := (integrableOn_Icc_iff_integrableOn_Ioc).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le htw).mp (hp.intervalIntegrable le_rfl htw))
    exact (hcc.continuousOn_mul continuousOn_id isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have htp_eq_Ioi : ∀ tw, T ≤ tw →
      ∫ τ in (0 : ℝ)..tw, τ * p τ = ∫ τ in Set.Ioi (0 : ℝ), τ * p τ := by
    intro tw htw
    have htail_tp_int : IntegrableOn (fun τ ↦ τ * p τ) (Set.Ioi tw) :=
      (integrableOn_zero (μ := volume) (s := Set.Ioi tw)).congr_fun
        (fun τ hτ ↦ by simp [hp_supp τ (htw.trans hτ.le)]) measurableSet_Ioi
    have hzero : ∫ τ in Set.Ioi tw, τ * p τ = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ by simp [hp_supp τ (htw.trans hτ.le)]
    have hsplit := MeasureTheory.setIntegral_union
      (Set.Ioc_disjoint_Ioi_same (a := (0 : ℝ)) (b := tw)) measurableSet_Ioi
      (htp_int_Ioc tw (hT.le.trans htw)) htail_tp_int
    rw [Set.Ioc_union_Ioi_eq_Ioi (hT.le.trans htw), hzero, add_zero,
      ← intervalIntegral.integral_of_le (hT.le.trans htw)] at hsplit
    exact hsplit.symm
  have hEA : ∀ tw, T ≤ tw → expectedTravelTime p d vw vb tw = expectedTravelTimeA p d vb := by
    intro tw htw
    have htw0 : 0 ≤ tw := hT.le.trans htw
    have hi1 : IntervalIntegrable (fun τ ↦ (d / vb) * p τ) volume 0 tw :=
      (hp.intervalIntegrable le_rfl htw0).const_mul (d / vb)
    have hi2 : IntervalIntegrable (fun τ ↦ τ * p τ) volume 0 tw :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le htw0).mpr (htp_int_Ioc tw htw0)
    have hfun : (fun τ ↦ (d / vb + τ) * p τ) = fun τ ↦ (d / vb) * p τ + τ * p τ := by
      ext τ; ring
    rw [expectedTravelTime_def, hfun, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, hIoc_p tw htw, htp_eq_Ioi tw htw,
      expectedTravelTimeA_def]
    ring
  have hstrict : ∀ tw ∈ Set.Ioo 0 T,
      min (expectedTravelTimeB d vw) (expectedTravelTimeA p d vb) <
        expectedTravelTime p d vw vb tw := by
    intro tw htw
    rw [← expectedTravelTime_zero p d vw vb, ← hEA T le_rfl]
    exact expectedTravelTime_gt_min_endpoints_of_strictMonoOn_appearanceRate le_rfl hT htd hR
      (hp.intervalIntegrable le_rfl hT.le) hcont hmono htw
  refine ⟨hEA, hstrict, fun tw htw ↦ ?_⟩
  rcases le_or_gt T tw with hge | hlt
  · rw [hEA tw hge]
    exact min_le_right _ _
  · rcases eq_or_lt_of_le htw with rfl | hpos
    · rw [expectedTravelTime_zero]
      exact min_le_left _ _
    · exact (hstrict tw ⟨hpos, hlt⟩).le

/-! ### Falling appearance rates: interior minima and boundary regimes -/

/-- When the appearance rate $\lambda(t)$ is strictly decreasing on $(a, b)$ with $0 \le a < b$
and $T_\delta > 0$, any stationary point $T_W^* \in (a, b)$ with $\lambda(T_W^*) = 1/T_\delta$
is the unique strict global minimum of $E[T_t]$ on $[a, b]$. -/
theorem expectedTravelTime_lt_endpoints_of_strictAntiOn_appearanceRate {p : ℝ → ℝ}
    {a b d vw vb twStar : ℝ} (ha : 0 ≤ a) (hab : a < b) (htd : 0 < travelTimeDiff d vw vb)
    (hR : ∀ t ∈ Set.Ioo a b, 0 < survivalProb p t)
    (hint : IntervalIntegrable p volume 0 b) (hcont : ContinuousOn p (Set.Ioo a b))
    (hanti : StrictAntiOn (appearanceRate p) (Set.Ioo a b)) (htw : twStar ∈ Set.Ioo a b)
    (hstat : appearanceRate p twStar = (travelTimeDiff d vw vb)⁻¹) :
    StrictAntiOn (expectedTravelTime p d vw vb) (Set.Icc a twStar) ∧
      StrictMonoOn (expectedTravelTime p d vw vb) (Set.Icc twStar b) ∧
      (∀ tw ∈ Set.Icc a b, tw ≠ twStar →
        expectedTravelTime p d vw vb twStar < expectedTravelTime p d vw vb tw) := by
  have hE_cont : ContinuousOn (expectedTravelTime p d vw vb) (Set.Icc a b) :=
    continuousOn_expectedTravelTime ha hab.le hint d vw vb
  have hanti_left : StrictAntiOn (expectedTravelTime p d vw vb) (Set.Icc a twStar) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg
      (f' := fun x ↦ survivalProb p x - travelTimeDiff d vw vb * p x) (convex_Icc a twStar)
      (hE_cont.mono (Set.Icc_subset_Icc_right htw.2.le)) ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (hasDerivAt_expectedTravelTime_on_Ioo ha hab.le hint hcont
        ⟨hx.1, hx.2.trans htw.2⟩ d vw vb).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx_ab : x ∈ Set.Ioo a b := ⟨hx.1, hx.2.trans htw.2⟩
      exact expectedTravelTime_deriv_neg_of_inv_lt_appearanceRate htd (hR x hx_ab)
        (hstat ▸ hanti hx_ab htw hx.2)
  have hmono_right : StrictMonoOn (expectedTravelTime p d vw vb) (Set.Icc twStar b) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos
      (f' := fun x ↦ survivalProb p x - travelTimeDiff d vw vb * p x) (convex_Icc twStar b)
      (hE_cont.mono (Set.Icc_subset_Icc_left htw.1.le)) ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (hasDerivAt_expectedTravelTime_on_Ioo ha hab.le hint hcont
        ⟨htw.1.trans hx.1, hx.2⟩ d vw vb).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx_ab : x ∈ Set.Ioo a b := ⟨htw.1.trans hx.1, hx.2⟩
      exact expectedTravelTime_deriv_pos_of_appearanceRate_lt htd (hR x hx_ab)
        (hstat ▸ hanti htw hx_ab hx.1)
  refine ⟨hanti_left, hmono_right, fun tw htw_Icc hne ↦ ?_⟩
  rcases lt_trichotomy tw twStar with hlt | rfl | hgt
  · exact hanti_left ⟨htw_Icc.1, hlt.le⟩ ⟨htw.1.le, le_rfl⟩ hlt
  · exact (hne rfl).elim
  · exact hmono_right ⟨le_rfl, htw.2.le⟩ ⟨hgt.le, htw_Icc.2⟩ hgt

/-- Full-horizon falling-hazard optimality: if $p$ is an arrival density with finite mean and a
strictly decreasing appearance rate on $(0, \infty)$ attaining $1/T_\delta$ at $T_W^* > 0$, then
$T_W^*$ strictly outperforms every other threshold $T_W \ge 0$, including both Strategy B and
Strategy A. -/
theorem expectedTravelTime_lt_of_strictAntiOn_appearanceRate_Ioi {p : ℝ → ℝ}
    (hp : IsArrivalDensity p) (hint : IntegrableOn (fun τ ↦ τ * p τ) (Set.Ioi 0))
    {d vw vb twStar : ℝ} (htd : 0 < travelTimeDiff d vw vb)
    (hR : ∀ t ∈ Set.Ioi 0, 0 < survivalProb p t) (hcont : ContinuousOn p (Set.Ioi 0))
    (hanti : StrictAntiOn (appearanceRate p) (Set.Ioi 0)) (htw : 0 < twStar)
    (hstat : appearanceRate p twStar = (travelTimeDiff d vw vb)⁻¹) :
    StrictAntiOn (expectedTravelTime p d vw vb) (Set.Icc 0 twStar) ∧
      (∀ c, twStar ≤ c → StrictMonoOn (expectedTravelTime p d vw vb) (Set.Icc twStar c)) ∧
      (∀ tw, 0 ≤ tw → tw ≠ twStar →
        expectedTravelTime p d vw vb twStar < expectedTravelTime p d vw vb tw) ∧
      expectedTravelTime p d vw vb twStar < expectedTravelTimeB d vw ∧
      expectedTravelTime p d vw vb twStar < expectedTravelTimeA p d vb := by
  have hmono_of : ∀ c, twStar ≤ c →
      StrictMonoOn (expectedTravelTime p d vw vb) (Set.Icc twStar c) := by
    intro c hc
    have hE_cont : ContinuousOn (expectedTravelTime p d vw vb) (Set.Icc twStar c) :=
      continuousOn_expectedTravelTime htw.le hc (hp.intervalIntegrable le_rfl (htw.le.trans hc))
        d vw vb
    refine strictMonoOn_of_hasDerivWithinAt_pos
      (f' := fun x ↦ survivalProb p x - travelTimeDiff d vw vb * p x) (convex_Icc twStar c)
      hE_cont ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (hasDerivAt_expectedTravelTime_on_Ioo htw.le hc
        (hp.intervalIntegrable le_rfl (htw.le.trans hc))
        (hcont.mono (Set.Ioo_subset_Ioi_self.trans (Set.Ioi_subset_Ioi htw.le)))
        hx d vw vb).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact expectedTravelTime_deriv_pos_of_appearanceRate_lt htd (hR x (htw.trans hx.1))
        (hstat ▸ hanti htw (htw.trans hx.1) hx.1)
  have hanti_left : StrictAntiOn (expectedTravelTime p d vw vb) (Set.Icc 0 twStar) := by
    have hE_cont : ContinuousOn (expectedTravelTime p d vw vb) (Set.Icc 0 twStar) :=
      continuousOn_expectedTravelTime le_rfl htw.le (hp.intervalIntegrable le_rfl htw.le) d vw vb
    refine strictAntiOn_of_hasDerivWithinAt_neg
      (f' := fun x ↦ survivalProb p x - travelTimeDiff d vw vb * p x) (convex_Icc 0 twStar)
      hE_cont ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (hasDerivAt_expectedTravelTime_on_Ioo le_rfl htw.le
        (hp.intervalIntegrable le_rfl htw.le) (hcont.mono Set.Ioo_subset_Ioi_self)
        hx d vw vb).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact expectedTravelTime_deriv_neg_of_inv_lt_appearanceRate htd (hR x hx.1)
        (hstat ▸ hanti hx.1 htw hx.2)
  have hpt : ∀ tw, 0 ≤ tw → tw ≠ twStar →
      expectedTravelTime p d vw vb twStar < expectedTravelTime p d vw vb tw := by
    intro tw htw0 hne
    rcases lt_trichotomy tw twStar with hlt | rfl | hgt
    · exact hanti_left ⟨htw0, hlt.le⟩ ⟨htw.le, le_rfl⟩ hlt
    · exact (hne rfl).elim
    · exact (hmono_of tw hgt.le) ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt
  have hlt_B : expectedTravelTime p d vw vb twStar < expectedTravelTimeB d vw := by
    rw [← expectedTravelTime_zero p d vw vb]
    exact hpt 0 le_rfl htw.ne
  have hlt_one : expectedTravelTime p d vw vb twStar < expectedTravelTime p d vw vb (twStar + 1) :=
    hpt (twStar + 1) (by linarith) (by linarith)
  have hev_ge : ∀ᶠ c in Filter.atTop,
      expectedTravelTime p d vw vb (twStar + 1) ≤ expectedTravelTime p d vw vb c := by
    filter_upwards [eventually_ge_atTop (twStar + 1)] with c hc
    rcases eq_or_lt_of_le hc with rfl | hlt_c
    · exact le_rfl
    · exact ((hmono_of c (by linarith)) ⟨by linarith, hc⟩ ⟨by linarith, le_rfl⟩ hlt_c).le
  have hle_A : expectedTravelTime p d vw vb (twStar + 1) ≤ expectedTravelTimeA p d vb :=
    ge_of_tendsto (tendsto_expectedTravelTime_atTop hp hint d vw vb) hev_ge
  exact ⟨hanti_left, hmono_of, hpt, hlt_B, hlt_one.trans_le hle_A⟩

/-- When the appearance rate remains strictly above $1 / T_\delta$ on $(a, b)$, the expected
travel time is strictly decreasing on $[a, b]$, so waiting up to $b$ strictly improves on every
smaller threshold $T_W \in [a, b)$. -/
theorem strictAntiOn_expectedTravelTime_of_inv_lt_appearanceRate {p : ℝ → ℝ} {a b d vw vb : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (htd : 0 < travelTimeDiff d vw vb)
    (hR : ∀ t ∈ Set.Ioo a b, 0 < survivalProb p t)
    (hint : IntervalIntegrable p volume 0 b) (hcont : ContinuousOn p (Set.Ioo a b))
    (hlam : ∀ t ∈ Set.Ioo a b, (travelTimeDiff d vw vb)⁻¹ < appearanceRate p t) :
    StrictAntiOn (expectedTravelTime p d vw vb) (Set.Icc a b) := by
  have hE_cont : ContinuousOn (expectedTravelTime p d vw vb) (Set.Icc a b) :=
    continuousOn_expectedTravelTime ha hab hint d vw vb
  refine strictAntiOn_of_hasDerivWithinAt_neg
    (f' := fun x ↦ survivalProb p x - travelTimeDiff d vw vb * p x) (convex_Icc a b) hE_cont ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_expectedTravelTime_on_Ioo ha hab hint hcont hx d vw vb).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact expectedTravelTime_deriv_neg_of_inv_lt_appearanceRate htd (hR x hx) (hlam x hx)

/-- When the appearance rate remains strictly below $1 / T_\delta$ on $(a, b)$, the expected travel
time is strictly increasing on $[a, b]$, so the left endpoint $a$ strictly outperforms every
larger threshold $T_W \in (a, b]$. -/
theorem strictMonoOn_expectedTravelTime_of_appearanceRate_lt_inv {p : ℝ → ℝ} {a b d vw vb : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (htd : 0 < travelTimeDiff d vw vb)
    (hR : ∀ t ∈ Set.Ioo a b, 0 < survivalProb p t)
    (hint : IntervalIntegrable p volume 0 b) (hcont : ContinuousOn p (Set.Ioo a b))
    (hlam : ∀ t ∈ Set.Ioo a b, appearanceRate p t < (travelTimeDiff d vw vb)⁻¹) :
    StrictMonoOn (expectedTravelTime p d vw vb) (Set.Icc a b) := by
  have hE_cont : ContinuousOn (expectedTravelTime p d vw vb) (Set.Icc a b) :=
    continuousOn_expectedTravelTime ha hab hint d vw vb
  refine strictMonoOn_of_hasDerivWithinAt_pos
    (f' := fun x ↦ survivalProb p x - travelTimeDiff d vw vb * p x) (convex_Icc a b) hE_cont ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_expectedTravelTime_on_Ioo ha hab hint hcont hx d vw vb).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact expectedTravelTime_deriv_pos_of_appearanceRate_lt htd (hR x hx) (hlam x hx)

/-! ### Non-vacuity witnesses: Weibull rising hazard and Lomax falling hazard -/

private theorem arrivalMeasure_weibullPDFReal_two_one :
    arrivalMeasure (TauCeti.Probability.weibullPDFReal 2 1) =
      TauCeti.Probability.weibullMeasure 2 1 := by
  rw [arrivalMeasure_def, TauCeti.Probability.weibullMeasure_def]
  refine withDensity_congr_ae ?_
  filter_upwards with t
  rw [TauCeti.Probability.weibullPDF_eq_ofReal]
  rcases le_or_gt t 0 with ht0 | ht_pos
  · rw [TauCeti.Probability.weibullPDFReal_of_nonpos ht0]
    split_ifs <;> simp
  · rw [ite_eq_left ht_pos.le]

/-- `TauCeti.Probability.weibullPDFReal 2 1` is an arrival probability density with finite mean
on $(0, \infty)$. -/
theorem isArrivalDensity_weibullPDFReal_two_one :
    IsArrivalDensity (TauCeti.Probability.weibullPDFReal 2 1) ∧
      IntegrableOn (fun τ ↦ τ * TauCeti.Probability.weibullPDFReal 2 1 τ) (Set.Ioi 0) := by
  have hint_all : Integrable (TauCeti.Probability.weibullPDFReal 2 1) :=
    TauCeti.Probability.integrable_weibullPDFReal 2 1
  have hint_id : Integrable (fun τ : ℝ ↦ τ) (TauCeti.Probability.weibullMeasure 2 1) := by
    simpa using TauCeti.Probability.integrable_pow_weibullMeasure 2 1 1
  rw [TauCeti.Probability.integrable_weibullMeasure_iff] at hint_id
  have huniv : ∫ τ, TauCeti.Probability.weibullPDFReal 2 1 τ =
      ∫ τ in Set.Iic (0 : ℝ) ∪ Set.Ioi (0 : ℝ), TauCeti.Probability.weibullPDFReal 2 1 τ := by
    rw [Set.Iic_union_Ioi, setIntegral_univ]
  have hzero : ∫ τ in Set.Iic (0 : ℝ), TauCeti.Probability.weibullPDFReal 2 1 τ = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦
      TauCeti.Probability.weibullPDFReal_of_nonpos hτ 2 1
  have hIoi_eq : ∫ τ in Set.Ioi (0 : ℝ), TauCeti.Probability.weibullPDFReal 2 1 τ =
      ∫ τ, TauCeti.Probability.weibullPDFReal 2 1 τ := by
    rw [huniv, setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint_all.integrableOn hint_all.integrableOn, hzero, zero_add]
  refine ⟨⟨fun t _ ↦ TauCeti.Probability.weibullPDFReal_nonneg 2 1 t,
      hint_all.integrableOn, ?_⟩, ?_⟩
  · rw [hIoi_eq, TauCeti.Probability.integral_weibullPDFReal (by norm_num) (by norm_num)]
  · refine hint_id.integrableOn.congr_fun (fun τ _ ↦ ?_) measurableSet_Ioi
    simp [smul_eq_mul, mul_comm]

/-- For the Weibull ($k = 2, s = 1$) density, $R(t) = e^{-t^2}$ and $\lambda(t) = 2t$ on
$(0, \infty)$. -/
theorem survivalProb_and_appearanceRate_weibullTwo {t : ℝ} (ht : 0 < t) :
    survivalProb (TauCeti.Probability.weibullPDFReal 2 1) t = Real.exp (-(t ^ 2)) ∧
      appearanceRate (TauCeti.Probability.weibullPDFReal 2 1) t = 2 * t := by
  have hdens := isArrivalDensity_weibullPDFReal_two_one.1
  have hsurv : survivalProb (TauCeti.Probability.weibullPDFReal 2 1) t = Real.exp (-(t ^ 2)) := by
    rw [survivalProb_eq_one_sub_cdf hdens ht.le, arrivalMeasure_weibullPDFReal_two_one,
      TauCeti.Probability.cdf_weibullMeasure_eq (by norm_num) (by norm_num),
      ite_eq_right (not_le.mpr ht)]
    norm_num
  have hpdf : TauCeti.Probability.weibullPDFReal 2 1 t = 2 * t * Real.exp (-(t ^ 2)) := by
    rw [TauCeti.Probability.weibullPDFReal_of_pos (by norm_num) (by norm_num) ht]
    norm_num
  refine ⟨hsurv, ?_⟩
  rw [appearanceRate_def, hpdf, hsurv]
  exact mul_div_cancel_right₀ _ (Real.exp_ne_zero _)

/-- Concrete rising-hazard non-vacuity witness: for the Weibull ($k = 2, s = 1$) arrival density,
every positive waiting threshold $T_W > 0$ gives strictly greater expected travel time than
$\min(E_B[T_t], E_A[T_t])$. -/
theorem expectedTravelTime_gt_min_B_A_weibullTwo {d vw vb tw : ℝ} (hd : 0 < d) (hvw : 0 < vw)
    (hvb : vw < vb) (htw : 0 < tw) :
    min (expectedTravelTimeB d vw)
        (expectedTravelTimeA (TauCeti.Probability.weibullPDFReal 2 1) d vb) <
      expectedTravelTime (TauCeti.Probability.weibullPDFReal 2 1) d vw vb tw := by
  have ⟨hdens, hint⟩ := isArrivalDensity_weibullPDFReal_two_one
  have htd := travelTimeDiff_pos hd hvw hvb
  have hR : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < survivalProb (TauCeti.Probability.weibullPDFReal 2 1) t :=
    fun t ht ↦ by
      rw [(survivalProb_and_appearanceRate_weibullTwo ht).1]
      exact Real.exp_pos _
  have hcont : ContinuousOn (TauCeti.Probability.weibullPDFReal 2 1) (Set.Ioi 0) := by
    have hcont_pos : ContinuousOn (fun t : ℝ ↦ 2 * t * Real.exp (-(t ^ 2))) (Set.Ioi 0) :=
      ((continuous_const.mul continuous_id).mul
        (Real.continuous_exp.comp (continuous_id.pow 2).neg)).continuousOn
    refine hcont_pos.congr fun t ht ↦ ?_
    rw [TauCeti.Probability.weibullPDFReal_of_pos (by norm_num) (by norm_num) ht]
    norm_num
  have hmono : StrictMonoOn (appearanceRate (TauCeti.Probability.weibullPDFReal 2 1))
      (Set.Ioi 0) := by
    intro s hs t ht hst
    rw [(survivalProb_and_appearanceRate_weibullTwo hs).2,
      (survivalProb_and_appearanceRate_weibullTwo ht).2]
    linarith
  exact expectedTravelTime_gt_min_B_A_of_strictMonoOn_appearanceRate_Ioi hdens hint htd hR hcont
    hmono htw

/-- Lomax (Pareto Type II, shape $\alpha = 2$) arrival density
$p(t) = \frac{2}{(1 + t)^3} \mathbf{1}_{[0, \infty)}(t)$, whose appearance rate
$\lambda(t) = \frac{2}{1 + t}$ is strictly falling on $[0, \infty)$. -/
noncomputable def lomaxTwoDensity (t : ℝ) : ℝ :=
  Set.indicator (Set.Ici 0) (fun u ↦ 2 / (1 + u) ^ 3) t

/-- Definitional expansion of `lomaxTwoDensity`. -/
theorem lomaxTwoDensity_def :
    lomaxTwoDensity = Set.indicator (Set.Ici 0) (fun u ↦ 2 / (1 + u) ^ 3) := rfl

private theorem hasDerivAt_lomax_surv (x : ℝ) (hx : 0 ≤ x) :
    HasDerivAt (fun t : ℝ ↦ -(1 + t)⁻¹ ^ 2) (2 / (1 + x) ^ 3) x := by
  have hpos : (1 + x) ≠ 0 := by linarith
  have hd_inv : HasDerivAt (fun t : ℝ ↦ (1 + t)⁻¹) (-1 / (1 + x) ^ 2) x :=
    ((hasDerivAt_id x).const_add (1 : ℝ)).inv hpos
  have hd_sq := (hd_inv.pow 2).neg
  convert hd_sq using 1
  norm_num
  field_simp

private theorem hasDerivAt_lomax_mean (x : ℝ) (hx : 0 ≤ x) :
    HasDerivAt (fun t : ℝ ↦ -2 * (1 + t)⁻¹ + ((1 + t)⁻¹) ^ 2) (x * (2 / (1 + x) ^ 3)) x := by
  have hpos : (1 + x) ≠ 0 := by linarith
  have hd_inv : HasDerivAt (fun t : ℝ ↦ (1 + t)⁻¹) (-1 / (1 + x) ^ 2) x :=
    ((hasDerivAt_id x).const_add (1 : ℝ)).inv hpos
  have hd_full := (hd_inv.const_mul (-2)).add (hd_inv.pow 2)
  convert hd_full using 1
  norm_num
  field_simp
  ring

private theorem integrableOn_lomaxTwoDensity_Ioi :
    IntegrableOn lomaxTwoDensity (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), lomaxTwoDensity t = 1 := by
  have hlim : Filter.Tendsto (fun t : ℝ ↦ -(1 + t)⁻¹ ^ 2) Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun t : ℝ ↦ (1 + t)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun t : ℝ ↦ show t ≤ 1 + t by linarith)
        tendsto_id)
    simpa using (hinv.pow 2).neg
  have hint_pos : IntegrableOn (fun t : ℝ ↦ 2 / (1 + t) ^ 3) (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg'
      (fun x hx ↦ hasDerivAt_lomax_surv x hx)
      (fun x hx ↦ div_nonneg (by norm_num) (pow_nonneg (by linarith [Set.mem_Ioi.mp hx]) 3))
      hlim
  have hint_lomax : IntegrableOn lomaxTwoDensity (Set.Ioi 0) :=
    hint_pos.congr_fun (fun t ht ↦ by rw [lomaxTwoDensity_def, Set.indicator_of_mem ht.le])
      measurableSet_Ioi
  have hint_lim : Filter.Tendsto (fun b : ℝ ↦ ∫ t in (0 : ℝ)..b, 2 / (1 + t) ^ 3) Filter.atTop
      (nhds 1) := by
    have hev : (fun b : ℝ ↦ ∫ t in (0 : ℝ)..b, 2 / (1 + t) ^ 3) =ᶠ[Filter.atTop]
        fun b ↦ -(1 + b)⁻¹ ^ 2 + 1 := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
      have hderiv : ∀ x ∈ Set.uIcc 0 b,
          HasDerivAt (fun t : ℝ ↦ -((1 + t)⁻¹) ^ 2) (2 / (1 + x) ^ 3) x := by
        intro x hx
        rw [Set.uIcc_of_le hb] at hx
        exact hasDerivAt_lomax_surv x hx.1
      have hi : IntervalIntegrable (fun t : ℝ ↦ 2 / (1 + t) ^ 3) volume 0 b :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr
          (hint_pos.mono_set Set.Ioc_subset_Ioi_self)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi]
      norm_num
    refine Filter.Tendsto.congr' hev.symm ?_
    simpa using hlim.add tendsto_const_nhds
  have hint_eq : ∫ t in Set.Ioi (0 : ℝ), lomaxTwoDensity t = 1 := by
    have heq : ∫ t in Set.Ioi (0 : ℝ), lomaxTwoDensity t =
        ∫ t in Set.Ioi (0 : ℝ), 2 / (1 + t) ^ 3 :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
        rw [lomaxTwoDensity_def, Set.indicator_of_mem ht.le]
    rw [heq]
    exact tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hint_pos Filter.tendsto_id)
      hint_lim
  exact ⟨hint_lomax, hint_eq⟩

/-- `lomaxTwoDensity` is a valid arrival density with finite mean $1$, survival probability
$R(t) = 1/(1 + t)^2$, and strictly falling appearance rate $\lambda(t) = 2/(1 + t)$. -/
theorem lomaxTwoDensity_properties :
    IsArrivalDensity lomaxTwoDensity ∧
      IntegrableOn (fun τ ↦ τ * lomaxTwoDensity τ) (Set.Ioi 0) ∧
      ∫ τ in Set.Ioi (0 : ℝ), τ * lomaxTwoDensity τ = 1 ∧
      (∀ t, 0 ≤ t → survivalProb lomaxTwoDensity t = 1 / (1 + t) ^ 2) ∧
      (∀ t, 0 ≤ t → appearanceRate lomaxTwoDensity t = 2 / (1 + t)) := by
  have ⟨hint_lomax, hint_eq1⟩ := integrableOn_lomaxTwoDensity_Ioi
  have hnn : ∀ t, 0 ≤ t → 0 ≤ lomaxTwoDensity t := fun t ht ↦ by
    rw [lomaxTwoDensity_def, Set.indicator_of_mem ht]
    exact div_nonneg (by norm_num) (pow_nonneg (by linarith) 3)
  have hdens : IsArrivalDensity lomaxTwoDensity := ⟨hnn, hint_lomax, hint_eq1⟩
  have hlim_mean : Filter.Tendsto (fun t : ℝ ↦ -2 * (1 + t)⁻¹ + ((1 + t)⁻¹) ^ 2)
      Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun t : ℝ ↦ (1 + t)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun t : ℝ ↦ show t ≤ 1 + t by linarith)
        tendsto_id)
    simpa using ((tendsto_const_nhds (x := (-2 : ℝ))).mul hinv).add (hinv.pow 2)
  have hint_pos_mean : IntegrableOn (fun t : ℝ ↦ t * (2 / (1 + t) ^ 3)) (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg'
      (fun x hx ↦ hasDerivAt_lomax_mean x hx)
      (fun x hx ↦ mul_nonneg (le_of_lt hx)
        (div_nonneg (by norm_num) (pow_nonneg (by linarith [Set.mem_Ioi.mp hx]) 3)))
      hlim_mean
  have hint_mean : IntegrableOn (fun τ ↦ τ * lomaxTwoDensity τ) (Set.Ioi 0) :=
    hint_pos_mean.congr_fun (fun t ht ↦ by rw [lomaxTwoDensity_def, Set.indicator_of_mem ht.le])
      measurableSet_Ioi
  have hmean_val : ∫ τ in Set.Ioi (0 : ℝ), τ * lomaxTwoDensity τ = 1 := by
    have heq : ∫ τ in Set.Ioi (0 : ℝ), τ * lomaxTwoDensity τ =
        ∫ t in Set.Ioi (0 : ℝ), t * (2 / (1 + t) ^ 3) :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
        rw [lomaxTwoDensity_def, Set.indicator_of_mem ht.le]
    have hlim_int : Filter.Tendsto (fun b : ℝ ↦ ∫ t in (0 : ℝ)..b, t * (2 / (1 + t) ^ 3))
        Filter.atTop (nhds 1) := by
      have hev : (fun b : ℝ ↦ ∫ t in (0 : ℝ)..b, t * (2 / (1 + t) ^ 3)) =ᶠ[Filter.atTop]
          fun b ↦ (-2 * (1 + b)⁻¹ + ((1 + b)⁻¹) ^ 2) + 1 := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
        have hderiv : ∀ x ∈ Set.uIcc 0 b,
            HasDerivAt (fun t : ℝ ↦ -2 * (1 + t)⁻¹ + ((1 + t)⁻¹) ^ 2)
              (x * (2 / (1 + x) ^ 3)) x := by
          intro x hx
          rw [Set.uIcc_of_le hb] at hx
          exact hasDerivAt_lomax_mean x hx.1
        have hi : IntervalIntegrable (fun t : ℝ ↦ t * (2 / (1 + t) ^ 3)) volume 0 b :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr
            (hint_pos_mean.mono_set Set.Ioc_subset_Ioi_self)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi]
        norm_num
      refine Filter.Tendsto.congr' hev.symm ?_
      simpa using hlim_mean.add tendsto_const_nhds
    rw [heq]
    exact tendsto_nhds_unique
      (intervalIntegral_tendsto_integral_Ioi 0 hint_pos_mean Filter.tendsto_id) hlim_int
  have hsurv : ∀ t, 0 ≤ t → survivalProb lomaxTwoDensity t = 1 / (1 + t) ^ 2 := by
    intro t ht
    have hcongr : ∫ τ in (0 : ℝ)..t, lomaxTwoDensity τ = ∫ τ in (0 : ℝ)..t, 2 / (1 + τ) ^ 3 := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [Set.uIcc_of_le ht] at hτ
      rw [lomaxTwoDensity_def, Set.indicator_of_mem hτ.1]
    have hderiv : ∀ x ∈ Set.uIcc 0 t,
        HasDerivAt (fun u : ℝ ↦ -((1 + u)⁻¹) ^ 2) (2 / (1 + x) ^ 3) x := by
      intro x hx
      rw [Set.uIcc_of_le ht] at hx
      exact hasDerivAt_lomax_surv x hx.1
    have hi : IntervalIntegrable (fun τ : ℝ ↦ 2 / (1 + τ) ^ 3) volume 0 t := by
      rw [intervalIntegrable_iff, Set.uIoc_of_le ht]
      exact (hint_lomax.mono_set Set.Ioc_subset_Ioi_self).congr_fun
        (fun τ hτ ↦ by rw [lomaxTwoDensity_def, Set.indicator_of_mem hτ.1.le]) measurableSet_Ioc
    rw [survivalProb_def, hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi]
    norm_num
  have hlam : ∀ t, 0 ≤ t → appearanceRate lomaxTwoDensity t = 2 / (1 + t) := by
    intro t ht
    rw [appearanceRate_def, hsurv t ht, lomaxTwoDensity_def, Set.indicator_of_mem ht]
    have hpos : 1 + t ≠ 0 := by linarith
    field_simp
  exact ⟨hdens, hint_mean, hmean_val, hsurv, hlam⟩

/-- Concrete falling-hazard non-vacuity witness: for the Lomax density `lomaxTwoDensity` with
parameters $d = 3/2, v_w = 1, v_b = 2$ ($T_\delta = 3/4$), the interior stationary threshold
$T_W^* = 1/2$ strictly beats every other threshold $T_W \ge 0$, including both Strategy B and
Strategy A. -/
theorem expectedTravelTime_lt_B_A_lomaxTwo_witness :
    StrictAntiOn (expectedTravelTime lomaxTwoDensity (3 / 2) 1 2) (Set.Icc 0 (1 / 2)) ∧
      (∀ tw, 0 ≤ tw → tw ≠ 1 / 2 →
        expectedTravelTime lomaxTwoDensity (3 / 2) 1 2 (1 / 2) <
          expectedTravelTime lomaxTwoDensity (3 / 2) 1 2 tw) ∧
      expectedTravelTime lomaxTwoDensity (3 / 2) 1 2 (1 / 2) <
        expectedTravelTimeB (3 / 2) 1 ∧
      expectedTravelTime lomaxTwoDensity (3 / 2) 1 2 (1 / 2) <
        expectedTravelTimeA lomaxTwoDensity (3 / 2) 2 := by
  have ⟨hdens, hint_mean, _, hsurv, hlam⟩ := lomaxTwoDensity_properties
  have htd : travelTimeDiff (3 / 2) 1 2 = 3 / 4 := by
    rw [travelTimeDiff_def]
    norm_num
  have hcont : ContinuousOn lomaxTwoDensity (Set.Ioi 0) := by
    have hbase : ContinuousOn (fun u : ℝ ↦ 2 / (1 + u) ^ 3) (Set.Ioi 0) :=
      continuousOn_const.div₀ ((continuousOn_const.add continuousOn_id).pow 3)
        fun u hu ↦ pow_ne_zero 3 (by linarith [Set.mem_Ioi.mp hu])
    exact hbase.congr fun u hu ↦ by rw [lomaxTwoDensity_def, Set.indicator_of_mem hu.le]
  have hanti : StrictAntiOn (appearanceRate lomaxTwoDensity) (Set.Ioi 0) := by
    intro s hs t ht hst
    rw [hlam s hs.le, hlam t ht.le]
    exact div_lt_div_of_pos_left (by norm_num) (by linarith [Set.mem_Ioi.mp hs])
      (by linarith)
  have hR : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < survivalProb lomaxTwoDensity t := fun t ht ↦ by
    rw [hsurv t ht.le]
    exact div_pos zero_lt_one (sq_pos_of_pos (by linarith [Set.mem_Ioi.mp ht]))
  have hstat : appearanceRate lomaxTwoDensity (1 / 2) = (travelTimeDiff (3 / 2) 1 2)⁻¹ := by
    rw [hlam (1 / 2) (by norm_num), htd]
    norm_num
  have hres := expectedTravelTime_lt_of_strictAntiOn_appearanceRate_Ioi hdens hint_mean
    (by rw [htd]; norm_num) hR hcont hanti (by norm_num) hstat
  exact ⟨hres.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2⟩

end Papers.arxiv_0802_3653
