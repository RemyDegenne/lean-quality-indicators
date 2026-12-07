module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Cutler, Dmitriy Drusvyatskiy, Zaid
   Harchaoui, "Stochastic Optimization under Distributional Drift", arXiv:2108.07356,
   https://arxiv.org/abs/2108.07356. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_07356.HighProbDistSchedule
public import Papers.arxiv_2108_07356.HighProbGapSchedule
public import Papers.arxiv_2108_07356.ConcreteModels

/-!
# Decision-Independent High-Probability Bounds and End-to-End Instantiation (`arxiv-2108.07356`)

Decision-independent (`γ = 0`) high-probability tracking theorems for online proximal stochastic
gradient (distance tracking and function-gap tracking) together with Assumption 5 → Assumption 4 →
Assumption 2 implications and end-to-end joint instantiation of all eight main tracking theorems on
the concrete `EuclideanSpace ℝ (Fin 2)` witness, formalizing Joshua Cutler, Dmitriy Drusvyatskiy,
and Zaid Harchaoui, *Stochastic Optimization under Distributional Drift*
(`arXiv:2108.07356`, JMLR 24(147):1–56, 2023) under standard Lean axioms.

## Main declarations

* `HasStaticFuncGapSubgaussian.hasStaticFuncGapSecondMoments`,
  `HasStaticFuncGapSubgaussian.hasBoundedSecondMoments`: decision-independent chain
  Assumption 5 → Assumption 4 → Assumption 2 with identical `(μ, Δ, σ)`.
* `high_prob_dist_tracking_static_precise_six`, `high_prob_dist_tracking_static_precise`,
  `high_prob_dist_tracking_static_explicit`, `high_prob_dist_tracking_static` (Theorem 3 /
  `HPtrack`): constant-step high-probability distance tracking for online PSG.
* `time_to_track_high_prob_static`, `dist_schedule_high_prob_static` (Theorem 4 /
  `thm:dist_schedul2`): step-decay high-probability distance tracking efficiency for online PSG.
* `high_prob_func_gap_static_precise_six`, `high_prob_func_gap_static_precise`,
  `high_prob_func_gap_static_explicit`, `high_prob_func_gap_static` (Theorem 7 / `thm:hpbound2`):
  constant-step high-probability function-gap tracking for averaged online PSG.
* `time_to_track_gap_hp_static`, `gap_schedule_high_prob_static`,
  `gap_schedule_high_prob_static_of_const_init` (Theorem 8 / `thm:gap_schedulhp2`): step-decay
  high-probability function-gap tracking efficiency for averaged online PSG.
* `joint_model_instantiates_all_main_theorems`: joint end-to-end instantiation of all eight main
  decision-dependent expectation and high-probability tracking theorems on the non-degenerate 2D
  stochastic system.

## Source correspondence

From `main.tex` (`arXiv:2108.07356`):

* Section 3.2 (`HPtrack` / Theorem 3, `thm:dist_schedul2` / Theorem 4):
  `high_prob_dist_tracking_static_precise_six`, `high_prob_dist_tracking_static_precise`,
  `high_prob_dist_tracking_static_explicit`, `high_prob_dist_tracking_static`,
  `time_to_track_high_prob_static`, `dist_schedule_high_prob_static`.
* Section 4.2 (`assmp:funcgap2` → `assmp:funcgap0` → `assump:sec_moment`,
  `thm:hpbound2` / Theorem 7, `thm:gap_schedulhp2` / Theorem 8):
  `HasStaticFuncGapSubgaussian.hasStaticFuncGapSecondMoments`,
  `HasStaticFuncGapSubgaussian.hasBoundedSecondMoments`,
  `high_prob_func_gap_static_precise_six`, `high_prob_func_gap_static_precise`,
  `high_prob_func_gap_static_explicit`, `high_prob_func_gap_static`,
  `time_to_track_gap_hp_static`, `gap_schedule_high_prob_static`,
  `gap_schedule_high_prob_static_of_const_init`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2108_07356

open VariationalAnalysis (InGamma0)

/-! ### Assumption 5 → Assumption 4 → Assumption 2 Implications -/

section StaticHighProbAssumptions

/-- **Assumption 5 implies Assumption 4** with the same constants `(μ, Δ, σ)`:
`HasStaticFuncGapSubgaussian P ℱ gradf z xStar μ Δ σ` implies
`HasStaticFuncGapSecondMoments P gradf z xStar μ Δ σ`. -/
theorem HasStaticFuncGapSubgaussian.hasStaticFuncGapSecondMoments {Ω H : Type*}
    {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {μ L Δ σ : ℝ} {f : Ω → ℕ → H → ℝ} {gradf : Ω → ℕ → H → H} {r₀ : H → EReal}
    {x xStar z : ℕ → Ω → H}
    (hf : ∀ ω t, IsSmoothStronglyConvex μ L (f ω t) (gradf ω t)) (hr : InGamma0 r₀)
    (hxStar : ∀ t ω, xStar t ω = compMinimizer (f ω t) r₀)
    (hsf : IsStochasticFramework P ℱ x xStar z)
    (h : HasStaticFuncGapSubgaussian P ℱ gradf z xStar μ Δ σ) :
    HasStaticFuncGapSecondMoments P gradf z xStar μ Δ σ := by
  have hμ : 0 < μ := (hasStaticFuncGapSubgaussian_iff.1 h).1
  have hdec := h.toHasFuncGapSubgaussian.hasFuncGapSecondMoments (f := fun ω t _ ↦ f ω t)
    (γ := 0) (fun ω t _ ↦ hf ω t) hr le_rfl hμ (fun _ _ _ _ _ ↦ by simp)
    (fun t ω ↦ by rw [hxStar t ω, eqPoint_const_eq_compMinimizer]) hsf
  exact hasFuncGapSecondMoments_const_iff.1 hdec

/-- **Assumption 5 implies Assumption 2** with the same constants `(Δ, σ)` under a shared
regularizer `r₀`. -/
theorem HasStaticFuncGapSubgaussian.hasBoundedSecondMoments {Ω H : Type*}
    {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {μ L Δ σ : ℝ} {f : Ω → ℕ → H → ℝ} {gradf : Ω → ℕ → H → H} {r₀ : H → EReal}
    {x xStar z : ℕ → Ω → H}
    (hf : ∀ ω t, IsSmoothStronglyConvex μ L (f ω t) (gradf ω t)) (hr : InGamma0 r₀)
    (hxStar : ∀ t ω, xStar t ω = compMinimizer (f ω t) r₀)
    (hsf : IsStochasticFramework P ℱ x xStar z)
    (h : HasStaticFuncGapSubgaussian P ℱ gradf z xStar μ Δ σ) :
    HasBoundedSecondMoments P xStar z Δ σ :=
  (h.hasStaticFuncGapSecondMoments hf hr hxStar hsf).hasBoundedSecondMoments hf hr hxStar hsf

end StaticHighProbAssumptions

/-! ### Decision-Independent High-Probability Distance Tracking (Theorems 3 & 4) -/

section OnlineHighProbDistance

private lemma nonempty_of_isProb {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] : Nonempty Ω := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hu := measure_univ (μ := P)
  rw [Set.univ_eq_empty_iff.2 h, measure_empty] at hu
  exact zero_ne_one hu

/-- Precise constant-step high-probability distance tracking for online PSG (`γ = 0`) with
explicit Jin et al. constant `c = 6` and step size `η ≤ 1 / (2 * L)`. -/
theorem high_prob_dist_tracking_static_precise_six {H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {μ L Δ σ η : ℝ}
    {f : Ω → ℕ → H → ℝ} {gradf : Ω → ℕ → H → H} {r : ℕ → H → EReal}
    {x g xStar z : ℕ → Ω → H}
    (hf : ∀ ω t, IsSmoothStronglyConvex μ L (f ω t) (gradf ω t)) (hr : ∀ t, InGamma0 (r t))
    (hxStar : ∀ t ω, xStar t ω = compMinimizer (f ω t) (r t))
    (hrun : ∀ ω, IsPSGRun r (fun _ ↦ η) (fun t ↦ g t ω) (fun t ↦ x t ω))
    (hsf : IsStochasticFramework P ℱ x xStar z)
    (hz_eq : ∀ t ω, z t ω = gradf ω t (x t ω) - g t ω)
    (hsubg : HasSubgaussianDriftNoise P ℱ xStar z Δ σ)
    (hη_le : η ≤ 1 / (2 * L)) (t : ℕ) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    1 - δ ≤ P.real {ω | ‖x t ω - xStar t ω‖ ^ 2 ≤
      (1 - μ * η / 2) ^ t * ‖x 0 ω - xStar 0 ω‖ ^ 2 +
        (8 * η * (6 * σ) ^ 2 / μ + 4 * (Δ / (μ * η)) ^ 2) *
          Real.log (Real.exp 1 / δ)} := by
  obtain ⟨ω₀⟩ := nonempty_of_isProb P
  have h := high_prob_dist_tracking_precise_six
    (f := fun ω s _ ↦ f ω s) (gradf := fun ω s _ ↦ gradf ω s) (γ := 0)
    (fun ω s _ ↦ hf ω s) hr le_rfl (hf ω₀ 0).pos_mu (fun _ _ _ _ _ ↦ by simp)
    (fun s ω ↦ by rw [hxStar s ω, eqPoint_const_eq_compMinimizer])
    hrun hsf hz_eq hsubg hη_le t hδ
  simpa only [sub_zero] using h

universe u v

/-- **Theorem 3 (High-probability distance tracking, `HPtrack`)**, precise two-constant form:
there exists an absolute constant `c ≥ 1` (`c = 6`) independent of all spaces, measures, and
problem parameters such that for online PSG with `η ≤ 1 / (2 * L)` under
`HasSubgaussianDriftNoise`, the precise high-probability distance bound holds for every `t : ℕ`
and `δ ∈ (0, 1)`. -/
theorem high_prob_dist_tracking_static_precise :
    ∃ c : ℝ, 1 ≤ c ∧
      ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        {Ω : Type v} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
        {ℱ : Filtration ℕ mΩ} {μ L Δ σ η : ℝ}
        {f : Ω → ℕ → H → ℝ} {gradf : Ω → ℕ → H → H} {r : ℕ → H → EReal}
        {x g xStar z : ℕ → Ω → H},
        (∀ ω t, IsSmoothStronglyConvex μ L (f ω t) (gradf ω t)) →
        (∀ t, InGamma0 (r t)) →
        (∀ t ω, xStar t ω = compMinimizer (f ω t) (r t)) →
        (∀ ω, IsPSGRun r (fun _ ↦ η) (fun t ↦ g t ω) (fun t ↦ x t ω)) →
        IsStochasticFramework P ℱ x xStar z →
        (∀ t ω, z t ω = gradf ω t (x t ω) - g t ω) →
        HasSubgaussianDriftNoise P ℱ xStar z Δ σ →
        η ≤ 1 / (2 * L) →
        ∀ (t : ℕ) {δ : ℝ}, δ ∈ Set.Ioo 0 1 →
          1 - δ ≤ P.real {ω | ‖x t ω - xStar t ω‖ ^ 2 ≤
            (1 - μ * η / 2) ^ t * ‖x 0 ω - xStar 0 ω‖ ^ 2 +
              (8 * η * (c * σ) ^ 2 / μ + 4 * (Δ / (μ * η)) ^ 2) *
                Real.log (Real.exp 1 / δ)} := by
  refine ⟨6, by norm_num, ?_⟩
  intro H _ _ _ Ω mΩ P _ ℱ μ L Δ σ η f gradf r x g xStar z
    hf hr hxStar hrun hsf hz_eq hsubg hη_le t δ hδ
  exact high_prob_dist_tracking_static_precise_six hf hr hxStar hrun hsf hz_eq hsubg hη_le t hδ

/-- Consolidated constant-step high-probability distance tracking bound for online PSG (`γ = 0`)
with explicit absolute constant `c = 288`. -/
theorem high_prob_dist_tracking_static_explicit {H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {μ L Δ σ η : ℝ}
    {f : Ω → ℕ → H → ℝ} {gradf : Ω → ℕ → H → H} {r : ℕ → H → EReal}
    {x g xStar z : ℕ → Ω → H}
    (hf : ∀ ω t, IsSmoothStronglyConvex μ L (f ω t) (gradf ω t)) (hr : ∀ t, InGamma0 (r t))
    (hxStar : ∀ t ω, xStar t ω = compMinimizer (f ω t) (r t))
    (hrun : ∀ ω, IsPSGRun r (fun _ ↦ η) (fun t ↦ g t ω) (fun t ↦ x t ω))
    (hsf : IsStochasticFramework P ℱ x xStar z)
    (hz_eq : ∀ t ω, z t ω = gradf ω t (x t ω) - g t ω)
    (hsubg : HasSubgaussianDriftNoise P ℱ xStar z Δ σ)
    (hη_le : η ≤ 1 / (2 * L)) (t : ℕ) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    1 - δ ≤ P.real {ω | ‖x t ω - xStar t ω‖ ^ 2 ≤
      (1 - μ * η / 2) ^ t * ‖x 0 ω - xStar 0 ω‖ ^ 2 +
        288 * (η * σ ^ 2 / μ + (Δ / (μ * η)) ^ 2) * Real.log (Real.exp 1 / δ)} := by
  obtain ⟨ω₀⟩ := nonempty_of_isProb P
  have h := high_prob_dist_tracking_explicit
    (f := fun ω s _ ↦ f ω s) (gradf := fun ω s _ ↦ gradf ω s) (γ := 0)
    (fun ω s _ ↦ hf ω s) hr le_rfl (hf ω₀ 0).pos_mu (fun _ _ _ _ _ ↦ by simp)
    (fun s ω ↦ by rw [hxStar s ω, eqPoint_const_eq_compMinimizer])
    hrun hsf hz_eq hsubg hη_le t hδ
  simpa only [sub_zero] using h

/-- **Theorem 3 (High-probability distance tracking, `HPtrack`)**: there exists an absolute
constant `c > 0` (`c = 288`) independent of all spaces, distributions, and problem parameters such
that for every constant-step online PSG trajectory with `η ≤ 1 / (2 * L)` under
`HasSubgaussianDriftNoise`, `‖x t - xStar t‖^2 ≤ (1 - μ * η / 2)^t * ‖x 0 - xStar 0‖^2 +
c * (η * σ^2 / μ + (Δ / (μ * η))^2) * log (e / δ)` holds with probability at least `1 - δ` for all
`t : ℕ` and `δ ∈ (0, 1)`. -/
theorem high_prob_dist_tracking_static :
    ∃ c : ℝ, 0 < c ∧
      ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        {Ω : Type v} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
        {ℱ : Filtration ℕ mΩ} {μ L Δ σ η : ℝ}
        {f : Ω → ℕ → H → ℝ} {gradf : Ω → ℕ → H → H} {r : ℕ → H → EReal}
        {x g xStar z : ℕ → Ω → H},
        (∀ ω t, IsSmoothStronglyConvex μ L (f ω t) (gradf ω t)) →
        (∀ t, InGamma0 (r t)) →
        (∀ t ω, xStar t ω = compMinimizer (f ω t) (r t)) →
        (∀ ω, IsPSGRun r (fun _ ↦ η) (fun t ↦ g t ω) (fun t ↦ x t ω)) →
        IsStochasticFramework P ℱ x xStar z →
        (∀ t ω, z t ω = gradf ω t (x t ω) - g t ω) →
        HasSubgaussianDriftNoise P ℱ xStar z Δ σ →
        η ≤ 1 / (2 * L) →
        ∀ (t : ℕ) {δ : ℝ}, δ ∈ Set.Ioo 0 1 →
          1 - δ ≤ P.real {ω | ‖x t ω - xStar t ω‖ ^ 2 ≤
            (1 - μ * η / 2) ^ t * ‖x 0 ω - xStar 0 ω‖ ^ 2 +
              c * (η * σ ^ 2 / μ + (Δ / (μ * η)) ^ 2) * Real.log (Real.exp 1 / δ)} := by
  refine ⟨288, by norm_num, ?_⟩
  intro H _ _ _ Ω mΩ P _ ℱ μ L Δ σ η f gradf r x g xStar z
    hf hr hxStar hrun hsf hz_eq hsubg hη_le t δ hδ
  exact high_prob_dist_tracking_static_explicit hf hr hxStar hrun hsf hz_eq hsubg hη_le t hδ

/-- **High-probability time-to-track for online PSG in the low drift-to-noise regime**:
decision-independent (`γ = 0`) specialization of `time_to_track_high_prob` for composite
minimizers `xStar`. -/
theorem time_to_track_high_prob_static
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {μ L Δ σ D : ℝ}
    {f : Ω → ℕ → H → ℝ} {gradf : Ω → ℕ → H → H} {r : ℕ → H → EReal}
    {η : ℕ → ℝ} {x g xStar z : ℕ → Ω → H}
    (hf : ∀ ω t, IsSmoothStronglyConvex μ L (f ω t) (gradf ω t)) (hr : ∀ t, InGamma0 (r t))
    (hxStar : ∀ t ω, xStar t ω = compMinimizer (f ω t) (r t))
    (hsf : IsStochasticFramework P ℱ x xStar z)
    (hz_eq : ∀ t ω, z t ω = gradf ω t (x t ω) - g t ω)
    (hsubg : HasSubgaussianDriftNoise P ℱ xStar z Δ σ)
    (hlow : IsLowDriftToNoiseDist μ L Δ σ)
    (hD_pos : 0 < D) (hD0 : ∀ ω, ‖x 0 ω - xStar 0 ω‖ ^ 2 ≤ D)
    (hrun : ∀ ω, IsEpochPSGRunDistHP μ L Δ σ D r η (fun t ↦ g t ω) (fun t ↦ x t ω)) :
    let E_low := (Δ * σ ^ 2 / μ ^ 2) ^ ((2 : ℝ) / 3)
    let T := totalHorizonDistHP μ L Δ σ D
    (T : ℝ) ≤ 49 * ((L / μ) * max (Real.log (μ * L * D / σ ^ 2)) 0 + σ ^ 2 / (μ ^ 2 * E_low)) ∧
      (L / μ) * max (Real.log (μ * L * D / σ ^ 2)) 0 + σ ^ 2 / (μ ^ 2 * E_low) ≤
        (L / μ) * max (Real.log (D / E_low)) 0 + σ ^ 2 / (μ ^ 2 * E_low) ∧
      ∀ {δ : ℝ}, δ ∈ Set.Ioo 0 1 →
        1 - δ ≤ P.real {ω | ‖x T ω - xStar T ω‖ ^ 2 ≤
          432 * (1 + (54 : ℝ) ^ ((1 : ℝ) / 3)) * E_low * Real.log (Real.exp 1 / δ)} := by
  obtain ⟨ω₀⟩ := nonempty_of_isProb P
  have h := time_to_track_high_prob (f := fun ω t _ ↦ f ω t) (gradf := fun ω t _ ↦ gradf ω t)
    (γ := 0) (fun ω t _ ↦ hf ω t) hr le_rfl (hf ω₀ 0).pos_mu (fun _ _ _ _ _ ↦ by simp)
    (fun t ω ↦ by rw [hxStar t ω, eqPoint_const_eq_compMinimizer]) hsf hz_eq hsubg
    (by simpa only [sub_zero] using hlow) hD_pos hD0
    (fun ω ↦ by simpa only [sub_zero] using hrun ω)
  simpa only [sub_zero] using h

/-- **Theorem 4 (Time to track with high probability, `thm:dist_schedul2`)**:
decision-independent (`γ = 0`) specialization of `dist_schedule_high_prob_dec` in the low
drift-to-noise regime `Δ / σ < √(μ / (16 * L^3))`. -/
theorem dist_schedule_high_prob_static
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {μ L Δ σ : ℝ}
    {f : Ω → ℕ → H → ℝ} {gradf : Ω → ℕ → H → H} {r : ℕ → H → EReal}
    {x₀ : Ω → H} {xStar : ℕ → Ω → H}
    (hf : ∀ ω t, IsSmoothStronglyConvex μ L (f ω t) (gradf ω t)) (hr : ∀ t, InGamma0 (r t))
    (hxStar : ∀ t ω, xStar t ω = compMinimizer (f ω t) (r t))
    (hℱ0 : ℱ 0 = ⊥) (hx0_meas : StronglyMeasurable[ℱ 0] x₀)
    (hxStar0_meas : StronglyMeasurable[ℱ 0] (xStar 0))
    (hΔ : 0 < Δ) (hσ : 0 < σ) (hlow : IsLowDriftToNoiseDist μ L Δ σ) :
    let Err := asympDistError μ L Δ σ
    ∃ (η : ℕ → ℝ) (T : ℕ),
      (∀ t, 0 < η t ∧ η t ≤ 1 / (2 * L)) ∧
      (∀ ω, (T : ℝ) ≤
        98 * ((L / μ) * max (Real.log (‖x₀ ω - xStar 0 ω‖ ^ 2 / Err)) 0 +
          σ ^ 2 / (μ ^ 2 * Err))) ∧
      ∀ {x g z : ℕ → Ω → H},
        (∀ ω, x 0 ω = x₀ ω) →
        (∀ ω, IsPSGRun r η (fun t ↦ g t ω) (fun t ↦ x t ω)) →
        IsStochasticFramework P ℱ x xStar z →
        (∀ t ω, z t ω = gradf ω t (x t ω) - g t ω) →
        HasSubgaussianDriftNoise P ℱ xStar z Δ σ →
        ∀ {δ : ℝ}, δ ∈ Set.Ioo 0 1 →
          1 - δ ≤ P.real {ω | ‖x T ω - xStar T ω‖ ^ 2 ≤
            432 * (1 + (54 : ℝ) ^ ((1 : ℝ) / 3)) * Err * Real.log (Real.exp 1 / δ)} := by
  obtain ⟨ω₀⟩ := nonempty_of_isProb P
  have h := dist_schedule_high_prob_dec (P := P) (f := fun ω t _ ↦ f ω t)
    (gradf := fun ω t _ ↦ gradf ω t) (γ := 0)
    (fun ω t _ ↦ hf ω t) hr le_rfl (hf ω₀ 0).pos_mu (fun _ _ _ _ _ ↦ by simp)
    (fun t ω ↦ by rw [hxStar t ω, eqPoint_const_eq_compMinimizer]) hℱ0 hx0_meas hxStar0_meas hΔ hσ
    (by simpa only [sub_zero] using hlow)
  simpa only [sub_zero] using h

end OnlineHighProbDistance

/-! ### Decision-Independent High-Probability Value Tracking (Theorems 7 & 8) -/

section OnlineHighProbGap

/-- Precise constant-step high-probability function-gap tracking for averaged online PSG (`γ = 0`)
under `HasStaticFuncGapSubgaussian` with explicit Jin et al. constant `c = 6`. -/
theorem high_prob_func_gap_static_precise_six {H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {μ L Δ σ η : ℝ}
    {f : Ω → ℕ → H → ℝ} {gradf : Ω → ℕ → H → H} {r₀ : H → EReal}
    {g x xhat xStar z : ℕ → Ω → H}
    (hf : ∀ ω t, IsSmoothStronglyConvex μ L (f ω t) (gradf ω t)) (hr : InGamma0 r₀)
    (hxStar : ∀ t ω, xStar t ω = compMinimizer (f ω t) r₀)
    (hrun : ∀ ω, IsAvgPSGRun μ μ (fun _ ↦ r₀) (fun _ ↦ η)
      (fun t ↦ g t ω) (fun t ↦ x t ω) (fun t ↦ xhat t ω))
    (hx0_dom : ∀ ω, r₀ (x 0 ω) ≠ ⊤) (hsf : IsStochasticFramework P ℱ x xStar z)
    (hz_eq : ∀ t ω, z t ω = gradf ω t (x t ω) - g t ω)
    (hgap : HasStaticFuncGapSubgaussian P ℱ gradf z xStar μ Δ σ)
    (hη : η ≤ 1 / (2 * L)) (t : ℕ) {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1) :
    let ρ := μ * η / (2 - μ * η)
    let β_t := noiseMartingaleBeta 6 σ μ Δ η ρ t (∫ ω', ‖x 0 ω' - xStar 0 ω'‖ ^ 2 ∂P)
    1 - δ ≤ P.real {ω |
      TauCeti.compositeObj (f ω t) r₀ (xhat t ω) - compMinVal (f ω t) r₀ ≤
        (1 - ρ) ^ t * (TauCeti.compositeObj (f ω t) r₀ (x 0 ω) - compMinVal (f ω t) r₀ +
          (μ / 4) * ‖x 0 ω - xStar t ω‖ ^ 2) +
        (η * (6 * σ) ^ 2 + 8 * Δ ^ 2 / (μ * η ^ 2) +
          5 * ρ * Real.sqrt (8 * β_t)) * Real.log (4 * Real.exp 1 / δ)} := by
  have hμ : 0 < μ := (hasStaticFuncGapSubgaussian_iff.1 hgap).1
  have hrun' : ∀ ω, IsAvgPSGRun (μ - 2 * 0) μ (fun _ ↦ r₀) (fun _ ↦ η)
      (fun t ↦ g t ω) (fun t ↦ x t ω) (fun t ↦ xhat t ω) := by
    simpa only [mul_zero, sub_zero] using hrun
  have hgap' : HasFuncGapSubgaussian P ℱ (fun ω k (_ : H) u ↦ gradf ω k u) z xStar
      (μ - 2 * 0) Δ σ := by
    simpa only [mul_zero, sub_zero] using hgap.toHasFuncGapSubgaussian
  have h := high_prob_func_gap_precise_six (f := fun ω k _ ↦ f ω k)
    (gradf := fun ω k _ ↦ gradf ω k) (γ := 0)
    (fun ω k _ ↦ hf ω k) hr le_rfl (half_pos hμ) (fun _ _ _ _ _ ↦ by simp)
    (fun k ω ↦ by rw [hxStar k ω, eqPoint_const_eq_compMinimizer])
    hrun' hx0_dom hsf hz_eq hgap' hη t hδ
  simpa only [mul_zero, sub_zero] using h

universe w x'

/-- **Theorem 7 (`thm:hpbound2`)**, precise version (`c ≥ 1`): there exists an absolute constant
`c ≥ 1` (`c = 6`) such that under `IsStochasticFramework` and `HasStaticFuncGapSubgaussian`,
the precise high-probability function-gap bound holds for averaged online PSG with constant step
size `η ≤ 1 / (2 * L)`. -/
theorem high_prob_func_gap_static_precise :
    ∃ c : ℝ, 1 ≤ c ∧
      ∀ {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
        [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
        {Ω : Type x'} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
        {ℱ : Filtration ℕ mΩ} {μ L Δ σ η : ℝ}
        {f : Ω → ℕ → H → ℝ} {gradf : Ω → ℕ → H → H} {r₀ : H → EReal}
        {g x xhat xStar z : ℕ → Ω → H},
        (∀ ω t, IsSmoothStronglyConvex μ L (f ω t) (gradf ω t)) →
        InGamma0 r₀ →
        (∀ t ω, xStar t ω = compMinimizer (f ω t) r₀) →
        (∀ ω, IsAvgPSGRun μ μ (fun _ ↦ r₀) (fun _ ↦ η)
          (fun t ↦ g t ω) (fun t ↦ x t ω) (fun t ↦ xhat t ω)) →
        (∀ ω, r₀ (x 0 ω) ≠ ⊤) →
        IsStochasticFramework P ℱ x xStar z →
        (∀ t ω, z t ω = gradf ω t (x t ω) - g t ω) →
        HasStaticFuncGapSubgaussian P ℱ gradf z xStar μ Δ σ →
        η ≤ 1 / (2 * L) →
        ∀ (t : ℕ) {δ : ℝ}, δ ∈ Set.Ioo 0 1 →
          let ρ := μ * η / (2 - μ * η)
          let β_t := noiseMartingaleBeta c σ μ Δ η ρ t (∫ ω', ‖x 0 ω' - xStar 0 ω'‖ ^ 2 ∂P)
          1 - δ ≤ P.real {ω |
            TauCeti.compositeObj (f ω t) r₀ (xhat t ω) - compMinVal (f ω t) r₀ ≤
              (1 - ρ) ^ t * (TauCeti.compositeObj (f ω t) r₀ (x 0 ω) - compMinVal (f ω t) r₀ +
                (μ / 4) * ‖x 0 ω - xStar t ω‖ ^ 2) +
              (η * (c * σ) ^ 2 + 8 * Δ ^ 2 / (μ * η ^ 2) +
                5 * ρ * Real.sqrt (8 * β_t)) * Real.log (4 * Real.exp 1 / δ)} := by
  refine ⟨6, by norm_num, ?_⟩
  intro H _ _ _ _ _ _ _ Ω mΩ P _ ℱ μ L Δ σ η f gradf r₀ g x xhat xStar z
    hf hr hxStar hrun hx0_dom hsf hz_eq hgap hη t δ hδ
  exact high_prob_func_gap_static_precise_six hf hr hxStar hrun hx0_dom hsf hz_eq hgap hη t
    ⟨hδ.1, hδ.2.le⟩

/-- Consolidated constant-step high-probability function-gap tracking bound for averaged online PSG
(`γ = 0`) with explicit absolute constant `c = 27552`. -/
theorem high_prob_func_gap_static_explicit {H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {μ L Δ σ η : ℝ}
    {f : Ω → ℕ → H → ℝ} {gradf : Ω → ℕ → H → H} {r₀ : H → EReal}
    {g x xhat xStar z : ℕ → Ω → H}
    (hf : ∀ ω t, IsSmoothStronglyConvex μ L (f ω t) (gradf ω t)) (hr : InGamma0 r₀)
    (hxStar : ∀ t ω, xStar t ω = compMinimizer (f ω t) r₀)
    (hrun : ∀ ω, IsAvgPSGRun μ μ (fun _ ↦ r₀) (fun _ ↦ η)
      (fun t ↦ g t ω) (fun t ↦ x t ω) (fun t ↦ xhat t ω))
    (hx0_dom : ∀ ω, r₀ (x 0 ω) ≠ ⊤) (hsf : IsStochasticFramework P ℱ x xStar z)
    (hz_eq : ∀ t ω, z t ω = gradf ω t (x t ω) - g t ω)
    (hgap : HasStaticFuncGapSubgaussian P ℱ gradf z xStar μ Δ σ)
    (hη : η ≤ 1 / (2 * L)) (t : ℕ) {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1) :
    1 - δ ≤ P.real {ω |
      TauCeti.compositeObj (f ω t) r₀ (xhat t ω) - compMinVal (f ω t) r₀ ≤
        27552 * ((1 - μ * η / 2) ^ t *
          (TauCeti.compositeObj (f ω 0) r₀ (x 0 ω) - compMinVal (f ω 0) r₀) +
          η * σ ^ 2 + Δ ^ 2 / (μ * η ^ 2)) * Real.log (Real.exp 1 / δ)} := by
  have hμ : 0 < μ := (hasStaticFuncGapSubgaussian_iff.1 hgap).1
  have hrun' : ∀ ω, IsAvgPSGRun (μ - 2 * 0) μ (fun _ ↦ r₀) (fun _ ↦ η)
      (fun t ↦ g t ω) (fun t ↦ x t ω) (fun t ↦ xhat t ω) := by
    simpa only [mul_zero, sub_zero] using hrun
  have hgap' : HasFuncGapSubgaussian P ℱ (fun ω k (_ : H) u ↦ gradf ω k u) z xStar
      (μ - 2 * 0) Δ σ := by
    simpa only [mul_zero, sub_zero] using hgap.toHasFuncGapSubgaussian
  have h := high_prob_func_gap_dec_explicit (f := fun ω k _ ↦ f ω k)
    (gradf := fun ω k _ ↦ gradf ω k) (γ := 0)
    (fun ω k _ ↦ hf ω k) hr le_rfl (half_pos hμ) (fun _ _ _ _ _ ↦ by simp)
    (fun k ω ↦ by rw [hxStar k ω, eqPoint_const_eq_compMinimizer])
    hrun' hx0_dom hsf hz_eq hgap' hη t hδ
  simpa only [mul_zero, sub_zero] using h

/-- **Theorem 7 (Function gap with high probability, `thm:hpbound2`)**: there exists an absolute
constant `c > 0` (`c = 27552`) independent of all spaces, measures, and problem parameters such
that under `IsStochasticFramework` and `HasStaticFuncGapSubgaussian`, for constant step size
`η ≤ 1 / (2 * L)`, `t : ℕ`, and `δ ∈ (0, 1)`,
`φ_t(xhat_t) - φ_t⋆ ≤ c * ((1 - μ * η / 2)^t * (φ_0(x_0) - φ_0⋆) + η * σ^2 + Δ^2 / (μ * η^2))
* log (e / δ)` holds with probability at least `1 - δ`. -/
theorem high_prob_func_gap_static :
    ∃ c : ℝ, 0 < c ∧
      ∀ {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
        [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
        {Ω : Type x'} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
        {ℱ : Filtration ℕ mΩ} {μ L Δ σ η : ℝ}
        {f : Ω → ℕ → H → ℝ} {gradf : Ω → ℕ → H → H} {r₀ : H → EReal}
        {g x xhat xStar z : ℕ → Ω → H},
        (∀ ω t, IsSmoothStronglyConvex μ L (f ω t) (gradf ω t)) →
        InGamma0 r₀ →
        (∀ t ω, xStar t ω = compMinimizer (f ω t) r₀) →
        (∀ ω, IsAvgPSGRun μ μ (fun _ ↦ r₀) (fun _ ↦ η)
          (fun t ↦ g t ω) (fun t ↦ x t ω) (fun t ↦ xhat t ω)) →
        (∀ ω, r₀ (x 0 ω) ≠ ⊤) →
        IsStochasticFramework P ℱ x xStar z →
        (∀ t ω, z t ω = gradf ω t (x t ω) - g t ω) →
        HasStaticFuncGapSubgaussian P ℱ gradf z xStar μ Δ σ →
        η ≤ 1 / (2 * L) →
        ∀ (t : ℕ) {δ : ℝ}, δ ∈ Set.Ioo 0 1 →
          1 - δ ≤ P.real {ω |
            TauCeti.compositeObj (f ω t) r₀ (xhat t ω) - compMinVal (f ω t) r₀ ≤
              c * ((1 - μ * η / 2) ^ t *
                (TauCeti.compositeObj (f ω 0) r₀ (x 0 ω) - compMinVal (f ω 0) r₀) +
                η * σ ^ 2 + Δ ^ 2 / (μ * η ^ 2)) * Real.log (Real.exp 1 / δ)} := by
  refine ⟨27552, by norm_num, ?_⟩
  intro H _ _ _ _ _ _ _ Ω mΩ P _ ℱ μ L Δ σ η f gradf r₀ g x xhat xStar z
    hf hr hxStar hrun hx0_dom hsf hz_eq hgap hη t δ hδ
  exact high_prob_func_gap_static_explicit hf hr hxStar hrun hx0_dom hsf hz_eq hgap hη t
    ⟨hδ.1, hδ.2.le⟩

/-- **High-probability time-to-track for averaged online PSG in the low drift-to-noise regime**:
decision-independent (`γ = 0`) specialization of `time_to_track_gap_hp2` under
`HasStaticFuncGapSubgaussian`. -/
theorem time_to_track_gap_hp_static {H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {μ L Δ σ D δ : ℝ}
    {f : Ω → ℕ → H → ℝ} {gradf : Ω → ℕ → H → H} {r₀ : H → EReal}
    {gEpoch xEpoch xhatEpoch : ℕ → ℕ → Ω → H} {X xStar z : ℕ → Ω → H}
    (hf : ∀ ω t, IsSmoothStronglyConvex μ L (f ω t) (gradf ω t)) (hr : InGamma0 r₀)
    (hxStar : ∀ t ω, xStar t ω = compMinimizer (f ω t) r₀) (hx0_dom : ∀ ω, r₀ (X 0 ω) ≠ ⊤)
    (hlow : IsLowDriftToNoiseGap μ L Δ σ) (hD_pos : 0 < D)
    (hD0 : ∀ ω, TauCeti.compositeObj (f ω 0) r₀ (X 0 ω) - compMinVal (f ω 0) r₀ ≤ D)
    (hδ : δ ∈ Set.Ioo 0 1)
    (hrun : ∀ ω, IsEpochAvgPSGRunGapHP 27552 μ μ L Δ σ D δ r₀
      (fun k s ↦ gEpoch k s ω) (fun k s ↦ xEpoch k s ω)
      (fun k s ↦ xhatEpoch k s ω) (fun k ↦ X k ω))
    (hx_meas : ∀ k < epochCountGap μ L Δ σ,
      ∀ s ≤ epochLenGapHP 27552 μ L Δ σ D δ k,
      StronglyMeasurable[ℱ (epochStartGapHP 27552 μ L Δ σ D δ k + s)] (xEpoch k s))
    (hxStar_meas : ∀ t, StronglyMeasurable[ℱ t] (xStar t))
    (hz_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (z t))
    (hz_eq : ∀ k < epochCountGap μ L Δ σ,
      ∀ s < epochLenGapHP 27552 μ L Δ σ D δ k, ∀ ω,
      z (epochStartGapHP 27552 μ L Δ σ D δ k + s) ω =
        gradf ω (epochStartGapHP 27552 μ L Δ σ D δ k + s) (xEpoch k s ω) - gEpoch k s ω)
    (hgap : HasStaticFuncGapSubgaussian P ℱ gradf z xStar μ Δ σ) :
    let G_low := μ * (Δ * σ ^ 2 / μ ^ 2) ^ ((2 : ℝ) / 3)
    let K := epochCountGap μ L Δ σ
    let T := totalHorizonGapHP 27552 μ L Δ σ D δ
    (T : ℝ) ≤ 217 * ((L / μ) * max (Real.log (L * D / σ ^ 2)) 0 +
        (σ ^ 2 / (μ * G_low)) * max 1 (Real.log (Real.log (Real.exp 1 / δ)))) ∧
      ((L / μ) * max (Real.log (L * D / σ ^ 2)) 0 +
          (σ ^ 2 / (μ * G_low)) * max 1 (Real.log (Real.log (Real.exp 1 / δ))) ≤
        (L / μ) * max (Real.log (D / G_low)) 0 +
          (σ ^ 2 / (μ * G_low)) * max 1 (Real.log (Real.log (Real.exp 1 / δ)))) ∧
      1 - (K : ℝ) * δ ≤ P.real {ω |
        TauCeti.compositeObj (f ω T) r₀ (X K ω) - compMinVal (f ω T) r₀ ≤
          82656 * (1 / 2 + (27 / 4 : ℝ) ^ ((1 : ℝ) / 3)) * G_low *
            Real.log (Real.exp 1 / δ)} := by
  have hμ : 0 < μ := (hasStaticFuncGapSubgaussian_iff.1 hgap).1
  have hμ0 : μ - 2 * 0 = μ := by ring
  have hgap' : HasFuncGapSubgaussian P ℱ (fun ω k (_ : H) u ↦ gradf ω k u) z xStar
      (μ - 2 * 0) Δ σ := by
    rw [hμ0]; exact hgap.toHasFuncGapSubgaussian
  have hrun' : ∀ ω, IsEpochAvgPSGRunGapHP 27552 (μ - 2 * 0) μ L Δ σ D δ r₀
      (fun k s ↦ gEpoch k s ω) (fun k s ↦ xEpoch k s ω)
      (fun k s ↦ xhatEpoch k s ω) (fun k ↦ X k ω) := by
    rw [hμ0]; exact hrun
  have h := time_to_track_gap_hp2 (f := fun ω t _ ↦ f ω t) (gradf := fun ω t _ ↦ gradf ω t)
    (γ := 0) (fun ω t _ ↦ hf ω t) hr le_rfl (half_pos hμ) (fun _ _ _ _ _ ↦ by simp)
    (fun t ω ↦ by rw [hxStar t ω, eqPoint_const_eq_compMinimizer]) hx0_dom
    (by rwa [hμ0]) hD_pos hD0 hδ hrun' (by rw [hμ0]; exact hx_meas) hxStar_meas hz_meas
    (by rw [hμ0]; exact hz_eq) hgap'
  simpa only [mul_zero, sub_zero] using h

/-- **Theorem 8 (Time to track with high probability, `thm:gap_schedulhp2`)**: decision-independent
(`γ = 0`) specialization of `gap_schedule_high_prob_dec` under `HasStaticFuncGapSubgaussian`. -/
theorem gap_schedule_high_prob_static {μ L Δ σ : ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hμL : μ ≤ L) (hΔ : 0 < Δ) (hσ : 0 < σ)
    (hlow : IsLowDriftToNoiseGap μ L Δ σ) (D₀ : ℝ) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    let G_asymp := asympGapError μ L Δ σ
    ∃ (K : ℕ) (ηEp : ℕ → ℝ) (TEp : ℕ → ℕ),
      1 ≤ K ∧ (K : ℝ) ≤ 3 * Real.logb 2 ((1 / L) * (σ ^ 2 * μ / Δ ^ 2) ^ ((1 : ℝ) / 3)) ∧
      (∀ k, 0 < ηEp k ∧ ηEp k ≤ 1 / (2 * L)) ∧
      ((restartedEpochStart TEp K : ℝ) ≤ 434 * ((L / μ) * max (Real.log (D₀ / G_asymp)) 0 +
        (σ ^ 2 / (μ * G_asymp)) * max 1 (Real.log (Real.log (Real.exp 1 / δ))))) ∧
      ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
        [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
        {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
        {ℱ : Filtration ℕ mΩ}
        {f : Ω → ℕ → H → ℝ} {gradf : Ω → ℕ → H → H} {r₀ : H → EReal}
        {gEpoch xEpoch xhatEpoch : ℕ → ℕ → Ω → H} {X xStar z : ℕ → Ω → H},
        (∀ ω t, IsSmoothStronglyConvex μ L (f ω t) (gradf ω t)) →
        InGamma0 r₀ →
        (∀ t ω, xStar t ω = compMinimizer (f ω t) r₀) →
        (∀ ω, r₀ (X 0 ω) ≠ ⊤) →
        (∀ ω, TauCeti.compositeObj (f ω 0) r₀ (X 0 ω) - compMinVal (f ω 0) r₀ ≤ D₀) →
        (∀ ω, IsRestartedAvgPSGRun μ μ K ηEp TEp r₀
          (fun k s ↦ gEpoch k s ω) (fun k s ↦ xEpoch k s ω)
          (fun k s ↦ xhatEpoch k s ω) (fun k ↦ X k ω)) →
        (∀ k < K, ∀ s ≤ TEp k,
          StronglyMeasurable[ℱ (restartedEpochStart TEp k + s)] (xEpoch k s)) →
        (∀ t, StronglyMeasurable[ℱ t] (xStar t)) →
        (∀ t, StronglyMeasurable[ℱ (t + 1)] (z t)) →
        (∀ k < K, ∀ s < TEp k, ∀ ω,
          z (restartedEpochStart TEp k + s) ω =
            gradf ω (restartedEpochStart TEp k + s) (xEpoch k s ω) - gEpoch k s ω) →
        HasStaticFuncGapSubgaussian P ℱ gradf z xStar μ Δ σ →
        1 - (K : ℝ) * δ ≤ P.real {ω |
          TauCeti.compositeObj (f ω (restartedEpochStart TEp K)) r₀ (X K ω) -
            compMinVal (f ω (restartedEpochStart TEp K)) r₀ ≤
          82656 * (1 / 2 + (27 / 4 : ℝ) ^ ((1 : ℝ) / 3)) * G_asymp *
            Real.log (Real.exp 1 / δ)} := by
  intro G_asymp
  obtain ⟨K, ηEp, TEp, hK1, hK_le, hη, hT, htrack⟩ := gap_schedule_high_prob_dec (γ := 0) le_rfl
    (half_pos hμ) hL (by simpa only [mul_zero, sub_zero] using hμL) hΔ hσ
    (by simpa only [mul_zero, sub_zero] using hlow) D₀ hδ
  simp only [mul_zero, sub_zero] at hK_le hT htrack
  refine ⟨K, ηEp, TEp, hK1, hK_le, hη, hT, ?_⟩
  intro H _ _ _ _ _ _ _ Ω mΩ P _ ℱ f gradf r₀ gEpoch xEpoch xhatEpoch X xStar z
    hf hr hxStar hx0_dom hD0_pt hrun hx_meas hxStar_meas hz_meas hz_eq hgap
  exact htrack (f := fun ω t _ ↦ f ω t) (gradf := fun ω t _ ↦ gradf ω t)
    (fun ω t _ ↦ hf ω t) hr (fun _ _ _ _ _ ↦ by simp)
    (fun t ω ↦ by rw [hxStar t ω, eqPoint_const_eq_compMinimizer])
    hx0_dom hD0_pt hrun hx_meas hxStar_meas hz_meas hz_eq hgap.toHasFuncGapSubgaussian

/-- Constant-initialization corollary of `gap_schedule_high_prob_static` featuring the literal
`(φ_0(X_0) - φ_0⋆) / G_asymp` ratio inside `Real.log` for every `ω : Ω`. -/
theorem gap_schedule_high_prob_static_of_const_init {μ L Δ σ D₀ : ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hμL : μ ≤ L) (hΔ : 0 < Δ) (hσ : 0 < σ)
    (hlow : IsLowDriftToNoiseGap μ L Δ σ) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    let G_asymp := asympGapError μ L Δ σ
    ∃ (K : ℕ) (ηEp : ℕ → ℝ) (TEp : ℕ → ℕ),
      1 ≤ K ∧ (K : ℝ) ≤ 3 * Real.logb 2 ((1 / L) * (σ ^ 2 * μ / Δ ^ 2) ^ ((1 : ℝ) / 3)) ∧
      (∀ k, 0 < ηEp k ∧ ηEp k ≤ 1 / (2 * L)) ∧
      ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
        [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
        {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
        {ℱ : Filtration ℕ mΩ}
        {f : Ω → ℕ → H → ℝ} {gradf : Ω → ℕ → H → H} {r₀ : H → EReal}
        {gEpoch xEpoch xhatEpoch : ℕ → ℕ → Ω → H} {X xStar z : ℕ → Ω → H},
        (∀ ω t, IsSmoothStronglyConvex μ L (f ω t) (gradf ω t)) →
        InGamma0 r₀ →
        (∀ t ω, xStar t ω = compMinimizer (f ω t) r₀) →
        (∀ ω, r₀ (X 0 ω) ≠ ⊤) →
        (∀ ω, TauCeti.compositeObj (f ω 0) r₀ (X 0 ω) - compMinVal (f ω 0) r₀ = D₀) →
        (∀ ω, IsRestartedAvgPSGRun μ μ K ηEp TEp r₀
          (fun k s ↦ gEpoch k s ω) (fun k s ↦ xEpoch k s ω)
          (fun k s ↦ xhatEpoch k s ω) (fun k ↦ X k ω)) →
        (∀ k < K, ∀ s ≤ TEp k,
          StronglyMeasurable[ℱ (restartedEpochStart TEp k + s)] (xEpoch k s)) →
        (∀ t, StronglyMeasurable[ℱ t] (xStar t)) →
        (∀ t, StronglyMeasurable[ℱ (t + 1)] (z t)) →
        (∀ k < K, ∀ s < TEp k, ∀ ω,
          z (restartedEpochStart TEp k + s) ω =
            gradf ω (restartedEpochStart TEp k + s) (xEpoch k s ω) - gEpoch k s ω) →
        HasStaticFuncGapSubgaussian P ℱ gradf z xStar μ Δ σ →
        (∀ ω, (restartedEpochStart TEp K : ℝ) ≤ 434 * ((L / μ) * max (Real.log
            ((TauCeti.compositeObj (f ω 0) r₀ (X 0 ω) - compMinVal (f ω 0) r₀) / G_asymp)) 0 +
          (σ ^ 2 / (μ * G_asymp)) * max 1 (Real.log (Real.log (Real.exp 1 / δ))))) ∧
        1 - (K : ℝ) * δ ≤ P.real {ω |
          TauCeti.compositeObj (f ω (restartedEpochStart TEp K)) r₀ (X K ω) -
            compMinVal (f ω (restartedEpochStart TEp K)) r₀ ≤
          82656 * (1 / 2 + (27 / 4 : ℝ) ^ ((1 : ℝ) / 3)) * G_asymp *
            Real.log (Real.exp 1 / δ)} := by
  intro G_asymp
  obtain ⟨K, ηEp, TEp, hK1, hK_le, hη, hT, hrun_all⟩ :=
    gap_schedule_high_prob_static hμ hL hμL hΔ hσ hlow D₀ hδ
  refine ⟨K, ηEp, TEp, hK1, hK_le, hη, ?_⟩
  intro H _ _ _ _ _ _ _ Ω mΩ P _ ℱ f gradf r₀ gEpoch xEpoch xhatEpoch X xStar z
    hf hr hxStar hx0_dom hD0_eq hrun hx_meas hxStar_meas hz_meas hz_eq hgap
  refine ⟨fun ω ↦ ?_, hrun_all hf hr hxStar hx0_dom (fun ω ↦ (hD0_eq ω).le)
    hrun hx_meas hxStar_meas hz_meas hz_eq hgap⟩
  simpa only [hD0_eq ω] using hT

end OnlineHighProbGap

/-! ### End-to-End Instantiation of All Eight Main Theorems on the 2D Witness -/

section EndToEndJointInstantiation

/-- **End-to-end joint instantiation**: on the single non-degenerate decision-dependent stochastic
system constructed in `exists_nondegenerate_joint_model_schedules` (`EuclideanSpace ℝ (Fin 2)`,
`0 < γ < μ / 2`, unit Rademacher noise `‖z_t‖ = 1`, positive equilibrium drift
`‖xBar_t - xBar_{t+1}‖ = 1 / 100`, initial squared error `1`, and initial gap `2`), all eight main
decision-dependent theorems (`expected_distance`, `dist_schedule_exp_dec`,
`expected_func_gap_dec`, `gap_schedule_exp_dec`, `high_prob_dist_tracking`,
`dist_schedule_high_prob_dec`, `high_prob_func_gap_dec`, `gap_schedule_high_prob_dec`) hold
simultaneously with non-trivial conclusions. -/
theorem joint_model_instantiates_all_main_theorems :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ mΩ)
      (f : Ω → ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradf : Ω → ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2))
      (r₀ : EuclideanSpace ℝ (Fin 2) → EReal)
      (x₀ : Ω → EuclideanSpace ℝ (Fin 2)) (xBar z : ℕ → Ω → EuclideanSpace ℝ (Fin 2))
      (μ L γ ΔBar σ : ℝ),
      0 < γ ∧ γ < μ / 2 ∧ 0 < μ ∧ μ ≤ L ∧ 0 < ΔBar ∧ 0 < σ ∧
      (∀ t ω, ‖z t ω‖ = 1) ∧
      (∀ t ω, ‖xBar t ω - xBar (t + 1) ω‖ = 1 / 100) ∧
      (∀ ω, ‖x₀ ω - xBar 0 ω‖ ^ 2 = 1) ∧
      (∀ ω, TauCeti.compositeObj (f ω 0 (xBar 0 ω)) r₀ (x₀ ω) -
        compMinVal (f ω 0 (xBar 0 ω)) r₀ = 2) ∧
      InGamma0 r₀ ∧
      (∀ ω t y, IsSmoothStronglyConvex μ L (f ω t y) (gradf ω t y)) ∧
      (∀ ω t x' y u, ‖gradf ω t x' u - gradf ω t y u‖ ≤ γ * ‖x' - y‖) ∧
      (∀ t ω, xBar t ω = eqPoint (f ω t) r₀) ∧
      HasSubgaussianDriftNoise P ℱ xBar z ΔBar σ ∧
      HasFuncGapSubgaussian P ℱ gradf z xBar (μ - 2 * γ) ΔBar σ ∧
      -- Constant-step distance expectation (`thm:exp_dist_dec`) & high probability (`HPtrackdec`)
      (∃ (x g : ℕ → Ω → EuclideanSpace ℝ (Fin 2)) (cDist : ℝ), 0 < cDist ∧
        (∀ ω, IsPSGRun (fun _ ↦ r₀) (fun _ ↦ 1 / (2 * L)) (fun t ↦ g t ω) (fun t ↦ x t ω)) ∧
        IsStochasticFramework P ℱ x xBar z ∧
        (∀ t ω, z t ω = gradf ω t (x t ω) (x t ω) - g t ω) ∧
        ∀ t,
        ∫ ω, ‖x t ω - xBar t ω‖ ^ 2 ∂P ≤
          (1 - (μ - γ) * (1 / (2 * L))) ^ t * ∫ ω, ‖x 0 ω - xBar 0 ω‖ ^ 2 ∂P +
            2 * ((1 / (2 * L)) * σ ^ 2 / (μ - γ) +
              (ΔBar / ((μ - γ) * (1 / (2 * L)))) ^ 2) ∧
        ∀ {δ : ℝ}, δ ∈ Set.Ioo 0 1 →
          1 - δ ≤ P.real {ω | ‖x t ω - xBar t ω‖ ^ 2 ≤
            (1 - (μ - γ) * (1 / (2 * L)) / 2) ^ t * ‖x 0 ω - xBar 0 ω‖ ^ 2 +
              cDist * ((1 / (2 * L)) * σ ^ 2 / (μ - γ) +
                (ΔBar / ((μ - γ) * (1 / (2 * L)))) ^ 2) * Real.log (Real.exp 1 / δ)}) ∧
      -- Step-decay distance expectation (`thm:dist_schedul_dist`) & high probability
      -- (`thm:dist_schedul2_dec`)
      (∃ (ηE : ℕ → ℝ) (TE : ℕ) (xE : ℕ → Ω → EuclideanSpace ℝ (Fin 2)),
        (∀ t, 0 < ηE t ∧ ηE t ≤ 1 / (2 * L)) ∧
        (TE : ℝ) ≤ 66 * ((L / (μ - γ)) * max (Real.log (1 / asympDistError (μ - γ) L ΔBar σ)) 0 +
          σ ^ 2 / ((μ - γ) ^ 2 * asympDistError (μ - γ) L ΔBar σ)) ∧
        ∫ ω, ‖xE TE ω - xBar TE ω‖ ^ 2 ∂P ≤
          2 * (1 + (54 : ℝ) ^ ((1 : ℝ) / 3)) * asympDistError (μ - γ) L ΔBar σ) ∧
      (∃ (ηHP : ℕ → ℝ) (THP : ℕ) (xHP : ℕ → Ω → EuclideanSpace ℝ (Fin 2)),
        (∀ t, 0 < ηHP t ∧ ηHP t ≤ 1 / (2 * L)) ∧
        (∀ ω, (THP : ℝ) ≤
          98 * ((L / (μ - γ)) *
              max (Real.log (‖x₀ ω - xBar 0 ω‖ ^ 2 / asympDistError (μ - γ) L ΔBar σ)) 0 +
            σ ^ 2 / ((μ - γ) ^ 2 * asympDistError (μ - γ) L ΔBar σ))) ∧
        ∀ {δ : ℝ}, δ ∈ Set.Ioo 0 1 →
          1 - δ ≤ P.real {ω | ‖xHP THP ω - xBar THP ω‖ ^ 2 ≤
            432 * (1 + (54 : ℝ) ^ ((1 : ℝ) / 3)) * asympDistError (μ - γ) L ΔBar σ *
              Real.log (Real.exp 1 / δ)}) ∧
      -- Constant-step function-gap expectation (`thm:exp_gap_dec`) & high probability
      -- (`thm:hpbound2dec`)
      (∃ (xA xhatA : ℕ → Ω → EuclideanSpace ℝ (Fin 2)) (cGap : ℝ), 0 < cGap ∧ ∀ t,
        ∫ ω, (TauCeti.compositeObj (f ω t (xBar t ω)) r₀ (xhatA t ω) -
            compMinVal (f ω t (xBar t ω)) r₀) ∂P ≤
          3 * (1 - (μ - 2 * γ) * (1 / (2 * L)) / 2) ^ t *
            ∫ ω, (TauCeti.compositeObj (f ω 0 (xBar 0 ω)) r₀ (xA 0 ω) -
              compMinVal (f ω 0 (xBar 0 ω)) r₀) ∂P +
            (1 / (2 * L)) * σ ^ 2 + 88 * ΔBar ^ 2 / ((μ - 2 * γ) * (1 / (2 * L)) ^ 2) ∧
        ∀ {δ : ℝ}, δ ∈ Set.Ioo 0 1 →
          1 - δ ≤ P.real {ω |
            TauCeti.compositeObj (f ω t (xBar t ω)) r₀ (xhatA t ω) -
                compMinVal (f ω t (xBar t ω)) r₀ ≤
              cGap * ((1 - (μ - 2 * γ) * (1 / (2 * L)) / 2) ^ t *
                (TauCeti.compositeObj (f ω 0 (xBar 0 ω)) r₀ (xA 0 ω) -
                  compMinVal (f ω 0 (xBar 0 ω)) r₀) +
                (1 / (2 * L)) * σ ^ 2 + ΔBar ^ 2 / ((μ - 2 * γ) * (1 / (2 * L)) ^ 2)) *
                Real.log (Real.exp 1 / δ)}) ∧
      -- Restarted averaged expectation (`thm:gap_schedul_dec`) & high probability
      -- (`thm:gap_schedulhp2dec`)
      (∃ (KE : ℕ) (TEpE : ℕ → ℕ) (XE : ℕ → Ω → EuclideanSpace ℝ (Fin 2)),
        1 ≤ KE ∧
        ((restartedEpochStart TEpE KE : ℝ) ≤
          98 * ((L / (μ - 2 * γ)) * max (Real.log (2 / asympGapError (μ - 2 * γ) L ΔBar σ)) 0 +
            σ ^ 2 / ((μ - 2 * γ) * asympGapError (μ - 2 * γ) L ΔBar σ))) ∧
        ∫ ω, (TauCeti.compositeObj (f ω (restartedEpochStart TEpE KE)
            (xBar (restartedEpochStart TEpE KE) ω)) r₀ (XE KE ω) -
          compMinVal (f ω (restartedEpochStart TEpE KE)
            (xBar (restartedEpochStart TEpE KE) ω)) r₀) ∂P ≤
          91 * asympGapError (μ - 2 * γ) L ΔBar σ) ∧
      (∀ {δ : ℝ}, δ ∈ Set.Ioo 0 1 →
        ∃ (KHP : ℕ) (TEpHP : ℕ → ℕ) (XHP : ℕ → Ω → EuclideanSpace ℝ (Fin 2)),
          1 ≤ KHP ∧
          (KHP : ℝ) ≤ 3 * Real.logb 2 ((1 / L) * (σ ^ 2 * (μ - 2 * γ) / ΔBar ^ 2) ^ ((1 : ℝ) / 3)) ∧
          ((restartedEpochStart TEpHP KHP : ℝ) ≤
            434 * ((L / (μ - 2 * γ)) *
                max (Real.log (2 / asympGapError (μ - 2 * γ) L ΔBar σ)) 0 +
              (σ ^ 2 / ((μ - 2 * γ) * asympGapError (μ - 2 * γ) L ΔBar σ)) *
                max 1 (Real.log (Real.log (Real.exp 1 / δ))))) ∧
          1 - (KHP : ℝ) * δ ≤ P.real {ω |
            TauCeti.compositeObj (f ω (restartedEpochStart TEpHP KHP)
                (xBar (restartedEpochStart TEpHP KHP) ω)) r₀ (XHP KHP ω) -
              compMinVal (f ω (restartedEpochStart TEpHP KHP)
                (xBar (restartedEpochStart TEpHP KHP) ω)) r₀ ≤
            82656 * (1 / 2 + (27 / 4 : ℝ) ^ ((1 : ℝ) / 3)) *
              asympGapError (μ - 2 * γ) L ΔBar σ * Real.log (Real.exp 1 / δ)}) := by
  obtain ⟨Ω, mΩ, P, _, ℱ, f, gradf, r₀, x₀, xBar, z, μ, L, γ, ΔBar, σ,
    hγ0, hγ_half, hμ0, hμL, hΔ0, hσ0, hz_norm, hxBar_drift, hℱ0, hx₀_sm, hxBar0_sm, hx₀_dom,
    hx₀_dist, hx₀_gap, hr₀, hf, hγlip, hxBar_eq, hxBar_sm, hmom, hsubg, hfg_mom, hfg_subg,
    hlow_dist, hlow_gap, h_psg, h_avg, h_rest⟩ := exists_nondegenerate_joint_model_schedules
  have hγ_nn : 0 ≤ γ := hγ0.le
  have hγ_lt : γ < μ := by linarith
  have hL0 : 0 < L := lt_of_lt_of_le hμ0 hμL
  have hμBar_le : μ - γ ≤ L := by linarith
  have hμHat_le : μ - 2 * γ ≤ L := by linarith
  have hηc_pos : 0 < 1 / (2 * L) := by positivity
  obtain ⟨xC, gC, xhatC, hxC0, hCavg, hCsf, hCz_eq, hCInt0, hCMeas0, hCMeashat⟩ :=
    h_avg (1 / (2 * L)) hηc_pos
  have hxC0_dom : ∀ ω, r₀ (xC 0 ω) ≠ ⊤ := fun ω ↦ by rw [hxC0 ω]; exact hx₀_dom ω
  obtain ⟨cD, hcD_pos, hD_hp⟩ := high_prob_dist_tracking
  obtain ⟨cG, hcG_pos, hG_hp⟩ := high_prob_func_gap_dec
  obtain ⟨ηE, TE, hηE_bd, hTE_bd, hE_track⟩ :=
    dist_schedule_exp_dec hγ_nn hγ_lt hL0 hμBar_le hΔ0 hσ0 1
  obtain ⟨xE, gE, hxE0, hErun, hEsf, hEz_eq⟩ := h_psg ηE fun t ↦ (hηE_bd t).1
  obtain ⟨ηHP, THP, hηHP_bd, hTHP_bd, hHP_track⟩ :=
    dist_schedule_high_prob_dec (P := P) hf (fun _ ↦ hr₀) hγ_nn hγ_lt hγlip hxBar_eq hℱ0
      hx₀_sm hxBar0_sm hΔ0 hσ0 hlow_dist
  obtain ⟨xHP, gHP, hxHP0, hHPrun, hHPsf, hHPz_eq⟩ := h_psg ηHP fun t ↦ (hηHP_bd t).1
  obtain ⟨KE, ηEpE, TEpE, hKE1, hηEpE_bd, hTEpE_bd, hEG_track⟩ :=
    gap_schedule_exp_dec hγ_nn hγ_half hL0 hμHat_le hΔ0 hσ0 2
  obtain ⟨gEpE, xEpE, xhatEpE, XE, hXE0, hEre, hxEpE_sm, hzEpE_eq, hEmc, hEmp⟩ :=
    h_rest KE ηEpE TEpE fun k ↦ (hηEpE_bd k).1
  refine ⟨Ω, mΩ, P, inferInstance, ℱ, f, gradf, r₀, x₀, xBar, z, μ, L, γ, ΔBar, σ,
    hγ0, hγ_half, hμ0, hμL, hΔ0, hσ0, hz_norm, hxBar_drift, hx₀_dist, hx₀_gap,
    hr₀, hf, hγlip, hxBar_eq, hsubg, hfg_subg, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨xC, gC, cD, hcD_pos, fun ω ↦ (hCavg ω).isPSGRun, hCsf, hCz_eq, fun t ↦ ⟨?_,
      fun {δ} hδ ↦ ?_⟩⟩
    · exact expected_distance hf (fun _ ↦ hr₀) hγ_nn hγ_lt hγlip hxBar_eq
        (fun ω ↦ (hCavg ω).isPSGRun) hCsf hCz_eq hmom hηc_pos le_rfl t
    · exact hD_hp hf (fun _ ↦ hr₀) hγ_nn hγ_lt hγlip hxBar_eq
        (fun ω ↦ (hCavg ω).isPSGRun) hCsf hCz_eq hsubg le_rfl t hδ
  · refine ⟨ηE, TE, xE, hηE_bd, hTE_bd, ?_⟩
    exact hE_track hf (fun _ ↦ hr₀) hγlip hxBar_eq hEsf hEz_eq hmom hErun
      fun ω ↦ by rw [hxE0 ω, hx₀_dist ω]
  · refine ⟨ηHP, THP, xHP, hηHP_bd, hTHP_bd, fun {δ} hδ ↦ ?_⟩
    exact hHP_track hxHP0 hHPrun hHPsf hHPz_eq hsubg hδ
  · refine ⟨xC, xhatC, cG, hcG_pos, fun t ↦ ⟨?_, fun {δ} hδ ↦ ?_⟩⟩
    · exact expected_func_gap_dec hf hr₀ hγ_nn hγ_half hγlip hxBar_eq hCavg hxC0_dom hCsf
        hCz_eq hfg_mom hηc_pos le_rfl hCInt0 hCMeas0 hCMeashat t
    · exact hG_hp hf hr₀ hγ_nn hγ_half hγlip hxBar_eq hCavg hxC0_dom hCsf hCz_eq hfg_subg
        le_rfl t hδ
  · refine ⟨KE, TEpE, XE, hKE1, hTEpE_bd, ?_⟩
    simp only [← restartedEpochStart_def] at hxEpE_sm hzEpE_eq hEmc hEmp
    exact hEG_track hf hr₀ hγlip hxBar_eq
      (fun ω ↦ by rw [hXE0 ω]; exact hx₀_dom ω)
      (fun ω ↦ by rw [hXE0 ω, hx₀_gap ω])
      (fun ω ↦ isRestartedAvgPSGRun_iff.2 (hEre ω))
      hℱ0 (fun k hk s hs ↦ by convert hxEpE_sm k hk s hs; exact restartedEpochStart_def _ _)
      (fun t ↦ by convert hxBar_sm t)
      hCsf.isMartingaleDifference hzEpE_eq hfg_mom hEmc hEmp
  · intro δ hδ
    obtain ⟨KHP, ηEpHP, TEpHP, hK1, hK_le, hηEpHP_bd, hTHP_gap_bd, hG_hp_track⟩ :=
      gap_schedule_high_prob_dec hγ_nn hγ_half hL0 hμHat_le hΔ0 hσ0 hlow_gap 2 hδ
    obtain ⟨gEpHP, xEpHP, xhatEpHP, XHP, hXHP0, hHPre, hxEpHP_sm, hzEpHP_eq, _, _⟩ :=
      h_rest KHP ηEpHP TEpHP fun k ↦ (hηEpHP_bd k).1
    refine ⟨KHP, TEpHP, XHP, hK1, hK_le, hTHP_gap_bd, ?_⟩
    simp only [← restartedEpochStart_def] at hxEpHP_sm hzEpHP_eq
    exact hG_hp_track hf hr₀ hγlip hxBar_eq
      (fun ω ↦ by rw [hXHP0 ω]; exact hx₀_dom ω)
      (fun ω ↦ by rw [hXHP0 ω, hx₀_gap ω])
      (fun ω ↦ isRestartedAvgPSGRun_iff.2 (hHPre ω))
      (fun k hk s hs ↦ by convert hxEpHP_sm k hk s hs; exact restartedEpochStart_def _ _)
      (fun t ↦ by convert hxBar_sm t)
      hCsf.isMartingaleDifference.stronglyMeasurable_succ hzEpHP_eq hfg_subg

end EndToEndJointInstantiation

end Papers.arxiv_2108_07356

end
