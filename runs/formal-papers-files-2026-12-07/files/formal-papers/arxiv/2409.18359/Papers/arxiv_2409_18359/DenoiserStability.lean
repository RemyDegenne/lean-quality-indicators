module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Molinaro, Samuel Lanthaler, Bogdan
   Raonić, Tobias Rohner, Victor Armegioiu, Stephan Simonis, Dana Grund, Yannick Ramic, Zhong Yi
   Wan, Fei Sha, Siddhartha Mishra, Leonardo Zepeda-Núñez, "Generative AI for fast and accurate
   statistical computation of fluids", arXiv:2409.18359 (v1), https://arxiv.org/abs/2409.18359.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.Kirszbraun
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2409_18359.BayesOptimalDenoiser
public import Papers.arxiv_2409_18359.RadialClamp
public import Papers.arxiv_2409_18359.ZeroNoiseLimit
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Convex Minimization and Wasserstein Denoiser Stability

Constrained minimization of the quadratic denoising loss over convex classes of Lipschitz denoisers,
Wasserstein-1 stability (both unconditionally via `prop_denoiser_est_unconditional` and
`RadialClamp.lean`, and conditionally via Kantorovich–Rubinstein duality and Kirszbraun's
range-preserving Lipschitz extension theorem), and measure-sandwich stability of optimal denoisers
in Lean with standard axioms (see `ZeroNoiseLimit.lean` for `prop:1` and `RadialClamp.lean` for
radial clamping).

## Main declarations

* `Papers.arxiv_2409_18359.lipschitzDenoiserClass`,
  `Papers.arxiv_2409_18359.convex_lipschitzDenoiserClass`,
  `Papers.arxiv_2409_18359.noisedJointMeasure`: bounded $L^\ast$-Lipschitz denoiser class, its
  convexity, and the noised joint measure $\mu_\sigma$ on $\mathrm{WithLp}\ 2\ (E \times X)$.
* `Papers.arxiv_2409_18359.hilbert_convex_min_inner_nonneg`,
  `Papers.arxiv_2409_18359.hilbert_convex_min_norm_sub_sq_le`,
  `Papers.arxiv_2409_18359.existsUnique_hilbert_convex_min`,
  `Papers.arxiv_2409_18359.denoisingLoss_sub_ge_norm_sub_sq`: Hilbert-space convex quadratic
  variational inequality and quadratic growth for the denoising loss functional.
* `Papers.arxiv_2409_18359.abs_denoisingLoss_sub_le_wassersteinEDist_one`,
  `Papers.arxiv_2409_18359.constrainedDenoiser_l2_error_le_wassersteinEDist_one`,
  `Papers.arxiv_2409_18359.exists_kirszbraun_denoiser_extension`,
  `Papers.arxiv_2409_18359.constrainedDenoiser_l2_error_le_of_lipschitzOnWith`,
* `Papers.arxiv_2409_18359.prop_denoiser_est_conditional`,
  `Papers.arxiv_2409_18359.prop_denoiser_est2_conditional`,
  `Papers.arxiv_2409_18359.prop_denoiser_est_unconditional`,
  `Papers.arxiv_2409_18359.prop_denoiser_est_conditional_erratum_counterexample`: conditional,
  local Kirszbraun-extended, and unconditional $W_1$-stability, plus conditional counterexample.
* `Papers.arxiv_2409_18359.norm_optimalDenoiser_sub_le_of_measure_sandwich`,
  `Papers.arxiv_2409_18359.denoiserStability_nonvacuity`: measure-sandwich stability
  $\|D^\mu(w; \sigma) - D^\nu(w; \sigma)\| \le 2 M \epsilon$ and distinct-measure witness.

## Source correspondence

Corresponds to `Arxiv2/06SL.tex` (arXiv:2409.18359v1):
* SI Section 2.1 (`hyp`, `prop:denoiser-est`, lines 1043–1107).
* SI Section 2.4.1–2.4.4 (`prop:denoiser-est2`, `lem:convex-min`, `lem:Lip2`, lines 1462–1940).
* SI Section 2.4.5 (`lem:D-sandwich`, lines 2029–2039, 2166–2279).

## Formalization notes

* In `arXiv:2409.18359v1`, `06SL.tex` line 1814 (proof of `prop:denoiser-est`, lines 1088–1107)
  claims that an $L^\ast$-Lipschitz minimizer $D^\Delta$ of $\mathcal{J}^\Delta$ over
  $\{\mathrm{Lip}(D) \le L^\ast\}$ must agree with its $M$-radial clamp $D^\Delta_M$ (hence
  satisfy $\|D^\Delta\| \le M$) by uniqueness of the minimizer over a convex set. Without an
  explicit uniform bound $\|D^\Delta\| \le M$ or unconditional full-support noise in all input
  coordinates, empirical minimizers over $\{\mathrm{Lip}(D) \le L^\ast\}$ need not be unique or
  bounded by $M$ outside the empirical support of $\mu^\Delta$: for every candidate $C \in
  \mathbb{R}$, `prop_denoiser_est_conditional_erratum_counterexample` constructs $E = X =
  \mathbb{R}$, $M = L^\ast = 1$, $a = |C| + 2$, $\mu^\Delta = \delta_{(0,0)}$, $\mu =
  \delta_{(0,a)}$, $\gamma = \mathcal{N}(0, 1)$, $D_{\mathrm{opt}} = 0$, and $D^\Delta(w, x) = x$,
  where $D^\Delta$ is $1$-Lipschitz and minimizes $\mathcal{J}_{\mu^\Delta}$ with zero loss, yet
  $\|D^\Delta(0, a)\| = a > 1$ and the $\mu$-$L^2$ error $a^2$ exceeds
  $C L^\ast W_1(\mu^\Delta, \mu) = C a$. Conversely, in the unconditional setting
  (`prop_denoiser_est_unconditional`), `uncondDenoisingLoss_radialClamp_strict_lt` shows that
  radial clamping strictly lowers the loss if $D^\Delta$ ever leaves $\{\|v\| \le M\}$, yielding
  $\|D^\Delta\| \le M$ without extra bounds.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2409_18359

/-! ### 6. Constrained Lipschitz Minimization, Wasserstein Stability & Measure Sandwich -/

section WassersteinAndSandwichStability

private instance isGaussian_gaussianNoiseMeasure (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (σ : ℝ) :
    ProbabilityTheory.IsGaussian (gaussianNoiseMeasure E σ) := by
  rw [gaussianNoiseMeasure_def]
  exact ProbabilityTheory.isGaussian_map (σ • ContinuousLinearMap.id ℝ E)

private lemma integrable_sq_denoiser_of_lipschitzWith {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ν : Measure E} [IsProbabilityMeasure ν] {M : ℝ} (hsupp : ∀ᵐ u ∂ν, ‖u‖ ≤ M) (σ : ℝ)
    {L : ℝ≥0} {D : E → E} (hD : LipschitzWith L D) :
    Integrable (fun q : E × E ↦ ‖D (q.1 + q.2) - q.1‖ ^ 2)
      (ν.prod (gaussianNoiseMeasure E σ)) := by
  have hm : Measurable (fun q : E × E ↦ ‖D (q.1 + q.2) - q.1‖ ^ 2) :=
    ((hD.continuous.comp (continuous_fst.add continuous_snd)).sub continuous_fst).norm.pow 2
      |>.measurable
  have hη2 : Integrable (fun η : E ↦ ‖η‖ ^ 2) (gaussianNoiseMeasure E σ) :=
    (memLp_two_iff_integrable_sq_norm aemeasurable_id.aestronglyMeasurable).mp
      (ProbabilityTheory.IsGaussian.memLp_id (gaussianNoiseMeasure E σ) 2 (by simp))
  let C : ℝ := (L : ℝ) * max M 0 + ‖D 0‖ + max M 0
  refine ((integrable_const (2 * C ^ 2)).add
    ((hη2.comp_snd ν).const_mul (2 * (L : ℝ) ^ 2))).mono' hm.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hsupp] with q hq
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : ‖D (q.1 + q.2) - D 0‖ ≤ (L : ℝ) * ‖q.1 + q.2‖ := by
    simpa [dist_eq_norm] using hD.dist_le_mul (q.1 + q.2) 0
  have hD_le : ‖D (q.1 + q.2) - q.1‖ ≤ C + (L : ℝ) * ‖q.2‖ := by
    have := norm_sub_le (D (q.1 + q.2)) q.1; have := norm_le_norm_sub_add (D (q.1 + q.2)) (D 0)
    have := (norm_add_le q.1 q.2).trans (add_le_add (hq.trans (le_max_left M 0)) le_rfl)
    have : ‖q.1‖ ≤ max M 0 := hq.trans (le_max_left _ _)
    nlinarith [NNReal.coe_nonneg L]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hD_le 2
  dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (C - (L : ℝ) * ‖q.2‖)]

variable {Y X E H : Type*}

/-- The noised joint law $\mu_\sigma = \mathrm{Law}(u + \eta, \bar{u})$ on
$\mathrm{WithLp}\ 2\ (E \times X)$ obtained by pushing forward $\mu \otimes \gamma$ under
$((u, \bar{u}), \eta) \mapsto \mathrm{toLp}\ 2\ (u + \eta, \bar{u})$. -/
def noisedJointMeasure [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableSpace X]
    (μ : Measure (E × X)) (γ : Measure E) : Measure (WithLp 2 (E × X)) :=
  (μ.prod γ).map (fun p : (E × X) × E ↦ WithLp.toLp 2 (p.1.1 + p.2, p.1.2))

theorem noisedJointMeasure_def [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableSpace X]
    (μ : Measure (E × X)) (γ : Measure E) :
    noisedJointMeasure μ γ =
      (μ.prod γ).map (fun p : (E × X) × E ↦ WithLp.toLp 2 (p.1.1 + p.2, p.1.2)) :=
  rfl

instance isProbabilityMeasure_noisedJointMeasure [NormedAddCommGroup E] [MeasurableSpace E]
    [MeasurableSpace X] (μ : Measure (E × X)) (γ : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure γ] :
    IsProbabilityMeasure (noisedJointMeasure μ γ) := by
  rw [noisedJointMeasure_def]; infer_instance

/-- The class of $L^\ast$-Lipschitz denoisers $D : Y \to E$ bounded in norm by $M$. -/
def lipschitzDenoiserClass [PseudoMetricSpace Y] [NormedAddCommGroup E]
    (L_star : ℝ≥0) (M : ℝ) : Set (Y → E) :=
  {D | LipschitzWith L_star D ∧ ∀ y, ‖D y‖ ≤ M}

theorem lipschitzDenoiserClass_def [PseudoMetricSpace Y] [NormedAddCommGroup E]
    (L_star : ℝ≥0) (M : ℝ) :
    lipschitzDenoiserClass (Y := Y) (E := E) L_star M =
      {D | LipschitzWith L_star D ∧ ∀ y, ‖D y‖ ≤ M} :=
  rfl

@[simp, grind =]
theorem mem_lipschitzDenoiserClass_iff [PseudoMetricSpace Y] [NormedAddCommGroup E]
    {L_star : ℝ≥0} {M : ℝ} {D : Y → E} :
    D ∈ lipschitzDenoiserClass L_star M ↔ LipschitzWith L_star D ∧ ∀ y, ‖D y‖ ≤ M :=
  Iff.rfl

theorem lipschitzDenoiserClass_mono [PseudoMetricSpace Y] [NormedAddCommGroup E]
    {L L_star : ℝ≥0} (hL : L ≤ L_star) {M : ℝ} :
    lipschitzDenoiserClass (Y := Y) (E := E) L M ⊆ lipschitzDenoiserClass L_star M :=
  fun _ ⟨h1, h2⟩ ↦ ⟨h1.weaken hL, h2⟩

/-- The class `lipschitzDenoiserClass L_star M` is convex in `Y → E`. -/
theorem convex_lipschitzDenoiserClass [PseudoMetricSpace Y] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L_star : ℝ≥0) (M : ℝ) :
    Convex ℝ (lipschitzDenoiserClass (Y := Y) (E := E) L_star M) := by
  intro D₁ hD₁ D₂ hD₂ a b ha hb hab
  refine ⟨LipschitzWith.of_dist_le_mul fun x y ↦ ?_, fun y ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, dist_eq_norm]
    rw [show (a • D₁ x + b • D₂ x) - (a • D₁ y + b • D₂ y) =
        a • (D₁ x - D₁ y) + b • (D₂ x - D₂ y) by rw [smul_sub, smul_sub]; abel]
    have h1 := dist_eq_norm (D₁ x) (D₁ y) ▸ hD₁.1.dist_le_mul x y
    have h2 := dist_eq_norm (D₂ x) (D₂ y) ▸ hD₂.1.dist_le_mul x y
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    exact (add_le_add (mul_le_mul_of_nonneg_left h1 ha)
      (mul_le_mul_of_nonneg_left h2 hb)).trans_eq
      (by linear_combination (L_star * dist x y) * hab)
  · simp only [Pi.add_apply, Pi.smul_apply]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hD₁.2 y) ha)
      (mul_le_mul_of_nonneg_left (hD₂.2 y) hb)).trans_eq (by linear_combination M * hab)

/-- **Hilbert-space variational inequality for convex quadratic minimization**: if $\mathcal{K}$ is
a convex subset of a real inner product space $H$ and $D^\ast \in \mathcal{K}$ minimizes the
quadratic functional $\mathcal{J}(D) = \|D - F\|^2$ over $\mathcal{K}$, then
$\langle D^\ast - F, D - D^\ast \rangle \ge 0$ for all $D \in \mathcal{K}$. -/
theorem hilbert_convex_min_inner_nonneg [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K : Set H} (hK : Convex ℝ K) {F D_star : H} (hD_star : D_star ∈ K)
    (hmin : ∀ D ∈ K, ‖D_star - F‖ ^ 2 ≤ ‖D - F‖ ^ 2) {D : H} (hD : D ∈ K) :
    0 ≤ ⟪D_star - F, D - D_star⟫ := by
  by_contra hlt; push Not at hlt
  have hne : D ≠ D_star := fun heq ↦ by simp [heq] at hlt
  have hnorm_pos : 0 < ‖D - D_star‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
  let t : ℝ := min 1 (-⟪D_star - F, D - D_star⟫ / ‖D - D_star‖ ^ 2)
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hlt) hnorm_pos)
  have hDtK : (1 - t) • D_star + t • D ∈ K :=
    hK hD_star hD (by linarith [min_le_left 1 (-⟪D_star - F, D - D_star⟫ / ‖D - D_star‖ ^ 2)])
      ht_pos.le (by ring)
  have hsq : ‖(1 - t) • D_star + t • D - F‖ ^ 2 =
      ‖D_star - F‖ ^ 2 + t * (2 * ⟪D_star - F, D - D_star⟫ + t * ‖D - D_star‖ ^ 2) := by
    rw [show (1 - t) • D_star + t • D - F = (D_star - F) + t • (D - D_star) by
      rw [sub_smul, one_smul, smul_sub]; abel, norm_add_sq_real, real_inner_smul_right,
      norm_smul, Real.norm_of_nonneg ht_pos.le]; ring
  have hmul : t * ‖D - D_star‖ ^ 2 ≤ -⟪D_star - F, D - D_star⟫ :=
    (le_div_iff₀ hnorm_pos).mp (min_le_right _ _)
  exact not_lt_of_ge (hmin _ hDtK) (by rw [hsq]; nlinarith)

/-- **Hilbert-space quadratic growth for convex minimization**: if $D^\ast \in \mathcal{K}$
minimizes $\mathcal{J}(D) = \|D - F\|^2$ over a convex set $\mathcal{K} \subseteq H$, then
$\|D - F\|^2 - \|D^\ast - F\|^2 \ge \|D - D^\ast\|^2$ for all $D \in \mathcal{K}$. -/
theorem hilbert_convex_min_norm_sub_sq_le [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K : Set H} (hK : Convex ℝ K) {F D_star : H} (hD_star : D_star ∈ K)
    (hmin : ∀ D ∈ K, ‖D_star - F‖ ^ 2 ≤ ‖D - F‖ ^ 2) {D : H} (hD : D ∈ K) :
    ‖D - D_star‖ ^ 2 ≤ ‖D - F‖ ^ 2 - ‖D_star - F‖ ^ 2 := by
  have hvar := hilbert_convex_min_inner_nonneg hK hD_star hmin hD
  have hsq : ‖D - F‖ ^ 2 = ‖D - D_star‖ ^ 2 + 2 * ⟪D_star - F, D - D_star⟫ + ‖D_star - F‖ ^ 2 := by
    rw [show D - F = (D - D_star) + (D_star - F) by abel, norm_add_sq_real, real_inner_comm]
  linarith

/-- **Existence and uniqueness of convex quadratic minimizers on closed convex sets**: for any
nonempty closed convex subset $\mathcal{K}$ of a complete real Hilbert space $H$ and $F \in H$,
there exists a unique $D^\ast \in \mathcal{K}$ minimizing $\|D - F\|^2$ over $\mathcal{K}$. -/
theorem existsUnique_hilbert_convex_min [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {K : Set H} (hK_ne : K.Nonempty) (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) (F : H) :
    ∃! D_star : H, D_star ∈ K ∧ ∀ D ∈ K, ‖D_star - F‖ ^ 2 ≤ ‖D - F‖ ^ 2 := by
  obtain ⟨D_star, hD_starK, hD_star_eq⟩ :=
    exists_norm_eq_iInf_of_complete_convex hK_ne hK_closed.isComplete hK_conv F
  have hbdd : BddBelow (Set.range fun w : K ↦ ‖F - (w : H)‖) := ⟨0, by rintro _ ⟨_, rfl⟩; simp⟩
  have hmin : ∀ D ∈ K, ‖D_star - F‖ ^ 2 ≤ ‖D - F‖ ^ 2 := fun D hD ↦ by
    have hle : (⨅ w : K, ‖F - (w : H)‖) ≤ ‖F - D‖ := ciInf_le hbdd ⟨D, hD⟩
    rw [← hD_star_eq, norm_sub_rev F D_star, norm_sub_rev F D] at hle
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  refine ⟨D_star, ⟨hD_starK, hmin⟩, fun D' ⟨hD'K, hD'min⟩ ↦ ?_⟩
  have h1 := hilbert_convex_min_norm_sub_sq_le hK_conv hD_starK hmin hD'K
  have h2 := hD'min D_star hD_starK
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (by linarith) (sq_nonneg _))))

/-- **Quadratic growth of the denoising loss functional over a convex denoiser class**: if
$\mathcal{K}$ is a convex set of denoisers $D : E \times X \to E$ and $D^\ast \in \mathcal{K}$
minimizes $\mathcal{J}(D) = \mathrm{denoisingLoss}\ \mu\ \gamma\ D$ over $\mathcal{K}$, then for
every measurable $L^2(\mu \otimes \gamma)$-integrable $D \in \mathcal{K}$ (with $D^\ast$
measurable and $L^2(\mu \otimes \gamma)$-integrable),
$$\mathcal{J}(D) - \mathcal{J}(D^\ast) \ge
  \mathbb{E}_{(u, \bar{u}) \sim \mu} \mathbb{E}_{\eta \sim \gamma}
  [\|D(u + \eta, \bar{u}) - D^\ast(u + \eta, \bar{u})\|^2].$$ -/
theorem denoisingLoss_sub_ge_norm_sub_sq [MeasurableSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure (E × X)} [SFinite μ] {γ : Measure E} [SFinite γ]
    {K : Set (E × X → E)} (hK : Convex ℝ K) {D_star D : E × X → E}
    (hD_star : D_star ∈ K) (hD : D ∈ K)
    (hmin : ∀ D' ∈ K, denoisingLoss μ γ D_star ≤ denoisingLoss μ γ D')
    (hstar_m : Measurable D_star) (hD_m : Measurable D)
    (hstar_int : Integrable (fun q : (E × X) × E ↦ ‖D_star (q.1.1 + q.2, q.1.2) - q.1.1‖ ^ 2)
      (μ.prod γ))
    (hD_int : Integrable (fun q : (E × X) × E ↦ ‖D (q.1.1 + q.2, q.1.2) - q.1.1‖ ^ 2)
      (μ.prod γ)) :
    (∫ p, ∫ η, ‖D (p.1 + η, p.2) - D_star (p.1 + η, p.2)‖ ^ 2 ∂γ ∂μ) ≤
      denoisingLoss μ γ D - denoisingLoss μ γ D_star := by
  let S : (E × X) × E → E × X := fun q ↦ (q.1.1 + q.2, q.1.2)
  have hS : Measurable S := (measurable_fst.fst.add measurable_snd).prodMk measurable_fst.snd
  have hm_diff : Measurable (fun q ↦ ‖D (S q) - D_star (S q)‖ ^ 2) :=
    ((hD_m.comp hS).sub (hstar_m.comp hS)).norm.pow_const 2
  have hdiff_int : Integrable (fun q ↦ ‖D (S q) - D_star (S q)‖ ^ 2) (μ.prod γ) :=
    ((hD_int.const_mul 2).add (hstar_int.const_mul 2)).mono' hm_diff.aestronglyMeasurable
      (ae_of_all _ fun q ↦ by
        dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (sq_nonneg _)]
        have htri : ‖D (S q) - D_star (S q)‖ ≤ ‖D (S q) - q.1.1‖ + ‖D_star (S q) - q.1.1‖ := by
          simpa [sub_sub_sub_cancel_right] using
            norm_sub_le (D (S q) - q.1.1) (D_star (S q) - q.1.1)
        nlinarith [norm_nonneg (D (S q) - D_star (S q)),
          sq_nonneg (‖D (S q) - q.1.1‖ - ‖D_star (S q) - q.1.1‖)])
  have hm_cross : Measurable (fun q ↦ ⟪D_star (S q) - q.1.1, D (S q) - D_star (S q)⟫) :=
    continuous_inner.measurable.comp
      (((hstar_m.comp hS).sub measurable_fst.fst).prodMk ((hD_m.comp hS).sub (hstar_m.comp hS)))
  have hcross_int : Integrable (fun q ↦ ⟪D_star (S q) - q.1.1, D (S q) - D_star (S q)⟫)
      (μ.prod γ) :=
    (hstar_int.add hdiff_int).mono' hm_cross.aestronglyMeasurable (ae_of_all _ fun q ↦ by
      dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (by nlinarith [sq_nonneg (‖D_star (S q) - q.1.1‖ - ‖D (S q) - D_star (S q)‖)]))
  let I_diff : ℝ := ∫ q, ‖D (S q) - D_star (S q)‖ ^ 2 ∂(μ.prod γ)
  let I_cross : ℝ := ∫ q, ⟪D_star (S q) - q.1.1, D (S q) - D_star (S q)⟫ ∂(μ.prod γ)
  have hexpand : ∀ t : ℝ, denoisingLoss μ γ ((1 - t) • D_star + t • D) =
      denoisingLoss μ γ D_star + 2 * t * I_cross + t ^ 2 * I_diff := fun t ↦ by
    have hpt : ∀ q : (E × X) × E, ‖((1 - t) • D_star + t • D) (S q) - q.1.1‖ ^ 2 =
        (‖D_star (S q) - q.1.1‖ ^ 2 +
          2 * t * ⟪D_star (S q) - q.1.1, D (S q) - D_star (S q)⟫) +
          t ^ 2 * ‖D (S q) - D_star (S q)‖ ^ 2 := fun q ↦ by
      simp only [Pi.add_apply, Pi.smul_apply]
      rw [show (1 - t) • D_star (S q) + t • D (S q) - q.1.1 =
          (D_star (S q) - q.1.1) + t • (D (S q) - D_star (S q)) by
        rw [sub_smul, one_smul, smul_sub]; abel,
        norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    have h12 : Integrable (fun q ↦ ‖D_star (S q) - q.1.1‖ ^ 2 +
        2 * t * ⟪D_star (S q) - q.1.1, D (S q) - D_star (S q)⟫) (μ.prod γ) :=
      hstar_int.add (hcross_int.const_mul (2 * t))
    have ht_int : Integrable (fun q ↦ ‖((1 - t) • D_star + t • D) (S q) - q.1.1‖ ^ 2)
        (μ.prod γ) :=
      (h12.add (hdiff_int.const_mul (t ^ 2))).congr
        (ae_of_all _ fun q ↦ by simp only [Pi.add_apply]; exact (hpt q).symm)
    rw [denoisingLoss_def, denoisingLoss_def, ← integral_prod _ ht_int, ← integral_prod _ hstar_int]
    simp_rw [hpt]
    rw [integral_add h12 (hdiff_int.const_mul (t ^ 2)), integral_add hstar_int
      (hcross_int.const_mul (2 * t)), integral_const_mul, integral_const_mul]
  have hcross_nonneg : 0 ≤ I_cross := by
    by_contra! hlt
    have hI_nn : 0 ≤ I_diff := integral_nonneg fun _ ↦ sq_nonneg _
    by_cases hI0 : I_diff = 0
    · have h1 := hmin D hD; have h2 := hexpand 1
      simp only [sub_self, zero_smul, one_smul, zero_add, one_pow, mul_one] at h2; linarith
    · have hI_pos : 0 < I_diff := lt_of_le_of_ne hI_nn (Ne.symm hI0)
      let t : ℝ := min 1 (-I_cross / I_diff)
      have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hlt) hI_pos)
      have hmin_t := hmin _ (show (1 - t) • D_star + t • D ∈ K from
        hK hD_star hD (by linarith [min_le_left 1 (-I_cross / I_diff)]) ht_pos.le (by ring))
      rw [hexpand t] at hmin_t
      have hmul : t * I_diff ≤ -I_cross := (le_div_iff₀ hI_pos).mp (min_le_right _ _)
      nlinarith [mul_neg_of_pos_of_neg ht_pos (by linarith : 2 * I_cross + t * I_diff < 0)]
  have h1 := hexpand 1
  simp only [sub_self, zero_smul, one_smul, zero_add, one_pow, mul_one] at h1
  rw [← integral_prod _ hdiff_int]; linarith

/-- **Pointwise Lipschitz bound for the squared norm**: if $\phi : Y \to E$ is $L$-Lipschitz and
$\|\phi(y)\| \le M$ for all $y \in Y$ ($0 \le M$), then $y \mapsto \|\phi(y)\|^2$ is
$(2ML)$-Lipschitz:
$$\left| \|\phi(x)\|^2 - \|\phi(y)\|^2 \right| \le 2 M L \cdot \mathrm{dist}(x, y).$$ -/
theorem abs_norm_sq_sub_norm_sq_le [PseudoMetricSpace Y] [NormedAddCommGroup E]
    {ϕ : Y → E} {L : ℝ≥0} {M : ℝ} (hL : LipschitzWith L ϕ) (hM : ∀ y, ‖ϕ y‖ ≤ M) (x y : Y) :
    |‖ϕ x‖ ^ 2 - ‖ϕ y‖ ^ 2| ≤ 2 * M * (L : ℝ) * dist x y := by
  have hM_nonneg : 0 ≤ M := (norm_nonneg (ϕ x)).trans (hM x)
  rw [show ‖ϕ x‖ ^ 2 - ‖ϕ y‖ ^ 2 = (‖ϕ x‖ + ‖ϕ y‖) * (‖ϕ x‖ - ‖ϕ y‖) by ring, abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), mul_assoc (2 * M)]
  exact mul_le_mul (by linarith [hM x, hM y])
    ((abs_norm_sub_norm_le (ϕ x) (ϕ y)).trans (by simpa [dist_eq_norm] using hL.dist_le_mul x y))
    (abs_nonneg _) (by positivity)

theorem lipschitzWith_norm_sq_of_bounded [PseudoMetricSpace Y] [NormedAddCommGroup E]
    {ϕ : Y → E} {L : ℝ≥0} {M : ℝ} (hM_nonneg : 0 ≤ M) (hL : LipschitzWith L ϕ)
    (hM : ∀ y, ‖ϕ y‖ ≤ M) :
    LipschitzWith (2 * Real.toNNReal M * L) (fun y ↦ ‖ϕ y‖ ^ 2) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq]
    simpa [NNReal.coe_mul, Real.coe_toNNReal M hM_nonneg, mul_assoc] using
      abs_norm_sq_sub_norm_sq_le hL hM x y

/-- **$W_1$-stability of squared-norm expectations** (`ℝ≥0∞` form): for any $L$-Lipschitz map
$\phi : Y \to E$ bounded by $M$ and probability measures $\mu, \nu$ on $Y$,
$$\mathrm{ENNReal.ofReal}\left|\int \|\phi\|^2\, d\mu - \int \|\phi\|^2\, d\nu\right| \le
  \mathrm{ENNReal.ofReal}(2 M L) \cdot W_1(\mu, \nu).$$ -/
theorem ofReal_abs_integral_norm_sq_sub_le_wassersteinEDist_one
    [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] [NormedAddCommGroup E]
    {μ ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ϕ : Y → E} {L : ℝ≥0} {M : ℝ} (hL : LipschitzWith L ϕ) (hM : ∀ y, ‖ϕ y‖ ≤ M) :
    ENNReal.ofReal |∫ y, ‖ϕ y‖ ^ 2 ∂μ - ∫ y, ‖ϕ y‖ ^ 2 ∂ν| ≤
      ENNReal.ofReal (2 * M * (L : ℝ)) * TauCeti.wassersteinEDist 1 μ ν := by
  obtain ⟨y₀⟩ := μ.nonempty_of_neZero
  have hM_nonneg : 0 ≤ M := (norm_nonneg (ϕ y₀)).trans (hM y₀)
  let K : ℝ := 2 * M * (L : ℝ); have hK_nonneg : 0 ≤ K := by positivity
  by_cases hK0 : K = 0
  · have hconst (y : Y) : ‖ϕ y‖ ^ 2 = ‖ϕ y₀‖ ^ 2 := by
      have hle : |‖ϕ y‖ ^ 2 - ‖ϕ y₀‖ ^ 2| ≤ K * dist y y₀ := abs_norm_sq_sub_norm_sq_le hL hM y y₀
      rw [hK0, zero_mul] at hle; exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
    simp_rw [hconst, integral_const, probReal_univ, one_smul, sub_self, abs_zero,
      ENNReal.ofReal_zero, zero_le]
  · have hK_pos : 0 < K := lt_of_le_of_ne hK_nonneg (Ne.symm hK0)
    let f : Y → ℝ := fun y ↦ K⁻¹ * ‖ϕ y‖ ^ 2
    have hf_lip : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp only [f, Real.dist_eq, NNReal.coe_one, one_mul, ← mul_sub, abs_mul,
        abs_of_pos (inv_pos.mpr hK_pos)]
      exact (inv_mul_le_iff₀ hK_pos).mpr (abs_norm_sq_sub_norm_sq_le hL hM x y)
    have hf_int : ∀ (ρ : Measure Y) [IsFiniteMeasure ρ], Integrable f ρ := fun ρ _ ↦
      Integrable.of_bound hf_lip.continuous.aestronglyMeasurable (K⁻¹ * M ^ 2)
        (ae_of_all _ fun y ↦ by
          simp only [f, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hK_pos),
            abs_of_nonneg (sq_nonneg ‖ϕ y‖)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hM y) 2)
            (inv_nonneg.mpr hK_nonneg))
    have habs : ENNReal.ofReal |∫ y, f y ∂μ - ∫ y, f y ∂ν| ≤ TauCeti.wassersteinEDist 1 μ ν := by
      rcases le_total (∫ y, f y ∂ν) (∫ y, f y ∂μ) with hle | hle
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        exact TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
          hf_lip (hf_int μ) (hf_int ν)
      · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
        simpa [Pi.neg_apply, integral_neg, sub_eq_add_neg, add_comm] using
          TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
            hf_lip.neg (hf_int μ).neg (hf_int ν).neg
    have hscale : |∫ y, ‖ϕ y‖ ^ 2 ∂μ - ∫ y, ‖ϕ y‖ ^ 2 ∂ν| = K * |∫ y, f y ∂μ - ∫ y, f y ∂ν| := by
      simp only [f, integral_const_mul, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hK_pos),
        ← mul_assoc, mul_inv_cancel₀ hK0, one_mul]
    rw [hscale, ENNReal.ofReal_mul hK_nonneg]
    exact mul_le_mul_right habs (ENNReal.ofReal K)

/-- **$W_1$-stability of squared-norm expectations** (real form): for any $L$-Lipschitz map
$\phi : Y \to E$ bounded by $M$ and probability measures $\mu, \nu$ with $W_1(\mu, \nu) < \infty$,
$$\left|\int \|\phi\|^2\, d\mu - \int \|\phi\|^2\, d\nu\right| \le
  2 M L \cdot (W_1(\mu, \nu)).\mathrm{toReal}.$$ -/
theorem abs_integral_norm_sq_sub_le_wassersteinEDist_one
    [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] [NormedAddCommGroup E]
    {μ ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ϕ : Y → E} {L : ℝ≥0} {M : ℝ} (hL : LipschitzWith L ϕ) (hM : ∀ y, ‖ϕ y‖ ≤ M)
    (hW : TauCeti.wassersteinEDist 1 μ ν ≠ ⊤) :
    |∫ y, ‖ϕ y‖ ^ 2 ∂μ - ∫ y, ‖ϕ y‖ ^ 2 ∂ν| ≤
      2 * M * (L : ℝ) * (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  obtain ⟨y₀⟩ := μ.nonempty_of_neZero
  have hK_nonneg : 0 ≤ 2 * M * (L : ℝ) :=
    mul_nonneg (mul_nonneg zero_le_two ((norm_nonneg (ϕ y₀)).trans (hM y₀))) L.coe_nonneg
  have hle := ofReal_abs_integral_norm_sq_sub_le_wassersteinEDist_one (μ := μ) (ν := ν) hL hM
  rw [← ENNReal.ofReal_toReal hW, ← ENNReal.ofReal_mul hK_nonneg] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK_nonneg ENNReal.toReal_nonneg)).mp hle

private lemma integrable_denoisingLoss_prod_of_bounded
    [MeasurableSpace X] [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {ρ : Measure (E × X)} [IsProbabilityMeasure ρ] (γ : Measure E) [IsProbabilityMeasure γ]
    {M : ℝ} (hsupp : ∀ᵐ p ∂ρ, ‖p.1‖ ≤ M) {D : E × X → E} (hD_meas : Measurable D)
    (hD_bound : ∀ y, ‖D y‖ ≤ M) :
    Integrable (fun q : (E × X) × E ↦ ‖D (q.1.1 + q.2, q.1.2) - q.1.1‖ ^ 2) (ρ.prod γ) := by
  have hm : Measurable (fun q : (E × X) × E ↦ ‖D (q.1.1 + q.2, q.1.2) - q.1.1‖ ^ 2) :=
    ((hD_meas.comp ((measurable_fst.fst.add measurable_snd).prodMk measurable_fst.snd)).sub
      measurable_fst.fst).norm.pow_const 2
  refine Integrable.of_bound hm.aestronglyMeasurable (4 * M ^ 2)
    ((Measure.quasiMeasurePreserving_fst.ae hsupp).mono fun q hq ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hle : ‖D (q.1.1 + q.2, q.1.2) - q.1.1‖ ≤ 2 * M := by
        linarith [norm_sub_le (D (q.1.1 + q.2, q.1.2)) q.1.1, hD_bound (q.1.1 + q.2, q.1.2), hq]
      exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (by ring))

private lemma abs_integral_denoiser_slice_sub_le
    [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {μ μ_delta : Measure (E × X)} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ_delta]
    {K : ℝ≥0} {M : ℝ} (hM : 0 ≤ M)
    (hsupp_μ : ∀ᵐ p ∂μ, ‖p.1‖ ≤ M) (hsupp_delta : ∀ᵐ p ∂μ_delta, ‖p.1‖ ≤ M)
    (hW : TauCeti.wassersteinEDist 1 μ_delta μ ≠ ⊤)
    {D : E × X → E} (hD : D ∈ lipschitzDenoiserClass K M) (η : E) :
    |(∫ p, ‖D (p.1 + η, p.2) - p.1‖ ^ 2 ∂μ) -
      ∫ p, ‖D (p.1 + η, p.2) - p.1‖ ^ 2 ∂μ_delta| ≤
      4 * M * ((K : ℝ) + 1) * (TauCeti.wassersteinEDist 1 μ_delta μ).toReal := by
  let h_eta : E × X → ℝ := fun p ↦ min ‖D (p.1 + η, p.2) - p.1‖ (2 * M)
  have hh_bound (p : E × X) : ‖h_eta p‖ ≤ 2 * M := by
    rw [Real.norm_of_nonneg (le_min (norm_nonneg _) (by positivity))]; exact min_le_right _ _
  have hh_lip : LipschitzWith (K + 1) h_eta := LipschitzWith.of_dist_le_mul fun p q ↦ by
    rw [Real.dist_eq]
    have h1 := (LipschitzWith.id.min_const (2 * M)).dist_le_mul
      ‖D (p.1 + η, p.2) - p.1‖ ‖D (q.1 + η, q.2) - q.1‖
    simp only [Real.dist_eq, id_eq, NNReal.coe_one, one_mul] at h1
    have h2 : |‖D (p.1 + η, p.2) - p.1‖ - ‖D (q.1 + η, q.2) - q.1‖| ≤
        ‖D (p.1 + η, p.2) - D (q.1 + η, q.2)‖ + ‖p.1 - q.1‖ :=
      (abs_norm_sub_norm_le _ _).trans (by
        rw [show (D (p.1 + η, p.2) - p.1) - (D (q.1 + η, q.2) - q.1) =
          (D (p.1 + η, p.2) - D (q.1 + η, q.2)) - (p.1 - q.1) by abel]; exact norm_sub_le _ _)
    have h3 : ‖D (p.1 + η, p.2) - D (q.1 + η, q.2)‖ ≤ (K : ℝ) * dist p q := by
      have hd := hD.1.dist_le_mul (p.1 + η, p.2) (q.1 + η, q.2)
      rwa [dist_eq_norm, show dist (p.1 + η, p.2) (q.1 + η, q.2) = dist p q by
        simp [Prod.dist_eq, dist_add_right]] at hd
    rw [NNReal.coe_add, NNReal.coe_one, add_mul, one_mul]
    exact h1.trans (h2.trans (add_le_add h3
      ((dist_eq_norm p.1 q.1).symm.trans_le (le_max_left _ _))))
  have heq (ρ : Measure (E × X)) (hsupp_ρ : ∀ᵐ p ∂ρ, ‖p.1‖ ≤ M) :
      (∫ p, ‖D (p.1 + η, p.2) - p.1‖ ^ 2 ∂ρ) = ∫ p, ‖h_eta p‖ ^ 2 ∂ρ :=
    integral_congr_ae (hsupp_ρ.mono fun p hpM ↦ by
      have hle : ‖D (p.1 + η, p.2) - p.1‖ ≤ 2 * M :=
        (norm_sub_le _ _).trans ((add_le_add (hD.2 _) hpM).trans_eq (by ring))
      simp [h_eta, min_eq_left hle])
  rw [heq μ hsupp_μ, heq μ_delta hsupp_delta, abs_sub_comm]
  have hlip2 :=
    abs_integral_norm_sq_sub_le_wassersteinEDist_one (μ := μ_delta) (ν := μ) hh_lip hh_bound hW
  push_cast at hlip2; linarith

private lemma abs_denoisingLoss_sub_le_wassersteinEDist_one_of_lip
    [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ μ_delta : Measure (E × X)} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ_delta]
    (γ : Measure E) [IsProbabilityMeasure γ]
    {K : ℝ≥0} {M : ℝ} (hM : 0 ≤ M)
    (hsupp_μ : ∀ᵐ p ∂μ, ‖p.1‖ ≤ M) (hsupp_delta : ∀ᵐ p ∂μ_delta, ‖p.1‖ ≤ M)
    (hW : TauCeti.wassersteinEDist 1 μ_delta μ ≠ ⊤)
    {D : E × X → E} (hD : D ∈ lipschitzDenoiserClass K M) :
    |denoisingLoss μ γ D - denoisingLoss μ_delta γ D| ≤
      4 * M * ((K : ℝ) + 1) * (TauCeti.wassersteinEDist 1 μ_delta μ).toReal := by
  have h1 := integrable_denoisingLoss_prod_of_bounded γ hsupp_μ hD.1.continuous.measurable hD.2
  have h2 := integrable_denoisingLoss_prod_of_bounded γ hsupp_delta hD.1.continuous.measurable hD.2
  rw [denoisingLoss_def, denoisingLoss_def, ← integral_prod _ h1, ← integral_prod _ h2,
    integral_prod_symm _ h1, integral_prod_symm _ h2,
    ← integral_sub h1.integral_prod_right h2.integral_prod_right]
  refine abs_integral_le_integral_abs.trans
    ((integral_mono (h1.integral_prod_right.sub h2.integral_prod_right).norm
      (integrable_const _) fun η ↦
        abs_integral_denoiser_slice_sub_le hM hsupp_μ hsupp_delta hW hD η).trans_eq ?_)
  rw [integral_const, probReal_univ, one_smul]

/-- Integrating the slicewise $W_1$-bound over the noise distribution $\gamma$ bounds
$|\mathcal{J}_\mu(D) - \mathcal{J}_{\mu^\Delta}(D)|$ by $8 M L^\ast W_1(\mu^\Delta, \mu)$. -/
theorem abs_denoisingLoss_sub_le_wassersteinEDist_one
    [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ μ_delta : Measure (E × X)} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ_delta]
    {γ : Measure E} [IsProbabilityMeasure γ]
    {L_star : ℝ≥0} (hL_star : 1 ≤ L_star) {M : ℝ} (hM : 0 ≤ M)
    (hsupp_μ : ∀ᵐ p ∂μ, ‖p.1‖ ≤ M) (hsupp_delta : ∀ᵐ p ∂μ_delta, ‖p.1‖ ≤ M)
    (hW : TauCeti.wassersteinEDist 1 μ_delta μ ≠ ⊤)
    {D : E × X → E} (hD : D ∈ lipschitzDenoiserClass L_star M) :
    |denoisingLoss μ γ D - denoisingLoss μ_delta γ D| ≤
      8 * M * (L_star : ℝ) * (TauCeti.wassersteinEDist 1 μ_delta μ).toReal := by
  have h1 := abs_denoisingLoss_sub_le_wassersteinEDist_one_of_lip γ hM hsupp_μ hsupp_delta hW hD
  have hL : (1 : ℝ) ≤ (L_star : ℝ) := by exact_mod_cast hL_star
  nlinarith [mul_nonneg hM (ENNReal.toReal_nonneg :
    0 ≤ (TauCeti.wassersteinEDist 1 μ_delta μ).toReal)]

/-- **Wasserstein-1 stability of constrained Lipschitz denoisers**: for the $L^\ast$-Lipschitz
denoiser class with $L \le L^\ast$, $L^\ast \ge 1$, supported on $\{\|u\| \le M\}$, if
$D_{\mathrm{opt}} \in \mathrm{lipschitzDenoiserClass}\ L\ M$ minimizes $\mathcal{J}_\mu$ over
$\mathrm{lipschitzDenoiserClass}\ L^\ast\ M$, then any minimizer
$D^\Delta \in \mathrm{lipschitzDenoiserClass}\ L^\ast\ M$ of $\mathcal{J}_{\mu^\Delta}$ satisfies
$$\mathbb{E}_{(u, \bar{u}) \sim \mu} \mathbb{E}_{\eta \sim \gamma}
  [\|D^\Delta(u + \eta, \bar{u}) - D_{\mathrm{opt}}(u + \eta, \bar{u})\|^2] \le
  16 M L^\ast W_1(\mu^\Delta, \mu).$$ -/
theorem constrainedDenoiser_l2_error_le_wassersteinEDist_one
    [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    {μ μ_delta : Measure (E × X)} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ_delta]
    {γ : Measure E} [IsProbabilityMeasure γ]
    {L L_star : ℝ≥0} (hL : L ≤ L_star) (hL_star : 1 ≤ L_star)
    {M : ℝ} (hM : 0 ≤ M)
    (hsupp_μ : ∀ᵐ p ∂μ, ‖p.1‖ ≤ M) (hsupp_delta : ∀ᵐ p ∂μ_delta, ‖p.1‖ ≤ M)
    (hW : TauCeti.wassersteinEDist 1 μ_delta μ ≠ ⊤)
    {D_opt D_delta : E × X → E}
    (hD_opt : D_opt ∈ lipschitzDenoiserClass L M)
    (hD_delta : D_delta ∈ lipschitzDenoiserClass L_star M)
    (hmin_opt : ∀ D : E × X → E, D ∈ lipschitzDenoiserClass L_star M →
      denoisingLoss μ γ D_opt ≤ denoisingLoss μ γ D)
    (hmin_delta : ∀ D : E × X → E, D ∈ lipschitzDenoiserClass L_star M →
      denoisingLoss μ_delta γ D_delta ≤ denoisingLoss μ_delta γ D) :
    (∫ p, ∫ η, ‖D_delta (p.1 + η, p.2) - D_opt (p.1 + η, p.2)‖ ^ 2 ∂γ ∂μ) ≤
      16 * M * (L_star : ℝ) * (TauCeti.wassersteinEDist 1 μ_delta μ).toReal := by
  have hD_opt_star := lipschitzDenoiserClass_mono hL hD_opt
  have hi {D : E × X → E} (hD : D ∈ lipschitzDenoiserClass L_star M) :=
    integrable_denoisingLoss_prod_of_bounded γ hsupp_μ hD.1.continuous.measurable hD.2
  have hquad := denoisingLoss_sub_ge_norm_sub_sq (convex_lipschitzDenoiserClass L_star M)
    hD_opt_star hD_delta hmin_opt hD_opt_star.1.continuous.measurable
    hD_delta.1.continuous.measurable (hi hD_opt_star) (hi hD_delta)
  have hW1 {D : E × X → E} (hD : D ∈ lipschitzDenoiserClass L_star M) :=
    abs_denoisingLoss_sub_le_wassersteinEDist_one (γ := γ) hL_star hM hsupp_μ hsupp_delta hW hD
  linarith [hmin_delta D_opt hD_opt_star, (le_abs_self _).trans (hW1 hD_delta),
    (neg_le_abs _).trans (hW1 hD_opt_star)]

/-- **Kirszbraun range-preserving extension for partially Lipschitz denoisers**: if $W$ is a real
inner product space, $E$ is a complete real Hilbert space, and $D_{\mathrm{opt}} : W \to E$ is
$L$-Lipschitz ($L \le L^\ast$) on a nonempty subset $A \subseteq W$ with $\|D_{\mathrm{opt}}(w)\|
\le M$ for all $w \in A$, then by Kirszbraun's extension theorem
(`LipschitzOnWith.exists_kirszbraun_extension_range_subset`), there exists a globally $L$-Lipschitz
(hence $L^\ast$-Lipschitz) map $\widehat{D} : W \to E$ agreeing with $D_{\mathrm{opt}}$ on $A$
and satisfying $\|\widehat{D}(w)\| \le M$ for all $w \in W$. -/
theorem exists_kirszbraun_denoiser_extension
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {A : Set W} (hA : A.Nonempty) {L L_star : ℝ≥0} (hL : L ≤ L_star)
    {M : ℝ} {D_opt : W → E} (hf : LipschitzOnWith L D_opt A)
    (hM : ∀ w ∈ A, ‖D_opt w‖ ≤ M) :
    ∃ D_hat : W → E, LipschitzWith L D_hat ∧ D_hat ∈ lipschitzDenoiserClass L_star M ∧
      EqOn D_hat D_opt A := by
  obtain ⟨D_hat, hD_hat_lip, hD_hat_eq, hD_hat_range⟩ :=
    hf.exists_kirszbraun_extension_range_subset hA
  have hsub_ball : closure (convexHull ℝ (D_opt '' A)) ⊆ Metric.closedBall (0 : E) M :=
    closure_minimal (convexHull_min (by
      rintro _ ⟨w, hwA, rfl⟩; simpa [Metric.mem_closedBall, dist_eq_norm] using hM w hwA)
      (convex_closedBall (0 : E) M)) Metric.isClosed_closedBall
  exact ⟨D_hat, hD_hat_lip, ⟨hD_hat_lip.weaken hL, fun w ↦ by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hsub_ball (hD_hat_range ⟨w, rfl⟩)⟩,
    hD_hat_eq⟩

private lemma dist_toLp_two_le [NormedAddCommGroup E] [NormedAddCommGroup X] (p q : E × X) :
    dist (WithLp.toLp 2 p) (WithLp.toLp 2 q) ≤ 2 * dist p q := by
  rw [dist_eq_norm]; refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [show WithLp.toLp 2 p - WithLp.toLp 2 q = WithLp.toLp 2 (p - q) from rfl,
    WithLp.prod_norm_sq_eq_of_L2]
  have h1 : ‖p.1 - q.1‖ ≤ dist p q := (dist_eq_norm p.1 q.1).symm.trans_le (le_max_left _ _)
  have h2 : ‖p.2 - q.2‖ ≤ dist p q := (dist_eq_norm p.2 q.2).symm.trans_le (le_max_right _ _)
  change ‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2 ≤ (2 * dist p q) ^ 2
  nlinarith [norm_nonneg (p.1 - q.1), norm_nonneg (p.2 - q.2), dist_nonneg (x := p) (y := q)]

private lemma lipschitzWith_comp_toLp_two [NormedAddCommGroup E] [NormedAddCommGroup X]
    {L : ℝ≥0} {D : WithLp 2 (E × X) → E} (hD : LipschitzWith L D) :
    LipschitzWith (2 * L) (fun p : E × X ↦ D (WithLp.toLp 2 p)) :=
  LipschitzWith.of_dist_le_mul fun p q ↦ by
    rw [NNReal.coe_mul, NNReal.coe_ofNat, mul_comm 2 (L : ℝ), mul_assoc]
    exact (hD.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (dist_toLp_two_le p q) L.coe_nonneg)

/-- Pointwise tail-difference estimate for two denoisers agreeing on $A$ and bounded by $M$:
when $\|u\| \le M$, $\|D_1(w) - u\|^2$ and $\|D_2(w) - u\|^2$ differ by at most
$4 M^2 \cdot \mathbf{1}_{A^c}(w)$. -/
theorem abs_denoiser_sq_sub_le_four_mul_sq_indicator_compl
    [NormedAddCommGroup E] {W : Type*} {A : Set W} {D₁ D₂ : W → E} {M : ℝ}
    (hD₁ : ∀ w, ‖D₁ w‖ ≤ M) (hD₂ : ∀ w, ‖D₂ w‖ ≤ M) (heq : EqOn D₁ D₂ A)
    {u : E} (hu : ‖u‖ ≤ M) (w : W) :
    |‖D₁ w - u‖ ^ 2 - ‖D₂ w - u‖ ^ 2| ≤ 4 * M ^ 2 * Aᶜ.indicator 1 w := by
  by_cases hw : w ∈ A
  · simp [heq hw, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hw)]
  · rw [Set.indicator_of_mem hw, Pi.one_apply, mul_one]
    have hsq : ∀ {D : W → E}, (∀ w, ‖D w‖ ≤ M) → ‖D w - u‖ ^ 2 ≤ 4 * M ^ 2 := fun {D} hD ↦ by
      have hle : ‖D w - u‖ ≤ M + M := (norm_sub_le _ _).trans (add_le_add (hD w) hu)
      nlinarith [norm_nonneg (D w - u)]
    rw [abs_le]
    constructor <;> linarith [hsq hD₁, hsq hD₂, sq_nonneg ‖D₁ w - u‖, sq_nonneg ‖D₂ w - u‖]

private lemma abs_denoisingLoss_eqOn_tail_le
    [NormedAddCommGroup X] [MeasurableSpace X] [SecondCountableTopology X]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure (E × X)} [IsProbabilityMeasure μ] (γ : Measure E) [IsProbabilityMeasure γ]
    {A : Set (WithLp 2 (E × X))} (hA_meas : MeasurableSet A) {M : ℝ}
    (hsupp : ∀ᵐ p ∂μ, ‖p.1‖ ≤ M) {D₁ D₂ : WithLp 2 (E × X) → E}
    (hD₁_m : Measurable D₁) (hD₂_m : Measurable D₂)
    (hD₁_b : ∀ w, ‖D₁ w‖ ≤ M) (hD₂_b : ∀ w, ‖D₂ w‖ ≤ M) (heq : EqOn D₁ D₂ A) :
    |denoisingLoss μ γ (fun p ↦ D₁ (WithLp.toLp 2 p)) -
        denoisingLoss μ γ (fun p ↦ D₂ (WithLp.toLp 2 p))| ≤
      4 * M ^ 2 * (noisedJointMeasure μ γ).real Aᶜ := by
  let T : (E × X) × E → WithLp 2 (E × X) := fun q ↦ WithLp.toLp 2 (q.1.1 + q.2, q.1.2)
  have hT_meas : Measurable T := by fun_prop
  have hi (D : WithLp 2 (E × X) → E) (hm : Measurable D) (hb : ∀ w, ‖D w‖ ≤ M) :=
    integrable_denoisingLoss_prod_of_bounded γ hsupp (D := fun p ↦ D (WithLp.toLp 2 p))
      (hm.comp (WithLp.measurable_toLp 2 (E × X))) fun _ ↦ hb _
  have h1 := hi D₁ hD₁_m hD₁_b; have h2 := hi D₂ hD₂_m hD₂_b
  have hind_int : Integrable (Aᶜ.indicator (1 : WithLp 2 (E × X) → ℝ))
      (noisedJointMeasure μ γ) := (integrable_const (1 : ℝ)).indicator hA_meas.compl
  rw [denoisingLoss_def, denoisingLoss_def, ← integral_prod _ h1, ← integral_prod _ h2,
    ← integral_sub h1 h2]
  calc |∫ q, (‖D₁ (T q) - q.1.1‖ ^ 2 - ‖D₂ (T q) - q.1.1‖ ^ 2) ∂(μ.prod γ)|
      ≤ ∫ q, |‖D₁ (T q) - q.1.1‖ ^ 2 - ‖D₂ (T q) - q.1.1‖ ^ 2| ∂(μ.prod γ) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ q, (4 * M ^ 2 * Aᶜ.indicator 1 (T q)) ∂(μ.prod γ) :=
        integral_mono_ae (h1.sub h2).norm ((hind_int.comp_measurable hT_meas).const_mul _)
          ((Measure.quasiMeasurePreserving_fst.ae hsupp).mono fun q hq ↦
            abs_denoiser_sq_sub_le_four_mul_sq_indicator_compl hD₁_b hD₂_b heq hq (T q))
    _ = 4 * M ^ 2 * ∫ w, Aᶜ.indicator (1 : WithLp 2 (E × X) → ℝ) w ∂(noisedJointMeasure μ γ) :=
        by rw [integral_const_mul, noisedJointMeasure_def,
          ← integral_map hT_meas.aemeasurable hind_int.aestronglyMeasurable]
    _ = 4 * M ^ 2 * (noisedJointMeasure μ γ).real Aᶜ := by rw [integral_indicator_one hA_meas.compl]

/-- **Wasserstein-1 stability of constrained denoisers under local Lipschitz regularity**: when
$D_{\mathrm{opt}} : \mathrm{WithLp}\ 2\ (E \times X) \to E$ is measurable, bounded in norm by $M$,
and $L$-Lipschitz ($L \le L^\ast$, $L^\ast \ge 1$) on a nonempty measurable subset
$A \subseteq \mathrm{WithLp}\ 2\ (E \times X)$, Kirszbraun's extension theorem extends
$D_{\mathrm{opt}}|_A$ to $\widehat{D} \in \mathrm{lipschitzDenoiserClass}\ L^\ast\ M$ agreeing
with $D_{\mathrm{opt}}$ on $A$, and any constrained minimizer
$D^\Delta \in \mathrm{lipschitzDenoiserClass}\ L^\ast\ M$ of $\mathcal{J}_{\mu^\Delta}$ satisfies
$$\mathbb{E}_{(u, \bar{u}) \sim \mu} \mathbb{E}_{\eta \sim \gamma}
  [\|D^\Delta(u + \eta, \bar{u}) - D_{\mathrm{opt}}(u + \eta, \bar{u})\|^2] \le
  24 M L^\ast W_1(\mu^\Delta, \mu) +
  4 M^2 (\mu_\sigma.\mathrm{real}(A^c) + (\mu^\Delta_\sigma).\mathrm{real}(A^c)).$$ -/
theorem constrainedDenoiser_l2_error_le_of_lipschitzOnWith
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {μ μ_delta : Measure (E × X)} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ_delta]
    {γ : Measure E} [IsProbabilityMeasure γ]
    {A : Set (WithLp 2 (E × X))} (hA : A.Nonempty) (hA_meas : MeasurableSet A)
    {L L_star : ℝ≥0} (hL : L ≤ L_star) (hL_star : 1 ≤ L_star)
    {M : ℝ} (hM : 0 ≤ M)
    (hsupp_μ : ∀ᵐ p ∂μ, ‖p.1‖ ≤ M) (hsupp_delta : ∀ᵐ p ∂μ_delta, ‖p.1‖ ≤ M)
    (hW : TauCeti.wassersteinEDist 1 μ_delta μ ≠ ⊤)
    {D_opt D_delta : WithLp 2 (E × X) → E}
    (hD_opt_meas : Measurable D_opt) (hf : LipschitzOnWith L D_opt A)
    (hM_opt : ∀ w, ‖D_opt w‖ ≤ M)
    (hD_delta : D_delta ∈ lipschitzDenoiserClass L_star M)
    (hmin_opt : ∀ D : E × X → E, Measurable D → (∀ p, ‖D p‖ ≤ M) →
      denoisingLoss μ γ (fun p ↦ D_opt (WithLp.toLp 2 p)) ≤ denoisingLoss μ γ D)
    (hmin_delta : ∀ D ∈ lipschitzDenoiserClass (Y := WithLp 2 (E × X)) L_star M,
      denoisingLoss μ_delta γ (fun p ↦ D_delta (WithLp.toLp 2 p)) ≤
        denoisingLoss μ_delta γ (fun p ↦ D (WithLp.toLp 2 p))) :
    (∫ p, ∫ η, ‖D_delta (WithLp.toLp 2 (p.1 + η, p.2)) -
        D_opt (WithLp.toLp 2 (p.1 + η, p.2))‖ ^ 2 ∂γ ∂μ) ≤
      24 * M * (L_star : ℝ) * (TauCeti.wassersteinEDist 1 μ_delta μ).toReal +
        4 * M ^ 2 * ((noisedJointMeasure μ γ).real Aᶜ +
          (noisedJointMeasure μ_delta γ).real Aᶜ) := by
  obtain ⟨D_hat, _, hD_hat_class, hD_hat_eq⟩ :=
    exists_kirszbraun_denoiser_extension hA hL hf (fun w _ ↦ hM_opt w)
  have hK_conv : Convex ℝ {D : E × X → E | Measurable D ∧ ∀ p, ‖D p‖ ≤ M} :=
    fun D₁ h1 D₂ h2 a b ha hb hab ↦ ⟨(h1.1.const_smul a).add (h2.1.const_smul b), fun p ↦ by
      simp only [Pi.add_apply, Pi.smul_apply]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      nlinarith [h1.2 p, h2.2 p]⟩
  have hm_opt : Measurable (fun p : E × X ↦ D_opt (WithLp.toLp 2 p)) :=
    hD_opt_meas.comp (WithLp.measurable_toLp 2 (E × X))
  have hm_del : Measurable (fun p : E × X ↦ D_delta (WithLp.toLp 2 p)) :=
    hD_delta.1.continuous.measurable.comp (WithLp.measurable_toLp 2 (E × X))
  have hquad := denoisingLoss_sub_ge_norm_sub_sq hK_conv
    (D_star := fun p ↦ D_opt (WithLp.toLp 2 p)) (D := fun p ↦ D_delta (WithLp.toLp 2 p))
    ⟨hm_opt, fun _ ↦ hM_opt _⟩ ⟨hm_del, fun _ ↦ hD_delta.2 _⟩ (fun D hD ↦ hmin_opt D hD.1 hD.2)
    hm_opt hm_del (integrable_denoisingLoss_prod_of_bounded γ hsupp_μ hm_opt fun _ ↦ hM_opt _)
    (integrable_denoisingLoss_prod_of_bounded γ hsupp_μ hm_del fun _ ↦ hD_delta.2 _)
  have hW1 {D : WithLp 2 (E × X) → E} (hD : D ∈ lipschitzDenoiserClass L_star M) :=
    abs_denoisingLoss_sub_le_wassersteinEDist_one_of_lip γ hM hsupp_μ hsupp_delta hW
      (⟨lipschitzWith_comp_toLp_two hD.1, fun _ ↦ hD.2 _⟩ :
        (fun p ↦ D (WithLp.toLp 2 p)) ∈ lipschitzDenoiserClass (2 * L_star) M)
  have htail {ρ : Measure (E × X)} [IsProbabilityMeasure ρ] (hρ : ∀ᵐ p ∂ρ, ‖p.1‖ ≤ M) :=
    abs_denoisingLoss_eqOn_tail_le γ hA_meas hρ
      hD_hat_class.1.continuous.measurable hD_opt_meas hD_hat_class.2 hM_opt hD_hat_eq
  have hL1 : (1 : ℝ) ≤ (L_star : ℝ) := by exact_mod_cast hL_star
  have hW_step : 4 * M * ((↑(2 * L_star) : ℝ) + 1) *
      (TauCeti.wassersteinEDist 1 μ_delta μ).toReal ≤
      12 * M * (L_star : ℝ) * (TauCeti.wassersteinEDist 1 μ_delta μ).toReal := by
    have : 0 ≤ M * (TauCeti.wassersteinEDist 1 μ_delta μ).toReal :=
      mul_nonneg hM ENNReal.toReal_nonneg
    push_cast; nlinarith
  linarith [hmin_delta D_hat hD_hat_class, ((le_abs_self _).trans (hW1 hD_delta)).trans hW_step,
    ((neg_le_abs _).trans (hW1 hD_hat_class)).trans hW_step,
    (le_abs_self _).trans (htail hsupp_μ), (le_abs_self _).trans (htail hsupp_delta),
    (neg_le_abs _).trans (htail hsupp_delta)]

private lemma continuous_gaussianWeight_pair [NormedAddCommGroup E] (σ : ℝ) :
    Continuous (fun p : E × E ↦ gaussianWeight σ p.1 p.2) := by
  simp_rw [gaussianWeight_def]; fun_prop

private lemma measurable_condOptimalDenoiser_pair
    [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (P : ProbabilityTheory.Kernel X E)
    [ProbabilityTheory.IsSFiniteKernel P] (σ : ℝ) :
    Measurable (fun q : E × X ↦ condOptimalDenoiser P σ q.1 q.2) := by
  let κ : ProbabilityTheory.Kernel (E × X) E := P.comap Prod.snd measurable_snd
  have hm_gw : StronglyMeasurable (fun q : (E × X) × E ↦ gaussianWeight σ q.2 q.1.1) :=
    ((continuous_gaussianWeight_pair σ).measurable.comp
      (measurable_snd.prodMk measurable_fst.fst)).stronglyMeasurable
  have hm1 : StronglyMeasurable (fun q : E × X ↦ ∫ u, gaussianWeight σ u q.1 • u ∂κ q) :=
    StronglyMeasurable.integral_kernel_prod_right (hm_gw.smul measurable_snd.stronglyMeasurable)
  have hm2 : StronglyMeasurable (fun q : E × X ↦ ∫ u, gaussianWeight σ u q.1 ∂κ q) :=
    StronglyMeasurable.integral_kernel_prod_right hm_gw
  have heq : (fun q : E × X ↦ condOptimalDenoiser P σ q.1 q.2) = fun q : E × X ↦
      (∫ u, gaussianWeight σ u q.1 ∂κ q)⁻¹ • ∫ u, gaussianWeight σ u q.1 • u ∂κ q :=
    funext fun q ↦ optimalDenoiser_eq_inv_partitionFun_smul (P q.2) σ q.1
  rw [heq]
  exact hm2.measurable.inv.smul hm1.measurable

private lemma ae_condKernel_norm_le
    [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure (E × X)} [IsProbabilityMeasure μ] {M : ℝ} (hsupp : ∀ᵐ p ∂μ, ‖p.1‖ ≤ M) :
    ∀ᵐ x ∂(μ.map Prod.swap).fst, ∀ᵐ u ∂(μ.map Prod.swap).condKernel x, ‖u‖ ≤ M := by
  have hsw : ∀ᵐ r : X × E ∂(μ.map Prod.swap), ‖r.2‖ ≤ M :=
    (ae_map_iff measurable_swap.aemeasurable
      (measurableSet_le measurable_snd.norm measurable_const)).mpr hsupp
  rw [← (μ.map Prod.swap).disintegrate (μ.map Prod.swap).condKernel] at hsw
  exact Measure.ae_ae_of_ae_compProd hsw

private lemma ae_snd_mem_of_ae_fst_swap
    [MeasurableSpace X] [MeasurableSpace E] (μ : Measure (E × X))
    {G : Set X} (hG_meas : MeasurableSet G) (hG : ∀ᵐ x ∂(μ.map Prod.swap).fst, x ∈ G) :
    ∀ᵐ p ∂μ, p.2 ∈ G := by
  rw [Measure.fst_map_swap] at hG
  exact (ae_map_iff measurable_snd.aemeasurable hG_meas).mp hG

/-- **Conditional Proposition `prop:denoiser-est` (`06SL.tex` lines 1088–1107)**: for joint
probability laws $\mu, \mu^\Delta$ on $E \times X$ supported in $\{\|u\| \le M\}$ ($0 \le M$),
$W_1(\mu^\Delta, \mu) < \infty$, nondegenerate Gaussian noise $\gamma = \mathcal{N}(0, \sigma^2 I)$
($\sigma \ne 0$), and the explicit Bayes-optimal conditional denoiser
$D_{\mathrm{opt}}(w, \bar{u}) = \mathrm{condOptimalDenoiser}\ P\ \sigma\ w\ \bar{u}$ where
$P = (\mu.\mathrm{map}\ \mathrm{swap}).\mathrm{condKernel}$, if $D_{\mathrm{opt}}$ is
$L$-Lipschitz ($L \le L^\ast$, $L^\ast \ge 1$) and
$D^\Delta \in \mathrm{lipschitzDenoiserClass}\ L^\ast\ M$ minimizes $\mathcal{J}_{\mu^\Delta}$
over $\mathrm{lipschitzDenoiserClass}\ L^\ast\ M$, then
$$\mathbb{E}_{(u, \bar{u}) \sim \mu} \mathbb{E}_{\eta \sim \gamma}
  [\|D^\Delta(u + \eta, \bar{u}) - D_{\mathrm{opt}}(u + \eta, \bar{u})\|^2] \le
  16 M L^\ast W_1(\mu^\Delta, \mu).$$ -/
theorem prop_denoiser_est_conditional
    [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ μ_delta : Measure (E × X)} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ_delta]
    {L L_star : ℝ≥0} (hL : L ≤ L_star) (hL_star : 1 ≤ L_star) {M : ℝ} (hM : 0 ≤ M)
    (hsupp_μ : ∀ᵐ p ∂μ, ‖p.1‖ ≤ M) (hsupp_delta : ∀ᵐ p ∂μ_delta, ‖p.1‖ ≤ M)
    (hW : TauCeti.wassersteinEDist 1 μ_delta μ ≠ ⊤) {σ : ℝ} (hσ : σ ≠ 0)
    (hD_opt_lip : LipschitzWith L
      (fun q : E × X ↦ condOptimalDenoiser (μ.map Prod.swap).condKernel σ q.1 q.2))
    {D_delta : E × X → E} (hD_delta : D_delta ∈ lipschitzDenoiserClass L_star M)
    (hmin_delta : ∀ D : E × X → E, D ∈ lipschitzDenoiserClass L_star M →
      denoisingLoss μ_delta (gaussianNoiseMeasure E σ) D_delta ≤
        denoisingLoss μ_delta (gaussianNoiseMeasure E σ) D) :
    let P := (μ.map Prod.swap).condKernel
    let D_opt : E × X → E := fun q ↦ condOptimalDenoiser P σ q.1 q.2
    (∫ p, ∫ η, ‖D_delta (p.1 + η, p.2) - D_opt (p.1 + η, p.2)‖ ^ 2
        ∂gaussianNoiseMeasure E σ ∂μ) ≤
      16 * M * (L_star : ℝ) * (TauCeti.wassersteinEDist 1 μ_delta μ).toReal := by
  intro P D_opt
  let γ := gaussianNoiseMeasure E σ
  let D_opt_c : E × X → E := fun q ↦ radialClamp M (D_opt q)
  have hD_opt_meas : Measurable D_opt := measurable_condOptimalDenoiser_pair P σ
  have hD_opt_c_lip : LipschitzWith L D_opt_c := by
    intro p q
    have h1 := ((lipschitzWith_radialClamp hM).comp hD_opt_lip) p q
    simp only [Function.comp_apply, one_mul] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ zero_le)
    change max (edist p.1 q.1) (edist p.2 q.2) ≤ edist p q
    rw [edist_dist, edist_dist, edist_dist, Prod.dist_eq]
    exact max_le (ENNReal.ofReal_le_ofReal (le_max_left _ _))
      (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  have hD_opt_c_class : D_opt_c ∈ lipschitzDenoiserClass L M :=
    ⟨hD_opt_c_lip, fun q ↦ norm_radialClamp_le hM (D_opt q)⟩
  have hP_ae := ae_condKernel_norm_le hsupp_μ
  let G : Set X := {x : X | ∀ᵐ u ∂P x, ‖u‖ ≤ M}
  have hG_meas : MeasurableSet G := by
    have hsm : Measurable (fun x : X ↦ (P x) {u : E | ¬ ‖u‖ ≤ M}) :=
      (Measure.measurable_coe (by measurability : MeasurableSet {u : E | ¬ ‖u‖ ≤ M})).comp
        P.measurable
    have hG_eq : G = {x : X | (P x) {u : E | ¬ ‖u‖ ≤ M} = 0} :=
      Set.ext fun x ↦ ae_iff
    rw [hG_eq]
    exact hsm (measurableSet_singleton 0)
  have hμ_snd : ∀ᵐ p ∂μ, p.2 ∈ G := ae_snd_mem_of_ae_fst_swap μ hG_meas hP_ae
  have hDc_eq_on_G : ∀ p : E × X, p.2 ∈ G → ∀ w : E, D_opt_c (w, p.2) = D_opt (w, p.2) :=
    fun p hp w ↦ radialClamp_eq_self (norm_condOptimalDenoiser_le_of_ae_norm_le P p.2 hM hp σ w)
  have hloss_eq : denoisingLoss μ γ D_opt_c = denoisingLoss μ γ D_opt := by
    rw [denoisingLoss_def, denoisingLoss_def]
    refine integral_congr_ae (hμ_snd.mono fun p hp ↦ integral_congr_ae (ae_of_all _ fun η ↦ ?_))
    dsimp only
    rw [hDc_eq_on_G p hp (p.1 + η)]
  have hμ2 : Integrable (fun p : E × X ↦ ‖p.1‖ ^ 2) μ :=
    Integrable.of_bound (measurable_fst.norm.pow_const 2).aestronglyMeasurable (M ^ 2)
      (hsupp_μ.mono fun p hp ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) hp 2)
  have hmin_opt : ∀ D : E × X → E, D ∈ lipschitzDenoiserClass L_star M →
      denoisingLoss μ γ D_opt_c ≤ denoisingLoss μ γ D := fun D hD ↦ by
    rw [hloss_eq]
    exact (lem_Dformula_cond hμ2 hσ hD.1.continuous.measurable
      (integrable_denoisingLoss_prod_of_bounded γ hsupp_μ hD.1.continuous.measurable hD.2)).2
  have hbound := constrainedDenoiser_l2_error_le_wassersteinEDist_one
    hL hL_star hM hsupp_μ hsupp_delta hW hD_opt_c_class hD_delta hmin_opt hmin_delta
  have hlhs_eq :
      (∫ p, ∫ η, ‖D_delta (p.1 + η, p.2) - D_opt (p.1 + η, p.2)‖ ^ 2 ∂γ ∂μ) =
        ∫ p, ∫ η, ‖D_delta (p.1 + η, p.2) - D_opt_c (p.1 + η, p.2)‖ ^ 2 ∂γ ∂μ := by
    refine integral_congr_ae (hμ_snd.mono fun p hp ↦ integral_congr_ae (ae_of_all _ fun η ↦ ?_))
    dsimp only
    rw [hDc_eq_on_G p hp (p.1 + η)]
  exact hlhs_eq.trans_le hbound

/-- **Conditional Proposition `prop:denoiser-est2` (`06SL.tex` lines 1462–1481)**: for joint
probability laws $\mu, \mu^\Delta$ on $E \times X$ supported in $\{\|u\| \le M\}$ ($0 \le M$),
$W_1(\mu^\Delta, \mu) < \infty$, nondegenerate Gaussian noise $\gamma = \mathcal{N}(0, \sigma^2 I)$
($\sigma \ne 0$), and the explicit Bayes-optimal conditional denoiser
$D_{\mathrm{opt}}(w) = \mathrm{condOptimalDenoiser}\ P\ \sigma\ w_1\ w_2$ where
$P = (\mu.\mathrm{map}\ \mathrm{swap}).\mathrm{condKernel}$, if $D_{\mathrm{opt}}$ is
$L$-Lipschitz ($L \le L^\ast$, $L^\ast \ge 1$) on a nonempty measurable set
$A \subseteq \mathrm{WithLp}\ 2\ (E \times X)$ and
$D^\Delta \in \mathrm{lipschitzDenoiserClass}\ L^\ast\ M$ minimizes $\mathcal{J}_{\mu^\Delta}$
over $\mathrm{lipschitzDenoiserClass}\ L^\ast\ M$, then
$$\mathbb{E}_{(u, \bar{u}) \sim \mu} \mathbb{E}_{\eta \sim \gamma}
  [\|D^\Delta(u + \eta, \bar{u}) - D_{\mathrm{opt}}(u + \eta, \bar{u})\|^2] \le
  24 M L^\ast W_1(\mu^\Delta, \mu) +
  4 M^2 (\mu_\sigma.\mathrm{real}(A^c) + (\mu^\Delta_\sigma).\mathrm{real}(A^c)).$$ -/
theorem prop_denoiser_est2_conditional
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ μ_delta : Measure (E × X)} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ_delta]
    {A : Set (WithLp 2 (E × X))} (hA : A.Nonempty) (hA_meas : MeasurableSet A)
    {L L_star : ℝ≥0} (hL : L ≤ L_star) (hL_star : 1 ≤ L_star) {M : ℝ} (hM : 0 ≤ M)
    (hsupp_μ : ∀ᵐ p ∂μ, ‖p.1‖ ≤ M) (hsupp_delta : ∀ᵐ p ∂μ_delta, ‖p.1‖ ≤ M)
    (hW : TauCeti.wassersteinEDist 1 μ_delta μ ≠ ⊤) {σ : ℝ} (hσ : σ ≠ 0)
    (hD_opt_lip : LipschitzOnWith L
      (fun w : WithLp 2 (E × X) ↦
        condOptimalDenoiser (μ.map Prod.swap).condKernel σ w.ofLp.1 w.ofLp.2) A)
    {D_delta : WithLp 2 (E × X) → E} (hD_delta : D_delta ∈ lipschitzDenoiserClass L_star M)
    (hmin_delta : ∀ D ∈ lipschitzDenoiserClass (Y := WithLp 2 (E × X)) L_star M,
      denoisingLoss μ_delta (gaussianNoiseMeasure E σ) (fun p ↦ D_delta (WithLp.toLp 2 p)) ≤
        denoisingLoss μ_delta (gaussianNoiseMeasure E σ) (fun p ↦ D (WithLp.toLp 2 p))) :
    let P := (μ.map Prod.swap).condKernel
    let D_opt : WithLp 2 (E × X) → E := fun w ↦ condOptimalDenoiser P σ w.ofLp.1 w.ofLp.2
    (∫ p, ∫ η, ‖D_delta (WithLp.toLp 2 (p.1 + η, p.2)) -
        D_opt (WithLp.toLp 2 (p.1 + η, p.2))‖ ^ 2 ∂gaussianNoiseMeasure E σ ∂μ) ≤
      24 * M * (L_star : ℝ) * (TauCeti.wassersteinEDist 1 μ_delta μ).toReal +
        4 * M ^ 2 * ((noisedJointMeasure μ (gaussianNoiseMeasure E σ)).real Aᶜ +
          (noisedJointMeasure μ_delta (gaussianNoiseMeasure E σ)).real Aᶜ) := by
  intro P D_opt
  let γ := gaussianNoiseMeasure E σ
  let D_opt_c : WithLp 2 (E × X) → E := fun w ↦ radialClamp M (D_opt w)
  have hD_opt_meas : Measurable D_opt :=
    (measurable_condOptimalDenoiser_pair P σ).comp (WithLp.measurable_ofLp 2 (E × X))
  have hD_opt_c_meas : Measurable D_opt_c := (measurable_radialClamp hM).comp hD_opt_meas
  have hD_opt_c_lip : LipschitzOnWith L D_opt_c A := by
    dsimp only [D_opt_c, D_opt, P]
    simpa [Function.comp_def] using (lipschitzWith_radialClamp hM).comp_lipschitzOnWith hD_opt_lip
  have hM_opt_c : ∀ w, ‖D_opt_c w‖ ≤ M := fun w ↦ norm_radialClamp_le hM (D_opt w)
  have hP_ae := ae_condKernel_norm_le hsupp_μ
  let G : Set X := {x : X | ∀ᵐ u ∂P x, ‖u‖ ≤ M}
  have hG_meas : MeasurableSet G := by
    have hsm : Measurable (fun x : X ↦ (P x) {u : E | ¬ ‖u‖ ≤ M}) :=
      (Measure.measurable_coe (by measurability : MeasurableSet {u : E | ¬ ‖u‖ ≤ M})).comp
        P.measurable
    have hG_eq : G = {x : X | (P x) {u : E | ¬ ‖u‖ ≤ M} = 0} :=
      Set.ext fun x ↦ ae_iff
    rw [hG_eq]
    exact hsm (measurableSet_singleton 0)
  have hμ_snd : ∀ᵐ p ∂μ, p.2 ∈ G := ae_snd_mem_of_ae_fst_swap μ hG_meas hP_ae
  have hDc_eq_on_G : ∀ p : E × X, p.2 ∈ G → ∀ w : E,
      D_opt_c (WithLp.toLp 2 (w, p.2)) = D_opt (WithLp.toLp 2 (w, p.2)) :=
    fun p hp w ↦ radialClamp_eq_self (norm_condOptimalDenoiser_le_of_ae_norm_le P p.2 hM hp σ w)
  have hloss_eq : denoisingLoss μ γ (fun p ↦ D_opt_c (WithLp.toLp 2 p)) =
      denoisingLoss μ γ (fun p ↦ D_opt (WithLp.toLp 2 p)) := by
    rw [denoisingLoss_def, denoisingLoss_def]
    refine integral_congr_ae (hμ_snd.mono fun p hp ↦ integral_congr_ae (ae_of_all _ fun η ↦ ?_))
    dsimp only
    rw [hDc_eq_on_G p hp (p.1 + η)]
  have hμ2 : Integrable (fun p : E × X ↦ ‖p.1‖ ^ 2) μ :=
    Integrable.of_bound (measurable_fst.norm.pow_const 2).aestronglyMeasurable (M ^ 2)
      (hsupp_μ.mono fun p hp ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) hp 2)
  have hmin_opt : ∀ D : E × X → E, Measurable D → (∀ p, ‖D p‖ ≤ M) →
      denoisingLoss μ γ (fun p ↦ D_opt_c (WithLp.toLp 2 p)) ≤ denoisingLoss μ γ D :=
    fun D hDm hDb ↦ by
      rw [hloss_eq]
      exact (lem_Dformula_cond hμ2 hσ hDm
        (integrable_denoisingLoss_prod_of_bounded γ hsupp_μ hDm hDb)).2
  have hbound := constrainedDenoiser_l2_error_le_of_lipschitzOnWith hA hA_meas hL hL_star hM
    hsupp_μ hsupp_delta hW hD_opt_c_meas hD_opt_c_lip hM_opt_c hD_delta hmin_opt hmin_delta
  have hlhs_eq :
      (∫ p, ∫ η, ‖D_delta (WithLp.toLp 2 (p.1 + η, p.2)) -
          D_opt (WithLp.toLp 2 (p.1 + η, p.2))‖ ^ 2 ∂γ ∂μ) =
        ∫ p, ∫ η, ‖D_delta (WithLp.toLp 2 (p.1 + η, p.2)) -
          D_opt_c (WithLp.toLp 2 (p.1 + η, p.2))‖ ^ 2 ∂γ ∂μ := by
    refine integral_congr_ae (hμ_snd.mono fun p hp ↦ integral_congr_ae (ae_of_all _ fun η ↦ ?_))
    dsimp only
    rw [hDc_eq_on_G p hp (p.1 + η)]
  exact hlhs_eq.trans_le hbound

/-- **Unconditional Proposition `prop:denoiser-est` (`06SL.tex` lines 1088–1107)**: in the
unconditional setting with nondegenerate Gaussian noise $\gamma = \mathcal{N}(0, \sigma^2 I)$
($\sigma \ne 0$) and $\nu, \nu^\Delta$ supported on $\{\|u\| \le M\}$, if
$D_{\mathrm{opt}} = \mathrm{optimalDenoiser}\ \nu\ \sigma$ is $L$-Lipschitz ($L \le L^\ast$,
$L^\ast \ge 1$) and $D^\Delta : E \to E$ minimizes $\mathcal{J}_{\mathrm{uncond}}^{\nu^\Delta}$
over unconstrained $L^\ast$-Lipschitz denoisers (with no norm-bound assumption on $D^\Delta$), then
radial clamping enforces $\|D^\Delta(w)\| \le M$ everywhere
(`uncondDenoisingLoss_radialClamp_strict_lt`) and `lem_Dformula` yields
$$\mathbb{E}_{u \sim \nu}\mathbb{E}_{\eta \sim \gamma}
  [\|D^\Delta(u + \eta) - D_{\mathrm{opt}}(u + \eta)\|^2] \le
  16 M L^\ast W_1(\nu^\Delta, \nu).$$ -/
theorem prop_denoiser_est_unconditional [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ν ν_delta : Measure E} [IsProbabilityMeasure ν] [IsProbabilityMeasure ν_delta]
    {L L_star : ℝ≥0} (hL : L ≤ L_star) (hL_star : 1 ≤ L_star) {M : ℝ} (hM : 0 ≤ M)
    (hsupp_ν : ∀ᵐ u ∂ν, ‖u‖ ≤ M) (hsupp_delta : ∀ᵐ u ∂ν_delta, ‖u‖ ≤ M)
    (hW : TauCeti.wassersteinEDist 1 ν_delta ν ≠ ⊤) {σ : ℝ} (hσ : σ ≠ 0)
    (hD_opt_lip : LipschitzWith L (optimalDenoiser ν σ))
    {D_delta : E → E} (hD_delta_lip : LipschitzWith L_star D_delta)
    (hmin_delta : ∀ D : E → E, LipschitzWith L_star D →
      uncondDenoisingLoss ν_delta (gaussianNoiseMeasure E σ) D_delta ≤
        uncondDenoisingLoss ν_delta (gaussianNoiseMeasure E σ) D) :
    (∫ u, ∫ η, ‖D_delta (u + η) - optimalDenoiser ν σ (u + η)‖ ^ 2
        ∂gaussianNoiseMeasure E σ ∂ν) ≤
      16 * M * (L_star : ℝ) * (TauCeti.wassersteinEDist 1 ν_delta ν).toReal := by
  let γ := gaussianNoiseMeasure E σ
  have hD_opt_bound : ∀ w : E, ‖optimalDenoiser ν σ w‖ ≤ M :=
    norm_optimalDenoiser_le_of_ae_norm_le hM hsupp_ν σ
  have hD_delta_bound : ∀ w : E, ‖D_delta w‖ ≤ M := by
    by_contra! hw₀
    have hlt := uncondDenoisingLoss_radialClamp_strict_lt hM hsupp_delta hσ
      hD_delta_lip.continuous (integrable_sq_denoiser_of_lipschitzWith hsupp_delta σ hD_delta_lip)
      hw₀
    exact hlt.not_ge (hmin_delta (radialClamp M ∘ D_delta)
      (by simpa using (lipschitzWith_radialClamp hM).comp hD_delta_lip))
  have hν2 : Integrable (fun u : E ↦ ‖u‖ ^ 2) ν := Integrable.of_bound
    (continuous_id.norm.pow 2).aestronglyMeasurable (M ^ 2) (hsupp_ν.mono fun u hu ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) hu 2)
  have hquad := (lem_Dformula hν2 hσ hD_delta_lip.continuous.measurable
    (integrable_sq_denoiser_of_lipschitzWith hsupp_ν σ hD_delta_lip)).1
  let ι : E → E × Unit := fun u ↦ (u, ())
  let μ := ν.map ι; let μ_delta := ν_delta.map ι
  have hι_lip : LipschitzWith 1 ι :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by simp [ι, Prod.dist_eq]
  have hι_meas : Measurable ι := by fun_prop
  have hW_map : TauCeti.wassersteinEDist 1 μ_delta μ ≤ TauCeti.wassersteinEDist 1 ν_delta ν := by
    simpa using TauCeti.wassersteinEDist_map_le_mul measurable_edist hι_meas hι_lip ν_delta ν
  have hW_prod : TauCeti.wassersteinEDist 1 μ_delta μ ≠ ⊤ := ne_top_of_le_ne_top hW hW_map
  have hsupp_prod : ∀ {ρ : Measure E}, (∀ᵐ u ∂ρ, ‖u‖ ≤ M) → ∀ᵐ p ∂(ρ.map ι), ‖p.1‖ ≤ M :=
    fun {ρ} hρ ↦ (ae_map_iff hι_meas.aemeasurable (measurableSet_le
      measurable_fst.norm measurable_const)).mpr (by simpa [ι] using hρ)
  have hloss_eq : ∀ (ρ : Measure E) (D : E → E), Continuous D →
      uncondDenoisingLoss ρ γ D = denoisingLoss (ρ.map ι) γ (fun p ↦ D p.1) := fun ρ D hDc ↦ by
    have hsm : StronglyMeasurable (fun p : E × Unit ↦ ∫ η, ‖D (p.1 + η) - p.1‖ ^ 2 ∂γ) :=
      StronglyMeasurable.integral_prod_right
        ((hDc.comp (continuous_fst.fst.add continuous_snd)).sub continuous_fst.fst
          |>.norm.pow 2).stronglyMeasurable
    rw [denoisingLoss_def, uncondDenoisingLoss_def,
      integral_map hι_meas.aemeasurable hsm.aestronglyMeasurable]
  have hprod_class : ∀ {K : ℝ≥0} {D : E → E}, LipschitzWith K D → (∀ w, ‖D w‖ ≤ M) →
      (fun p : E × Unit ↦ D p.1) ∈ lipschitzDenoiserClass (Y := E × Unit) K M :=
    fun hDL hDb ↦ ⟨LipschitzWith.of_dist_le_mul fun p q ↦ (hDL.dist_le_mul p.1 q.1).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (NNReal.coe_nonneg _)), fun _ ↦ hDb _⟩
  have hW1 {K : ℝ≥0} {D : E → E} (hDL : LipschitzWith K D) (hKL : K ≤ L_star)
      (hDb : ∀ w, ‖D w‖ ≤ M) := by
    have h := abs_denoisingLoss_sub_le_wassersteinEDist_one (γ := γ) hL_star hM
      (hsupp_prod hsupp_ν) (hsupp_prod hsupp_delta) hW_prod (hprod_class (hDL.weaken hKL) hDb)
    rwa [← hloss_eq ν D hDL.continuous, ← hloss_eq ν_delta D hDL.continuous] at h
  have h8 : 8 * M * (L_star : ℝ) * (TauCeti.wassersteinEDist 1 μ_delta μ).toReal ≤
      8 * M * (L_star : ℝ) * (TauCeti.wassersteinEDist 1 ν_delta ν).toReal := by
    have := ENNReal.toReal_mono hW hW_map; gcongr
  linarith [hmin_delta (optimalDenoiser ν σ) (hD_opt_lip.weaken hL),
    ((le_abs_self _).trans (hW1 hD_delta_lip le_rfl hD_delta_bound)).trans h8,
    ((neg_le_abs _).trans (hW1 hD_opt_lip hL hD_opt_bound)).trans h8]

/-- **Counterexample to the conditional uniqueness/boundedness step (`06SL.tex` line 1814 in
`arXiv:2409.18359v1`)**: for any candidate constant $C \in \mathbb{R}$, set $a = |C| + 2 > 1$,
$E = X = \mathbb{R}$, $M = 1$, $L^\ast = 1$, $\gamma = \mathcal{N}(0, 1)$,
$\mu^\Delta = \delta_{(0, 0)}$, $\mu = \delta_{(0, a)}$, $D_{\mathrm{opt}} = 0$ (which agrees with
`condOptimalDenoiser` everywhere for $P(\cdot \mid \bar{u}) = \delta_0$), and
$D^\Delta(w, x) = x$. Both measures are supported in $\{|u| \le 1\}$,
$D_{\mathrm{opt}} \in \mathrm{lipschitzDenoiserClass}\ 1\ 1$ minimizes $\mathcal{J}_\mu$, and
$D^\Delta$ is $1$-Lipschitz and minimizes $\mathcal{J}_{\mu^\Delta}$ over all $1$-Lipschitz
denoisers with zero loss, yet $\|D^\Delta(0, a)\| = a > 1$ and the $\mu$-$L^2$ error $a^2$ strictly
exceeds $C L^\ast W_1(\mu^\Delta, \mu) = C a$. -/
theorem prop_denoiser_est_conditional_erratum_counterexample (C : ℝ) :
    let a : ℝ := |C| + 2
    let μ_delta : Measure (ℝ × ℝ) := Measure.dirac ((0 : ℝ), (0 : ℝ))
    let μ : Measure (ℝ × ℝ) := Measure.dirac ((0 : ℝ), a)
    let γ : Measure ℝ := gaussianNoiseMeasure ℝ 1
    let D_opt : ℝ × ℝ → ℝ := fun _ ↦ 0
    let D_delta : ℝ × ℝ → ℝ := fun p ↦ p.2
    (∀ᵐ p ∂μ, ‖p.1‖ ≤ (1 : ℝ)) ∧
    (∀ᵐ p ∂μ_delta, ‖p.1‖ ≤ (1 : ℝ)) ∧
    (∀ w x : ℝ, D_opt (w, x) = condOptimalDenoiser (fun _ : ℝ ↦ Measure.dirac (0 : ℝ)) 1 w x) ∧
    D_opt ∈ lipschitzDenoiserClass 1 1 ∧
    (∀ D : ℝ × ℝ → ℝ, denoisingLoss μ γ D_opt ≤ denoisingLoss μ γ D) ∧
    LipschitzWith 1 D_delta ∧
    (∀ D : ℝ × ℝ → ℝ, LipschitzWith 1 D →
      denoisingLoss μ_delta γ D_delta ≤ denoisingLoss μ_delta γ D) ∧
    (1 : ℝ) < ‖D_delta ((0 : ℝ), a)‖ ∧
    C * ((1 : ℝ≥0) : ℝ) * (TauCeti.wassersteinEDist 1 μ_delta μ).toReal <
      ∫ p, ∫ η, ‖D_delta (p.1 + η, p.2) - D_opt (p.1 + η, p.2)‖ ^ 2 ∂γ ∂μ := by
  intro a μ_delta μ γ D_opt D_delta
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have ha_gt_one : 1 < a := by dsimp only [a]; linarith [abs_nonneg C]
  have hsupp : ∀ {b : ℝ}, ∀ᵐ p ∂(Measure.dirac ((0 : ℝ), b)), ‖p.1‖ ≤ (1 : ℝ) := fun {b} ↦ by
    rw [ae_dirac_iff (by measurability)]; norm_num
  have hopt_cond : ∀ w x : ℝ,
      D_opt (w, x) = condOptimalDenoiser (fun _ : ℝ ↦ Measure.dirac (0 : ℝ)) 1 w x :=
    fun w x ↦ (condOptimalDenoiser_dirac (fun _ : ℝ ↦ (0 : ℝ)) 1 w x).symm
  have hopt_class : D_opt ∈ lipschitzDenoiserClass 1 1 :=
    ⟨(LipschitzWith.const 0).weaken zero_le, fun _ ↦ by norm_num⟩
  have hopt_zero : denoisingLoss μ γ D_opt = 0 := by
    rw [denoisingLoss_def]; simp [μ, D_opt, integral_dirac]
  have hdelta_lip : LipschitzWith 1 D_delta := LipschitzWith.of_dist_le_mul fun p q ↦ by
    rw [NNReal.coe_one, one_mul, Prod.dist_eq]; exact le_max_right _ _
  have hdelta_zero : denoisingLoss μ_delta γ D_delta = 0 := by
    rw [denoisingLoss_def]; simp [μ_delta, D_delta, integral_dirac]
  have hW_eq : (TauCeti.wassersteinEDist 1 μ_delta μ).toReal = a := by
    rw [TauCeti.wassersteinEDist_dirac_dirac one_ne_zero ((0 : ℝ), (0 : ℝ)) ((0 : ℝ), a),
      edist_dist, ENNReal.toReal_ofReal dist_nonneg, Prod.dist_eq]
    simp [Real.dist_eq, abs_of_pos ha_pos, ha_pos.le]
  have herr_eq :
      (∫ p, ∫ η, ‖D_delta (p.1 + η, p.2) - D_opt (p.1 + η, p.2)‖ ^ 2 ∂γ ∂μ) = a ^ 2 := by
    simp [μ, γ, D_delta, D_opt, integral_dirac, sq_abs]
  refine ⟨hsupp, hsupp, hopt_cond, hopt_class, fun D ↦ hopt_zero ▸ denoisingLoss_nonneg μ γ D,
    hdelta_lip, fun D _ ↦ hdelta_zero ▸ denoisingLoss_nonneg μ_delta γ D,
    by simpa [D_delta, Real.norm_eq_abs, abs_of_pos ha_pos] using ha_gt_one, ?_⟩
  rw [hW_eq, herr_eq, NNReal.coe_one, mul_one]
  dsimp only [a]; nlinarith [le_abs_self C, abs_nonneg C]

/-- **Measure-sandwich stability of optimal denoisers**: if two non-zero finite measures $\mu, \nu$
on a real Hilbert space $E$ are supported on $\{u \in E \mid \|u\| \le M\}$ ($0 \le M$) and satisfy
the sandwich inequality $(1 - \epsilon)\mu \le \nu \le (1 + \epsilon)\mu$ for $\epsilon \in [0, 1)$,
then their corresponding optimal denoisers $D^\mu(w; \sigma)$ and $D^\nu(w; \sigma)$ satisfy
$$\|D^\mu(w; \sigma) - D^\nu(w; \sigma)\| \le 2 M \epsilon$$
for all $w \in E$ and $\sigma \in \mathbb{R}$. -/
theorem norm_optimalDenoiser_sub_le_of_measure_sandwich
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [NeZero μ] [NeZero ν]
    {M ε : ℝ} (hM : 0 ≤ M) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hsupp_μ : ∀ᵐ u ∂μ, ‖u‖ ≤ M) (hsupp_ν : ∀ᵐ u ∂ν, ‖u‖ ≤ M)
    (hlow : ENNReal.ofReal (1 - ε) • μ ≤ ν) (hhigh : ν ≤ ENNReal.ofReal (1 + ε) • μ)
    (σ : ℝ) (w : E) :
    ‖optimalDenoiser μ σ w - optimalDenoiser ν σ w‖ ≤ 2 * M * ε := by
  let Z_μ : ℝ := partitionFun μ σ w; let Z_ν : ℝ := partitionFun ν σ w
  have hZ_μ_pos : 0 < Z_μ := partitionFun_pos μ σ w
  have hZ_ν_pos : 0 < Z_ν := partitionFun_pos ν σ w
  let I_μ : E := ∫ u, gaussianWeight σ u w • u ∂μ; let I_ν : E := ∫ u, gaussianWeight σ u w • u ∂ν
  have hZ_low : (1 - ε) * Z_μ ≤ Z_ν := by
    have h1 := integral_mono_measure hlow (ae_of_all _ fun u ↦ gaussianWeight_nonneg σ u w)
      (integrable_gaussianWeight ν σ w)
    rwa [integral_smul_measure, ENNReal.toReal_ofReal (by linarith), smul_eq_mul] at h1
  have hZ_high : Z_ν ≤ (1 + ε) * Z_μ := by
    have h2 := integral_mono_measure hhigh (ae_of_all _ fun u ↦ gaussianWeight_nonneg σ u w)
      ((integrable_gaussianWeight μ σ w).smul_measure ENNReal.ofReal_ne_top)
    rwa [integral_smul_measure, ENNReal.toReal_ofReal (by linarith), smul_eq_mul] at h2
  have hZ_ratio : |Z_ν / Z_μ - 1| ≤ ε := abs_le.mpr
    ⟨by linarith [(le_div_iff₀ hZ_μ_pos).mpr hZ_low],
     by linarith [(div_le_iff₀ hZ_μ_pos).mpr hZ_high]⟩
  have h_int_u : ∀ (ρ : Measure E) [IsFiniteMeasure ρ], (∀ᵐ u ∂ρ, ‖u‖ ≤ M) →
      Integrable (fun u ↦ gaussianWeight σ u w • u) ρ := fun ρ _ hsupp_ρ ↦
    Integrable.of_bound ((continuous_gaussianWeight_left σ w).aestronglyMeasurable.smul
      aemeasurable_id.aestronglyMeasurable) M (hsupp_ρ.mono fun u huM ↦ by
        rw [norm_smul, Real.norm_of_nonneg (gaussianWeight_nonneg σ u w)]
        exact (mul_le_mul (gaussianWeight_le_one σ u w) huM (norm_nonneg _)
          zero_le_one).trans_eq (one_mul M))
  have hI_diff : ‖I_μ - I_ν‖ ≤ ε * M * Z_μ := by
    have h_inner_le : ∀ v : E, ‖v‖ ≤ 1 → ⟪v, I_μ - I_ν⟫ ≤ ε * M * Z_μ := fun v hv ↦ by
      let f : E → ℝ := fun u ↦ gaussianWeight σ u w * ⟪v, u⟫
      let f_pos : E → ℝ := fun u ↦ max (f u) 0; let f_neg : E → ℝ := fun u ↦ max (-f u) 0
      have hf_decomp (u : E) : f u = f_pos u - f_neg u := by
        dsimp only [f_pos, f_neg]; rcases le_total 0 (f u) with h | h <;> simp [h]
      have hf_sum (u : E) : f_pos u + f_neg u = |f u| := by
        dsimp only [f_pos, f_neg]
        rcases le_total 0 (f u) with h | h <;> simp [h, abs_of_nonneg, abs_of_nonpos]
      have hf_cont : Continuous f :=
        (continuous_gaussianWeight_left σ w).mul (innerSL ℝ v).continuous
      have hf_sign_int : ∀ (c : ℝ), |c| = 1 → ∀ (ρ : Measure E) [IsFiniteMeasure ρ],
          (∀ᵐ u ∂ρ, ‖u‖ ≤ M) → Integrable (fun u ↦ max (c * f u) 0) ρ := fun c hc ρ _ hρ ↦
        Integrable.of_bound
          (((continuous_const.mul hf_cont).max continuous_const).aestronglyMeasurable) M
          (hρ.mono fun u huM ↦ by
            rw [Real.norm_of_nonneg (le_max_right _ _)]
            refine max_le ((le_abs_self _).trans ?_) hM
            rw [abs_mul, hc, one_mul, abs_mul, abs_of_nonneg (gaussianWeight_nonneg σ u w)]
            exact (mul_le_mul (gaussianWeight_le_one σ u w) ((abs_real_inner_le_norm v u).trans
              ((mul_le_mul hv huM (norm_nonneg _) zero_le_one).trans_eq (one_mul M)))
              (abs_nonneg _) zero_le_one).trans_eq (one_mul M))
      have hf_pos_int (ρ : Measure E) [IsFiniteMeasure ρ] (hρ : ∀ᵐ u ∂ρ, ‖u‖ ≤ M) :
          Integrable f_pos ρ := by simpa [f_pos] using hf_sign_int 1 (by norm_num) ρ hρ
      have hf_neg_int (ρ : Measure E) [IsFiniteMeasure ρ] (hρ : ∀ᵐ u ∂ρ, ‖u‖ ≤ M) :
          Integrable f_neg ρ := by simpa [f_neg] using hf_sign_int (-1) (by norm_num) ρ hρ
      have hpos_low : (1 - ε) * (∫ u, f_pos u ∂μ) ≤ ∫ u, f_pos u ∂ν := by
        have h1 := integral_mono_measure hlow (ae_of_all _ fun _ ↦ le_max_right _ _)
          (hf_pos_int ν hsupp_ν)
        rwa [integral_smul_measure, ENNReal.toReal_ofReal (by linarith), smul_eq_mul] at h1
      have hneg_high : (∫ u, f_neg u ∂ν) ≤ (1 + ε) * ∫ u, f_neg u ∂μ := by
        have h2 := integral_mono_measure hhigh (ae_of_all _ fun _ ↦ le_max_right _ _)
          ((hf_neg_int μ hsupp_μ).smul_measure ENNReal.ofReal_ne_top)
        rwa [integral_smul_measure, ENNReal.toReal_ofReal (by linarith), smul_eq_mul] at h2
      have hinner_eq (ρ : Measure E) [IsFiniteMeasure ρ] (hsupp_ρ : ∀ᵐ u ∂ρ, ‖u‖ ≤ M) :
          ⟪v, ∫ u, gaussianWeight σ u w • u ∂ρ⟫ = (∫ u, f_pos u ∂ρ) - ∫ u, f_neg u ∂ρ := by
        change (innerSL ℝ v) (∫ u, gaussianWeight σ u w • u ∂ρ) = _
        rw [← (innerSL ℝ v).integral_comp_comm (h_int_u ρ hsupp_ρ),
          ← integral_sub (hf_pos_int ρ hsupp_ρ) (hf_neg_int ρ hsupp_ρ)]
        congr 1; funext u; change ⟪v, gaussianWeight σ u w • u⟫ = f_pos u - f_neg u
        rw [real_inner_smul_right, ← hf_decomp u]
      have hsum_le : (∫ u, f_pos u ∂μ) + (∫ u, f_neg u ∂μ) ≤ M * Z_μ := by
        rw [← integral_add (hf_pos_int μ hsupp_μ) (hf_neg_int μ hsupp_μ)]
        simp_rw [hf_sum]
        refine (integral_mono_ae ((hf_pos_int μ hsupp_μ).add (hf_neg_int μ hsupp_μ) |>.congr
          (ae_of_all _ hf_sum)) ((integrable_gaussianWeight μ σ w).const_mul M)
          (hsupp_μ.mono fun u huM ↦ ?_)).trans_eq (integral_const_mul M _)
        dsimp only [f]; rw [abs_mul, abs_of_nonneg (gaussianWeight_nonneg σ u w), mul_comm]
        exact mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm v u).trans
          ((mul_le_mul hv huM (norm_nonneg _) zero_le_one).trans_eq (one_mul M)))
          (gaussianWeight_nonneg σ u w)
      rw [inner_sub_right, hinner_eq μ hsupp_μ, hinner_eq ν hsupp_ν]; nlinarith
    by_cases h0 : I_μ - I_ν = 0
    · rw [h0, norm_zero]; exact mul_nonneg (mul_nonneg hε0 hM) hZ_μ_pos.le
    · have h1 := h_inner_le (‖I_μ - I_ν‖⁻¹ • (I_μ - I_ν)) (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)])
      rwa [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0), one_mul] at h1
  have hdecomp : optimalDenoiser μ σ w - optimalDenoiser ν σ w =
      Z_μ⁻¹ • (I_μ - I_ν) + (Z_ν / Z_μ - 1) • optimalDenoiser ν σ w := by
    rw [optimalDenoiser_eq_inv_partitionFun_smul μ σ w,
      optimalDenoiser_eq_inv_partitionFun_smul ν σ w]
    change Z_μ⁻¹ • I_μ - Z_ν⁻¹ • I_ν = Z_μ⁻¹ • (I_μ - I_ν) + (Z_ν / Z_μ - 1) • (Z_ν⁻¹ • I_ν)
    rw [smul_sub, sub_smul, one_smul, smul_smul, div_eq_mul_inv, mul_comm Z_ν Z_μ⁻¹,
      mul_assoc, mul_inv_cancel₀ hZ_ν_pos.ne', mul_one]; abel
  have hD_ν_le := norm_optimalDenoiser_le_of_ae_norm_le hM hsupp_ν σ w
  rw [hdecomp]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hZ_μ_pos.le), Real.norm_eq_abs]
  have h1 := mul_le_mul_of_nonneg_left hI_diff (inv_nonneg.mpr hZ_μ_pos.le)
  rw [mul_comm (ε * M) Z_μ, ← mul_assoc, inv_mul_cancel₀ hZ_μ_pos.ne', one_mul] at h1
  linarith [mul_le_mul hZ_ratio hD_ν_le (norm_nonneg _) hε0]

/-- Non-vacuity witness on $\mathbb{R}$: for distinct 2-point probability measures
$\nu_1 = \frac{1}{2}\delta_1 + \frac{1}{2}\delta_{-1}$,
$\nu_2 = \frac{3}{4}\delta_1 + \frac{1}{4}\delta_{-1}$, and $\nu^\Delta = \delta_1$ supported on
$\{|u| \le 1\}$, `optimalDenoiser ν₁ 1` is nonconstant ($D^{\nu_1}(0; 1) \ne D^{\nu_1}(1; 1)$)
and $1$-Lipschitz, `norm_optimalDenoiser_sub_le_of_measure_sandwich` holds at $\epsilon =
\frac{1}{2}$, `uncondDenoisingLoss_radialClamp_strict_lt` holds for `id : ℝ → ℝ` on $\nu_1$,
`lipschitzDenoiserClass 1 1` is inhabited by the nonconstant denoiser
$D_{\mathrm{id}}(w, x) = \mathrm{radialClamp}\ 1\ w$, and `prop_denoiser_est_unconditional` holds
nontrivially at $\sigma = 1 \ne 0$ for $D^\Delta \equiv 1$ minimizing $\mathcal{J}^{\nu^\Delta}$
with $\nu_1 \ne \nu^\Delta$, $0 < W_1(\nu^\Delta, \nu_1)$, and strictly positive $\nu_1$-$L^2$
denoiser discrepancy bounded above by $16 W_1(\nu^\Delta, \nu_1)$. -/
theorem denoiserStability_nonvacuity :
    let ν₁ : Measure ℝ := ENNReal.ofReal (1 / 2) • Measure.dirac (1 : ℝ) +
      ENNReal.ofReal (1 / 2) • Measure.dirac (-1 : ℝ)
    let ν₂ : Measure ℝ := ENNReal.ofReal (3 / 4) • Measure.dirac (1 : ℝ) +
      ENNReal.ofReal (1 / 4) • Measure.dirac (-1 : ℝ)
    let ν_delta : Measure ℝ := Measure.dirac (1 : ℝ)
    let D_delta : ℝ → ℝ := fun _ ↦ (1 : ℝ)
    let D_id : ℝ × Unit → ℝ := fun p ↦ radialClamp 1 p.1
    optimalDenoiser ν₁ 1 0 ≠ optimalDenoiser ν₁ 1 1 ∧
      ‖optimalDenoiser ν₁ 1 1 - optimalDenoiser ν₂ 1 1‖ ≤ 2 * 1 * (1 / 2) ∧
      uncondDenoisingLoss ν₁ (gaussianNoiseMeasure ℝ 1) (fun w ↦ radialClamp 1 w) <
        uncondDenoisingLoss ν₁ (gaussianNoiseMeasure ℝ 1) id ∧
      D_id ∈ lipschitzDenoiserClass 1 1 ∧
      D_id ((1 : ℝ), ()) ≠ D_id ((-1 : ℝ), ()) ∧
      ν₁ ≠ ν_delta ∧
      0 < (TauCeti.wassersteinEDist 1 ν_delta ν₁).toReal ∧
      0 < (∫ u : ℝ, ∫ η : ℝ,
        ‖D_delta (u + η) - optimalDenoiser ν₁ 1 (u + η)‖ ^ 2
          ∂(gaussianNoiseMeasure ℝ 1) ∂ν₁) ∧
      (∫ u : ℝ, ∫ η : ℝ,
        ‖D_delta (u + η) - optimalDenoiser ν₁ 1 (u + η)‖ ^ 2
          ∂(gaussianNoiseMeasure ℝ 1) ∂ν₁) ≤
        16 * 1 * ((1 : ℝ≥0) : ℝ) * (TauCeti.wassersteinEDist 1 ν_delta ν₁).toReal := by
  intro ν₁ ν₂ ν_delta D_delta D_id
  have hprob {α : Type} [MeasurableSpace α] (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
      (x y : α) : IsProbabilityMeasure (ENNReal.ofReal a • Measure.dirac x +
        ENNReal.ofReal b • Measure.dirac y) := ⟨by
    simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]⟩
  have hν₁_prob : IsProbabilityMeasure ν₁ :=
    hprob (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (1 : ℝ) (-1)
  have hν₂_prob : IsProbabilityMeasure ν₂ :=
    hprob (3 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num) (1 : ℝ) (-1)
  have hsupp_two {α : Type} [MeasurableSpace α] (a b : ℝ) (x y : α) {f : α → ℝ}
      (hm : MeasurableSet {u : α | f u ≤ 1}) (hx : f x ≤ 1) (hy : f y ≤ 1) :
      ∀ᵐ u : α ∂(ENNReal.ofReal a • Measure.dirac x + ENNReal.ofReal b • Measure.dirac y),
        f u ≤ 1 := by
    have h1 (c : ℝ≥0∞) (z : α) (hz : f z ≤ 1) : ∀ᵐ u : α ∂(c • Measure.dirac z), f u ≤ 1 := by
      rw [ae_iff, smul_apply, smul_eq_mul, mul_eq_zero]
      exact Or.inr (ae_iff.mp ((ae_dirac_iff hm).mpr hz))
    exact ae_add_measure_iff.mpr ⟨h1 _ x hx, h1 _ y hy⟩
  have hsupp₁ : ∀ᵐ u : ℝ ∂ν₁, ‖u‖ ≤ (1 : ℝ) :=
    hsupp_two _ _ 1 (-1) (by measurability) (by norm_num) (by norm_num)
  have hsupp₂ : ∀ᵐ u : ℝ ∂ν₂, ‖u‖ ≤ (1 : ℝ) :=
    hsupp_two _ _ 1 (-1) (by measurability) (by norm_num) (by norm_num)
  have hsupp_delta : ∀ᵐ u : ℝ ∂ν_delta, ‖u‖ ≤ (1 : ℝ) := by
    rw [ae_dirac_iff (by measurability)]; norm_num
  have hsmul_le : ∀ {a b : ℝ≥0∞} (m : Measure ℝ), a ≤ b → a • m ≤ b • m :=
    fun m h ↦ Measure.le_iff'.mpr fun s ↦ by simp only [smul_apply, smul_eq_mul]; gcongr
  have hlow : ENNReal.ofReal (1 - 1 / 2) • ν₁ ≤ ν₂ := by
    dsimp only [ν₁, ν₂]; rw [smul_add, smul_smul, smul_smul, ← ENNReal.ofReal_mul (by norm_num)]
    exact add_le_add (hsmul_le _ (ENNReal.ofReal_le_ofReal (by norm_num)))
      (hsmul_le _ (ENNReal.ofReal_le_ofReal (by norm_num)))
  have hhigh : ν₂ ≤ ENNReal.ofReal (1 + 1 / 2) • ν₁ := by
    dsimp only [ν₁, ν₂]; rw [smul_add, smul_smul, smul_smul, ← ENNReal.ofReal_mul (by norm_num)]
    exact add_le_add (hsmul_le _ (ENNReal.ofReal_le_ofReal (by norm_num)))
      (hsmul_le _ (ENNReal.ofReal_le_ofReal (by norm_num)))
  have hint_ν₁ (f : ℝ → ℝ) : (∫ u, f u ∂ν₁) = (1 / 2 : ℝ) * f 1 + (1 / 2 : ℝ) * f (-1) := by
    have hi (a : ℝ) : Integrable f (ENNReal.ofReal (1 / 2) • Measure.dirac a) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    rw [integral_add_measure (hi 1) (hi (-1)), integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_ofReal (by norm_num)]
  have hopt_eq (w : ℝ) : optimalDenoiser ν₁ 1 w = 1 - 2 / (Real.exp (2 * w) + 1) := by
    have hgw : gaussianWeight 1 1 w = gaussianWeight 1 (-1) w * Real.exp (2 * w) := by
      simp only [gaussianWeight_def, Real.norm_eq_abs, sq_abs]
      rw [← Real.exp_add]; congr 1; ring
    have hgw_pos : 0 < gaussianWeight 1 (-1) w := by
      simp only [gaussianWeight_def]; exact Real.exp_pos _
    have hZ : partitionFun ν₁ 1 w =
        (1 / 2 : ℝ) * gaussianWeight 1 (-1) w * (Real.exp (2 * w) + 1) := by
      rw [partitionFun_def, hint_ν₁, hgw]; ring
    have hnum : (∫ u : ℝ, gaussianWeight 1 u w • u ∂ν₁) =
        (1 / 2 : ℝ) * gaussianWeight 1 (-1) w * (Real.exp (2 * w) - 1) := by
      simpa [smul_eq_mul, hgw] using (hint_ν₁ fun u ↦ gaussianWeight 1 u w * u).trans (by
        rw [hgw]; ring)
    rw [optimalDenoiser_eq_inv_partitionFun_smul, smul_eq_mul, hZ, hnum]
    have hden : Real.exp (2 * w) + 1 ≠ 0 := by positivity
    have hgw_ne : gaussianWeight 1 (-1) w ≠ 0 := hgw_pos.ne'
    field_simp
    ring
  have hne : optimalDenoiser ν₁ 1 0 ≠ optimalDenoiser ν₁ 1 1 := by
    rw [hopt_eq 0, hopt_eq 1]
    have hexp : (1 : ℝ) < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
    intro h
    have hpos : (0 : ℝ) < Real.exp 2 + 1 := by linarith
    have : 2 / (Real.exp (2 * 0) + 1) = 2 / (Real.exp (2 * 1) + 1) := by linarith
    rw [mul_zero, Real.exp_zero, mul_one] at this
    have h2 : (2 : ℝ) * (Real.exp 2 + 1) = 2 * (1 + 1) := by
      field_simp at this; linarith
    linarith
  have hsand := norm_optimalDenoiser_sub_le_of_measure_sandwich
    zero_le_one (by norm_num) (by norm_num) hsupp₁ hsupp₂ hlow hhigh 1 1
  have hclamp := uncondDenoisingLoss_radialClamp_strict_lt zero_le_one hsupp₁ one_ne_zero
    continuous_id (integrable_sq_denoiser_of_lipschitzWith hsupp₁ 1 LipschitzWith.id)
    ⟨2, by norm_num⟩
  have hclass : D_id ∈ lipschitzDenoiserClass 1 1 :=
    ⟨LipschitzWith.of_dist_le_mul fun p q ↦ by
      rw [NNReal.coe_one, one_mul]
      exact ((lipschitzWith_radialClamp zero_le_one).dist_le_mul p.1 q.1).trans
        (by simp [Prod.dist_eq]), fun _ ↦ norm_radialClamp_le zero_le_one _⟩
  have hne_Did : D_id (1, ()) ≠ D_id (-1, ()) := by simp [D_id, radialClamp_eq_self]; norm_num
  have hopt_lip : LipschitzWith 1 (optimalDenoiser ν₁ 1) := by
    have hderiv (w : ℝ) : HasDerivAt (optimalDenoiser ν₁ 1)
        (4 * Real.exp (2 * w) / (Real.exp (2 * w) + 1) ^ 2) w := by
      have hf : optimalDenoiser ν₁ 1 = fun x ↦ 1 - 2 / (Real.exp (2 * x) + 1) := funext hopt_eq
      rw [hf]
      have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 w := by
        simpa using (hasDerivAt_id w).const_mul (2 : ℝ)
      have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (2 * x) + 1) (Real.exp (2 * w) * 2) w :=
        ((Real.hasDerivAt_exp (2 * w)).comp w h1).add_const (1 : ℝ)
      have h3 := ((hasDerivAt_const w (2 : ℝ)).div h2 (by positivity)).const_sub (1 : ℝ)
      convert h3 using 1
      ring
    refine lipschitzWith_of_nnNorm_deriv_le (fun w ↦ (hderiv w).differentiableAt) fun w ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, (hderiv w).deriv,
      Real.norm_of_nonneg (by positivity)]
    rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg (Real.exp (2 * w) - 1)]
  have hW_eq : TauCeti.wassersteinEDist 1 ν_delta ν₁ = 1 := by
    rw [TauCeti.wassersteinEDist_dirac_left (by fun_prop) 1 (1 : ℝ) ν₁,
      eLpNorm_one_eq_lintegral_eNorm (by fun_prop)]
    simp only [eNorm_eq_self, ν₁, lintegral_add_measure, lintegral_smul_measure,
      lintegral_dirac, smul_eq_mul, edist_self, mul_zero, zero_add]
    rw [edist_dist, Real.dist_eq, show |(1 : ℝ) - -1| = 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hW_ne_top : TauCeti.wassersteinEDist 1 ν_delta ν₁ ≠ ⊤ := by
    rw [hW_eq]; exact ENNReal.one_ne_top
  have hν_ne : ν₁ ≠ ν_delta := fun h ↦ by
    rw [h, TauCeti.wassersteinEDist_self] at hW_eq
    exact zero_ne_one hW_eq
  have hW_pos : 0 < (TauCeti.wassersteinEDist 1 ν_delta ν₁).toReal := by
    rw [hW_eq]; norm_num
  have hD_delta_lip : LipschitzWith 1 D_delta := (LipschitzWith.const (1 : ℝ)).weaken zero_le
  have hD_delta_loss : uncondDenoisingLoss ν_delta (gaussianNoiseMeasure ℝ 1) D_delta = 0 := by
    rw [uncondDenoisingLoss_def]; simp [ν_delta, D_delta, integral_dirac]
  have hstab := prop_denoiser_est_unconditional (ν := ν₁) (ν_delta := ν_delta)
    (L := 1) (L_star := 1) le_rfl le_rfl zero_le_one hsupp₁ hsupp_delta hW_ne_top one_ne_zero
    hopt_lip hD_delta_lip (fun D _ ↦ hD_delta_loss ▸ uncondDenoisingLoss_nonneg _ _ _)
  have herr_pos : 0 < ∫ u : ℝ, ∫ η : ℝ,
      ‖D_delta (u + η) - optimalDenoiser ν₁ 1 (u + η)‖ ^ 2
        ∂(gaussianNoiseMeasure ℝ 1) ∂ν₁ := by
    have hinner_pos (u : ℝ) : 0 < ∫ η : ℝ,
        ‖D_delta (u + η) - optimalDenoiser ν₁ 1 (u + η)‖ ^ 2 ∂(gaussianNoiseMeasure ℝ 1) := by
      have hval (η : ℝ) : ‖D_delta (u + η) - optimalDenoiser ν₁ 1 (u + η)‖ ^ 2 =
          (2 / (Real.exp (2 * (u + η)) + 1)) ^ 2 := by
        dsimp only [D_delta]
        rw [hopt_eq (u + η), sub_sub_cancel, Real.norm_of_nonneg (by positivity)]
      simp_rw [hval]
      have hpos (η : ℝ) : 0 < (2 / (Real.exp (2 * (u + η)) + 1)) ^ 2 := by positivity
      have hcont : Continuous (fun η : ℝ ↦ (2 / (Real.exp (2 * (u + η)) + 1)) ^ 2) :=
        (continuous_const.div
          ((Real.continuous_exp.comp
            (continuous_const.mul (continuous_const.add continuous_id))).add continuous_const)
          fun η ↦ (add_pos (Real.exp_pos (2 * (u + η))) zero_lt_one).ne').pow 2
      have hint : Integrable (fun η : ℝ ↦ (2 / (Real.exp (2 * (u + η)) + 1)) ^ 2)
          (gaussianNoiseMeasure ℝ 1) := by
        refine Integrable.of_bound hcont.aestronglyMeasurable 4 (ae_of_all _ fun η ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hle : 2 / (Real.exp (2 * (u + η)) + 1) ≤ 2 := by
          rw [div_le_iff₀ (by positivity)]
          linarith [Real.exp_pos (2 * (u + η))]
        nlinarith [div_nonneg (show (0 : ℝ) ≤ 2 by norm_num)
          (show (0 : ℝ) ≤ Real.exp (2 * (u + η)) + 1 by positivity)]
      rw [integral_pos_iff_support_of_nonneg (fun η ↦ (hpos η).le) hint]
      rw [show Function.support (fun η : ℝ ↦ (2 / (Real.exp (2 * (u + η)) + 1)) ^ 2) = Set.univ
        from Set.eq_univ_of_forall fun η ↦ (hpos η).ne', measure_univ]
      exact zero_lt_one
    rw [hint_ν₁]
    exact add_pos (mul_pos (by norm_num) (hinner_pos 1)) (mul_pos (by norm_num) (hinner_pos (-1)))
  exact ⟨hne, hsand, hclamp, hclass, hne_Did, hν_ne, hW_pos, herr_pos, hstab⟩

end WassersteinAndSandwichStability

end Papers.arxiv_2409_18359
