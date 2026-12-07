module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johanna Ziegel, David Ginsbourger, Lutz
   Dümbgen, "Characteristic kernels on Hilbert spaces, Banach spaces, and on sets of measures",
   arXiv:2206.07588 (v1), https://arxiv.org/abs/2206.07588. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07588.Measures
public import Mathlib.Topology.CompactOpen

import PaperLib.MeasureTheory.Measure.PolishFiniteMeasure
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation

/-!
# Radial Kernel Profile Spaces (Example 5.3)

This module formalizes Example 5.3 of Ziegel, Ginsbourger, and Dümbgen (arXiv:2206.07588v1):

- **Disproof of closedness in $L^2(\lambda)$**: `not_isClosed_laplaceKernelProfileSet`, showing
  that for every full-support probability measure $\lambda$ on $[0, \infty)$, the set
  $\Phi_\infty \subseteq L^2(\lambda; \mathbb{R})$ of Laplace transforms of finite Borel measures
  is not closed in $L^2(\lambda; \mathbb{R})$.
- **Concrete compact-convergence space and Laplace homeomorphism**: `LaplaceKernelProfileSpace`
  (endowed with `ContinuousMap.compactOpen`) and `laplaceKernelProfileSpaceHomeomorph`, proving
  $\mathcal{M}_+([0, \infty)) \simeqₜ \Phi_\infty$.
- **Amended Example 5.3 and general closed-$L^2$ corollary**:
  `radialKernelProfileSet_isIntegrallyStrictlyPosDef` (on `LaplaceKernelProfileSpace` with compact
  convergence) and `radialKernelSpace_isIntegrallyStrictlyPosDef` (on any closed subset
  $\mathcal{L} \subseteq L^2(\lambda; \mathbb{R})$).
-/

public section

open MeasureTheory Set Filter
open scoped ComplexOrder ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2206_07588

section RadialProfileExamples

/-- Embedding sending each finite Borel measure $\nu$ on $[0, \infty)$ to its Laplace transform
$t \mapsto \int_{[0, \infty)} e^{-x t}\,d\nu(x)$ in $L^2(\lambda; \mathbb{R})$ (Example 5.3). -/
@[expose, nolint defsWithUnderscore]
noncomputable def laplaceL2Embed
    (lam : Measure ℝ≥0) [IsProbabilityMeasure lam]
    (ν : FiniteMeasure ℝ≥0) : Lp ℝ 2 lam :=
  have : IsFiniteMeasure (ν : Measure ℝ≥0) := inferInstance
  (MemLp.of_bound
    (by
      have hprof : IsLaplaceKernelProfile (TauCeti.laplaceTransform (ν : Measure ℝ≥0)) :=
        ⟨(ν : Measure ℝ≥0), inferInstance, fun _ _ ↦ rfl⟩
      have hcont : Continuous (fun t : ℝ≥0 ↦ TauCeti.laplaceTransform (ν : Measure ℝ≥0) (t : ℝ)) :=
        hprof.continuousOn.comp_continuous continuous_subtype_val fun t ↦ t.coe_nonneg
      exact hcont.aestronglyMeasurable)
    ((ν : Measure ℝ≥0).real Set.univ)
    (ae_of_all _ fun t ↦ by
      have hprof : IsLaplaceKernelProfile (TauCeti.laplaceTransform (ν : Measure ℝ≥0)) :=
        ⟨(ν : Measure ℝ≥0), inferInstance, fun _ _ ↦ rfl⟩
      have h := hprof.nonneg_and_le_zero t.coe_nonneg
      rw [Real.norm_of_nonneg h.1]
      exact h.2.trans_eq (TauCeti.laplaceTransform_zero _))).toLp
    (fun t : ℝ≥0 ↦ TauCeti.laplaceTransform (ν : Measure ℝ≥0) (t : ℝ))

lemma laplaceL2Embed_coeFn
    (lam : Measure ℝ≥0) [IsProbabilityMeasure lam] (ν : FiniteMeasure ℝ≥0) :
    (laplaceL2Embed lam ν : ℝ≥0 → ℝ) =ᵐ[lam]
      fun t : ℝ≥0 ↦ TauCeti.laplaceTransform (ν : Measure ℝ≥0) (t : ℝ) := by
  unfold laplaceL2Embed
  exact MemLp.coeFn_toLp _

lemma laplaceL2Embed_injective
    (lam : Measure ℝ≥0) [IsProbabilityMeasure lam] [lam.IsOpenPosMeasure] :
    Function.Injective (laplaceL2Embed lam) := by
  intro μ ν h_eq
  have : IsFiniteMeasure (μ : Measure ℝ≥0) := inferInstance
  have : IsFiniteMeasure (ν : Measure ℝ≥0) := inferInstance
  have hprofμ : IsLaplaceKernelProfile (TauCeti.laplaceTransform (μ : Measure ℝ≥0)) :=
    ⟨(μ : Measure ℝ≥0), inferInstance, fun _ _ ↦ rfl⟩
  have hprofν : IsLaplaceKernelProfile (TauCeti.laplaceTransform (ν : Measure ℝ≥0)) :=
    ⟨(ν : Measure ℝ≥0), inferInstance, fun _ _ ↦ rfl⟩
  have hcontμ : Continuous (fun t : ℝ≥0 ↦ TauCeti.laplaceTransform (μ : Measure ℝ≥0) (t : ℝ)) :=
    hprofμ.continuousOn.comp_continuous continuous_subtype_val fun t ↦ t.coe_nonneg
  have hcontν : Continuous (fun t : ℝ≥0 ↦ TauCeti.laplaceTransform (ν : Measure ℝ≥0) (t : ℝ)) :=
    hprofν.continuousOn.comp_continuous continuous_subtype_val fun t ↦ t.coe_nonneg
  have hae : (fun t : ℝ≥0 ↦ TauCeti.laplaceTransform (μ : Measure ℝ≥0) (t : ℝ)) =ᵐ[lam]
      fun t : ℝ≥0 ↦ TauCeti.laplaceTransform (ν : Measure ℝ≥0) (t : ℝ) := by
    filter_upwards [laplaceL2Embed_coeFn lam μ, laplaceL2Embed_coeFn lam ν] with t hμ hν
    rw [← hμ, h_eq, hν]
  have hfun : (fun t : ℝ≥0 ↦ TauCeti.laplaceTransform (μ : Measure ℝ≥0) (t : ℝ)) =
      fun t : ℝ≥0 ↦ TauCeti.laplaceTransform (ν : Measure ℝ≥0) (t : ℝ) :=
    (Continuous.ae_eq_iff_eq lam hcontμ hcontν).mp hae
  have hnat : ∀ n : ℕ,
      TauCeti.laplaceTransform (μ : Measure ℝ≥0) n =
        TauCeti.laplaceTransform (ν : Measure ℝ≥0) n := fun n ↦ by
    simpa using congrFun hfun (n : ℝ≥0)
  exact Subtype.ext
    (TauCeti.Measure.ext_of_forall_laplaceTransform_natCast_eq
      (μ := (μ : Measure ℝ≥0)) (ν := (ν : Measure ℝ≥0)) hnat)

lemma laplaceL2Embed_continuous
    (lam : Measure ℝ≥0) [IsProbabilityMeasure lam] :
    Continuous (laplaceL2Embed lam) := by
  refine continuous_iff_seqContinuous.mpr fun νs ν₀ hlim ↦ ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h_pt (t : ℝ≥0) :
      Tendsto (fun n ↦ TauCeti.laplaceTransform (νs n : Measure ℝ≥0) (t : ℝ)) atTop
        (𝓝 (TauCeti.laplaceTransform (ν₀ : Measure ℝ≥0) (t : ℝ))) := by
    let f_t : BoundedContinuousFunction ℝ≥0 ℝ :=
      BoundedContinuousFunction.mkOfBound
        ⟨fun x : ℝ≥0 ↦ Real.exp (-((t : ℝ) * (x : ℝ))), by fun_prop⟩ 1 fun x y ↦ by
          have hb (z : ℝ≥0) : 0 ≤ Real.exp (-((t : ℝ) * (z : ℝ))) ∧
              Real.exp (-((t : ℝ) * (z : ℝ))) ≤ 1 :=
            ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr (by nlinarith [t.coe_nonneg, z.coe_nonneg])⟩
          rw [Real.dist_eq, abs_le]
          dsimp only [ContinuousMap.coe_mk]
          constructor <;> linarith [(hb x).1, (hb x).2, (hb y).1, (hb y).2]
    have h_int := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) f_t
    simpa [TauCeti.laplaceTransform_apply, f_t] using h_int
  have h_mass : Tendsto (fun n ↦ (νs n : Measure ℝ≥0).real Set.univ) atTop
      (𝓝 ((ν₀ : Measure ℝ≥0).real Set.univ)) := by
    simpa [TauCeti.laplaceTransform_zero] using h_pt 0
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (Metric.tendsto_nhds.mp h_mass 1 zero_lt_one)
  let M : ℝ := max ((ν₀ : Measure ℝ≥0).real Set.univ + 1)
    (Finset.sup (Finset.range (N₀ + 1)) (fun n ↦ ⟨(νs n : Measure ℝ≥0).real Set.univ,
      measureReal_nonneg⟩) : ℝ≥0)
  have hM_bound (n : ℕ) : (νs n : Measure ℝ≥0).real Set.univ ≤ M := by
    by_cases hn : n < N₀
    · have hle : (⟨(νs n : Measure ℝ≥0).real Set.univ, measureReal_nonneg⟩ : ℝ≥0) ≤
          Finset.sup (Finset.range (N₀ + 1)) fun k ↦
            ⟨(νs k : Measure ℝ≥0).real Set.univ, measureReal_nonneg⟩ :=
        Finset.le_sup
          (f := fun k ↦ (⟨(νs k : Measure ℝ≥0).real Set.univ, measureReal_nonneg⟩ : ℝ≥0))
          (Finset.mem_range.mpr (Nat.lt_succ_of_lt hn))
      exact le_trans (by exact_mod_cast hle) (le_max_right _ _)
    · have hlt := hN₀ n (not_lt.mp hn)
      rw [Real.dist_eq, abs_lt] at hlt
      exact le_trans (by linarith) (le_max_left _ _)
  have hM₀ : (ν₀ : Measure ℝ≥0).real Set.univ ≤ M := le_trans (by linarith) (le_max_left _ _)
  have h_sq_lim : Tendsto
      (fun n ↦ ∫ t : ℝ≥0, (TauCeti.laplaceTransform (νs n : Measure ℝ≥0) (t : ℝ) -
        TauCeti.laplaceTransform (ν₀ : Measure ℝ≥0) (t : ℝ)) ^ 2 ∂lam)
      atTop (𝓝 0) := by
    have h0 : (∫ _ : ℝ≥0, (0 : ℝ) ∂lam) = 0 := integral_zero _ _
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * M) ^ 2)
      (fun n ↦ ?_) (integrable_const _) (fun n ↦ ae_of_all _ fun t ↦ ?_)
      (ae_of_all _ fun t ↦ ?_)
    · have hprof₁ : IsLaplaceKernelProfile (TauCeti.laplaceTransform (νs n : Measure ℝ≥0)) :=
        ⟨(νs n : Measure ℝ≥0), inferInstance, fun _ _ ↦ rfl⟩
      have hprof₀ : IsLaplaceKernelProfile (TauCeti.laplaceTransform (ν₀ : Measure ℝ≥0)) :=
        ⟨(ν₀ : Measure ℝ≥0), inferInstance, fun _ _ ↦ rfl⟩
      have hc₁ : Continuous (fun t : ℝ≥0 ↦ TauCeti.laplaceTransform (νs n : Measure ℝ≥0) (t : ℝ)) :=
        hprof₁.continuousOn.comp_continuous continuous_subtype_val fun t ↦ t.coe_nonneg
      have hc₀ : Continuous (fun t : ℝ≥0 ↦ TauCeti.laplaceTransform (ν₀ : Measure ℝ≥0) (t : ℝ)) :=
        hprof₀.continuousOn.comp_continuous continuous_subtype_val fun t ↦ t.coe_nonneg
      exact (hc₁.sub hc₀).pow 2 |>.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hprof₁ : IsLaplaceKernelProfile (TauCeti.laplaceTransform (νs n : Measure ℝ≥0)) :=
        ⟨(νs n : Measure ℝ≥0), inferInstance, fun _ _ ↦ rfl⟩
      have hprof₀ : IsLaplaceKernelProfile (TauCeti.laplaceTransform (ν₀ : Measure ℝ≥0)) :=
        ⟨(ν₀ : Measure ℝ≥0), inferInstance, fun _ _ ↦ rfl⟩
      have h1 := hprof₁.nonneg_and_le_zero t.coe_nonneg
      have h2 := hprof₀.nonneg_and_le_zero t.coe_nonneg
      rw [TauCeti.laplaceTransform_zero] at h1 h2
      have h_abs : |TauCeti.laplaceTransform (νs n : Measure ℝ≥0) (t : ℝ) -
          TauCeti.laplaceTransform (ν₀ : Measure ℝ≥0) (t : ℝ)| ≤ 2 * M := by
        rw [abs_le]
        constructor <;> linarith [hM_bound n, hM₀]
      have h_abs_nn : 0 ≤ |TauCeti.laplaceTransform (νs n : Measure ℝ≥0) (t : ℝ) -
          TauCeti.laplaceTransform (ν₀ : Measure ℝ≥0) (t : ℝ)| := abs_nonneg _
      calc (TauCeti.laplaceTransform (νs n : Measure ℝ≥0) (t : ℝ) -
            TauCeti.laplaceTransform (ν₀ : Measure ℝ≥0) (t : ℝ)) ^ 2
        _ = |TauCeti.laplaceTransform (νs n : Measure ℝ≥0) (t : ℝ) -
            TauCeti.laplaceTransform (ν₀ : Measure ℝ≥0) (t : ℝ)| ^ 2 := (sq_abs _).symm
        _ ≤ (2 * M) ^ 2 := by nlinarith [h_abs_nn]
    · have hsub := (h_pt t).sub_const (TauCeti.laplaceTransform (ν₀ : Measure ℝ≥0) (t : ℝ))
      rw [sub_self] at hsub
      simpa using hsub.pow 2
  filter_upwards [Metric.tendsto_nhds.mp h_sq_lim (ε ^ 2) (by positivity)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hn
  rw [dist_eq_norm]
  let df := laplaceL2Embed lam (νs n) - laplaceL2Embed lam ν₀
  have hdiff_coe : (df : ℝ≥0 → ℝ) =ᵐ[lam] fun t ↦
      TauCeti.laplaceTransform (νs n : Measure ℝ≥0) (t : ℝ) -
        TauCeti.laplaceTransform (ν₀ : Measure ℝ≥0) (t : ℝ) := by
    filter_upwards [Lp.coeFn_sub (laplaceL2Embed lam (νs n)) (laplaceL2Embed lam ν₀),
      laplaceL2Embed_coeFn lam (νs n), laplaceL2Embed_coeFn lam ν₀] with t h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  have hnorm_sq : ‖df‖ ^ 2 = ∫ t : ℝ≥0,
      (TauCeti.laplaceTransform (νs n : Measure ℝ≥0) (t : ℝ) -
        TauCeti.laplaceTransform (ν₀ : Measure ℝ≥0) (t : ℝ)) ^ 2 ∂lam := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (hdiff_coe.mono fun t ht ↦ ?_)
    dsimp only
    rw [ht]
    simp [sq]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (hnorm_sq.trans_lt hn)

/-- The set $\Phi_\infty \subseteq L^2(\lambda; \mathbb{R})$ of Laplace transforms of finite
Borel measures on $[0, \infty)$ (Example 5.3). -/
@[expose, nolint defsWithUnderscore]
noncomputable def LaplaceKernelProfileSet
    (lam : Measure ℝ≥0) [IsProbabilityMeasure lam] : Set (Lp ℝ 2 lam) :=
  Set.range (laplaceL2Embed lam)

/-- **Disproof of Example 5.3 closedness claim**: For every full-support probability measure
$\lambda$ on $[0, \infty)$, the set $\Phi_\infty$ of Laplace transforms of finite Borel measures
on $[0, \infty)$ is **not** closed in $L^2(\lambda; \mathbb{R})$. -/
theorem not_isClosed_laplaceKernelProfileSet
    (lam : Measure ℝ≥0) [IsProbabilityMeasure lam] [lam.IsOpenPosMeasure] :
    ¬ IsClosed (LaplaceKernelProfileSet lam) := by
  intro hclosed
  by_cases h0 : lam {0} = 0
  · have h_decay : Tendsto
        (fun b : ℕ ↦ ∫ t : ℝ≥0, (Real.exp (-((b : ℝ) * (t : ℝ)))) ^ 2 ∂lam) atTop (𝓝 0) := by
      have hzero : (∫ _ : ℝ≥0, (0 : ℝ) ∂lam) = 0 := integral_zero _ _
      rw [← hzero]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun b ↦ (by fun_prop : Continuous fun t : ℝ≥0 ↦
          (Real.exp (-((b : ℝ) * (t : ℝ)))) ^ 2).aestronglyMeasurable)
        (integrable_const _)
        (fun b ↦ ae_of_all _ fun t ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hle : Real.exp (-((b : ℝ) * (t : ℝ))) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [t.coe_nonneg])
          nlinarith [Real.exp_nonneg (-((b : ℝ) * (t : ℝ)))])
        ?_
      have hae_pos : ∀ᵐ t : ℝ≥0 ∂lam, t ≠ 0 := by
        rw [ae_iff]
        simpa [not_not] using h0
      filter_upwards [hae_pos] with t ht
      have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.coe_nonneg (Ne.symm (NNReal.coe_ne_zero.mpr ht))
      have h_exp : Tendsto (fun b : ℕ ↦ Real.exp (-((b : ℝ) * (t : ℝ)))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
          (Filter.Tendsto.atTop_mul_const ht_pos tendsto_natCast_atTop_atTop))
      simpa using h_exp.pow 2
    let diracFM : ℕ → FiniteMeasure ℝ≥0 := fun b ↦ ⟨Measure.dirac (b : ℝ≥0), inferInstance⟩
    have h_choose (k : ℕ) : ∃ b : ℕ, ‖laplaceL2Embed lam (diracFM b)‖ ≤ (1 / 2 : ℝ) ^ k := by
      have h_sq_pos : 0 < ((1 / 2 : ℝ) ^ k) ^ 2 := by positivity
      obtain ⟨b, hb⟩ := (Metric.tendsto_nhds.mp h_decay (((1 / 2 : ℝ) ^ k) ^ 2) h_sq_pos).exists
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hb
      refine ⟨b, ?_⟩
      have hcoe : (laplaceL2Embed lam (diracFM b) : ℝ≥0 → ℝ) =ᵐ[lam]
          fun t : ℝ≥0 ↦ Real.exp (-((b : ℝ) * (t : ℝ))) := by
        refine (laplaceL2Embed_coeFn lam (diracFM b)).trans (ae_of_all _ fun t ↦ ?_)
        change TauCeti.laplaceTransform (Measure.dirac (b : ℝ≥0)) (t : ℝ) = _
        rw [TauCeti.laplaceTransform_dirac]
        simp only [NNReal.coe_natCast]
        congr 1
        ring
      have hnorm_sq : ‖laplaceL2Embed lam (diracFM b)‖ ^ 2 =
          ∫ t : ℝ≥0, (Real.exp (-((b : ℝ) * (t : ℝ)))) ^ 2 ∂lam := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae (hcoe.mono fun t ht ↦ ?_)
        dsimp only
        rw [ht]
        simp [sq]
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) (hnorm_sq.trans_le hb.le)
    let b : ℕ → ℕ := fun k ↦ (h_choose k).choose
    have hb_norm (k : ℕ) : ‖laplaceL2Embed lam (diracFM (b k))‖ ≤ (1 / 2 : ℝ) ^ k :=
      (h_choose k).choose_spec
    let νN : ℕ → FiniteMeasure ℝ≥0 := fun N ↦
      ⟨∑ k ∈ Finset.range N, Measure.dirac (b k : ℝ≥0), inferInstance⟩
    have h_embed_add (m₁ m₂ : FiniteMeasure ℝ≥0) :
        laplaceL2Embed lam ⟨(m₁ : Measure ℝ≥0) + (m₂ : Measure ℝ≥0), inferInstance⟩ =
          laplaceL2Embed lam m₁ + laplaceL2Embed lam m₂ := by
      ext1
      let m₁₂ : FiniteMeasure ℝ≥0 := ⟨(m₁ : Measure ℝ≥0) + (m₂ : Measure ℝ≥0), inferInstance⟩
      filter_upwards [laplaceL2Embed_coeFn lam m₁₂,
        Lp.coeFn_add (laplaceL2Embed lam m₁) (laplaceL2Embed lam m₂),
        laplaceL2Embed_coeFn lam m₁, laplaceL2Embed_coeFn lam m₂] with t hm₁₂ hadd hm₁ hm₂
      rw [hm₁₂, hadd, Pi.add_apply, hm₁, hm₂]
      exact TauCeti.laplaceTransform_add_measure (m₁ : Measure ℝ≥0) (m₂ : Measure ℝ≥0)
        (Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact Real.exp_le_one_iff.mpr (by nlinarith [t.coe_nonneg, x.coe_nonneg])))
        (Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact Real.exp_le_one_iff.mpr (by nlinarith [t.coe_nonneg, x.coe_nonneg])))
    have h_embed_eq (N : ℕ) :
        laplaceL2Embed lam (νN N) = ∑ k ∈ Finset.range N, laplaceL2Embed lam (diracFM (b k)) := by
      induction N with
      | zero =>
        ext1
        refine (laplaceL2Embed_coeFn lam (νN 0)).trans ?_
        filter_upwards [Lp.coeFn_zero ℝ 2 lam] with t ht
        simp [νN]
      | succ N ih =>
        have hsum_split : (∑ k ∈ Finset.range (N + 1), Measure.dirac (b k : ℝ≥0)) =
            (∑ k ∈ Finset.range N, Measure.dirac (b k : ℝ≥0)) + Measure.dirac (b N : ℝ≥0) :=
          Finset.sum_range_succ _ N
        have heq := h_embed_add (νN N) (diracFM (b N))
        have hν_eq : νN (N + 1) =
            ⟨(νN N : Measure ℝ≥0) + (diracFM (b N) : Measure ℝ≥0), inferInstance⟩ :=
          Subtype.ext hsum_split
        rw [hν_eq, heq, ih, Finset.sum_range_succ]
    have h_cauchy : CauchySeq (fun N ↦ laplaceL2Embed lam (νN N)) := by
      refine cauchySeq_of_summable_dist ?_
      refine Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg) (fun k ↦ ?_) summable_geometric_two
      rw [dist_eq_norm, h_embed_eq (k + 1), h_embed_eq k, Finset.sum_range_succ,
        sub_add_cancel_left, norm_neg]
      exact hb_norm k
    obtain ⟨g, hg_lim⟩ := cauchySeq_tendsto_of_complete h_cauchy
    have hg_mem : g ∈ LaplaceKernelProfileSet lam :=
      hclosed.mem_of_tendsto hg_lim (Eventually.of_forall fun N ↦ ⟨νN N, rfl⟩)
    rcases hg_mem with ⟨ν, hν_eq⟩
    obtain ⟨M, hM⟩ := exists_nat_gt ((ν : Measure ℝ≥0).real Set.univ)
    have hle_M_ae : ∀ N ≥ M, laplaceL2Embed lam (νN M) ≤ᵐ[lam] laplaceL2Embed lam (νN N) := by
      intro N hNM
      have h_sub_sum : ∀ t : ℝ≥0,
          TauCeti.laplaceTransform (νN M : Measure ℝ≥0) (t : ℝ) ≤
            TauCeti.laplaceTransform (νN N : Measure ℝ≥0) (t : ℝ) := by
        intro t
        have hM_eq : (νN M : Measure ℝ≥0) ≤ (νN N : Measure ℝ≥0) := by
          refine Measure.le_iff.mpr fun s _ ↦ ?_
          change (∑ k ∈ Finset.range M, Measure.dirac (b k : ℝ≥0)) s ≤
            (∑ k ∈ Finset.range N, Measure.dirac (b k : ℝ≥0)) s
          have h_sum_apply (t₀ : Finset ℕ) :
              (∑ k ∈ t₀, Measure.dirac (b k : ℝ≥0)) s =
                ∑ k ∈ t₀, (Measure.dirac (b k : ℝ≥0)) s := by
            induction t₀ using Finset.induction_on with
            | empty => simp
            | insert k t₀ hk ih =>
              rw [Finset.sum_insert hk, Finset.sum_insert hk, add_apply, ih]
          rw [h_sum_apply (Finset.range M), h_sum_apply (Finset.range N)]
          exact Finset.sum_le_sum_of_subset (Finset.range_mono hNM)
        rw [TauCeti.laplaceTransform_apply, TauCeti.laplaceTransform_apply]
        exact integral_mono_measure hM_eq
          (ae_of_all _ fun x ↦ Real.exp_nonneg _)
          (Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
            rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
            exact Real.exp_le_one_iff.mpr (by nlinarith [t.coe_nonneg, x.coe_nonneg])))
      filter_upwards [laplaceL2Embed_coeFn lam (νN M), laplaceL2Embed_coeFn lam (νN N)]
        with t h1 h2
      rw [h1, h2]
      exact h_sub_sum t
    let S : Set ℝ≥0 := {t | (g : ℝ≥0 → ℝ) t < (laplaceL2Embed lam (νN M) : ℝ≥0 → ℝ) t}
    have hS_meas : MeasurableSet S := measurableSet_lt (Lp.stronglyMeasurable g).measurable
      (Lp.stronglyMeasurable (laplaceL2Embed lam (νN M))).measurable
    let indS : Lp ℝ 2 lam := MeasureTheory.indicatorConstLp 2 hS_meas (measure_ne_top lam S) 1
    have h_inner_le : inner ℝ indS (laplaceL2Embed lam (νN M) - g) ≤ 0 := by
      have h_ev : ∀ N ≥ M,
          inner ℝ indS (laplaceL2Embed lam (νN M) - laplaceL2Embed lam (νN N)) ≤ 0 := by
        intro N hNM
        rw [L2.inner_def]
        refine integral_nonpos_of_ae ?_
        filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := lam) (s := S) (hs := hS_meas)
            (hμs := measure_ne_top lam S) (c := (1 : ℝ)),
          Lp.coeFn_sub (laplaceL2Embed lam (νN M)) (laplaceL2Embed lam (νN N)),
          hle_M_ae N hNM] with t hind hsub hle
        rw [hind, hsub, Pi.sub_apply]
        by_cases htS : t ∈ S
        · rw [Set.indicator_of_mem htS]
          simp
          linarith
        · rw [Set.indicator_of_notMem htS]
          simp
      have h_lim_in : Tendsto
          (fun N ↦ inner ℝ indS (laplaceL2Embed lam (νN M) - laplaceL2Embed lam (νN N)))
          atTop (𝓝 (inner ℝ indS (laplaceL2Embed lam (νN M) - g))) :=
        (Continuous.tendsto (continuous_const.inner (continuous_const.sub continuous_id)) g).comp
          hg_lim
      exact le_of_tendsto h_lim_in (Filter.eventually_atTop.mpr ⟨M, h_ev⟩)
    have h_ae_le : (laplaceL2Embed lam (νN M) : ℝ≥0 → ℝ) ≤ᵐ[lam] (g : ℝ≥0 → ℝ) := by
      rw [L2.inner_def] at h_inner_le
      have h_eq_set :
          (∫ t : ℝ≥0, inner ℝ ((indS : ℝ≥0 → ℝ) t)
              (((laplaceL2Embed lam (νN M) - g : Lp ℝ 2 lam) : ℝ≥0 → ℝ) t) ∂lam) =
            ∫ t in S, ((laplaceL2Embed lam (νN M) : ℝ≥0 → ℝ) t - (g : ℝ≥0 → ℝ) t) ∂lam := by
        have h1 : (fun t : ℝ≥0 ↦ inner ℝ ((indS : ℝ≥0 → ℝ) t)
              (((laplaceL2Embed lam (νN M) - g : Lp ℝ 2 lam) : ℝ≥0 → ℝ) t)) =ᵐ[lam]
            S.indicator (fun t : ℝ≥0 ↦
              (laplaceL2Embed lam (νN M) : ℝ≥0 → ℝ) t - (g : ℝ≥0 → ℝ) t) := by
          filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := lam) (s := S) (hs := hS_meas)
              (hμs := measure_ne_top lam S) (c := (1 : ℝ)),
            Lp.coeFn_sub (laplaceL2Embed lam (νN M)) g] with t hind hsub
          rw [hind, hsub, Pi.sub_apply]
          by_cases htS : t ∈ S
          · rw [Set.indicator_of_mem htS, Set.indicator_of_mem htS]
            simp
          · rw [Set.indicator_of_notMem htS, Set.indicator_of_notMem htS]
            simp
        rw [integral_congr_ae h1, integral_indicator hS_meas]
      rw [h_eq_set] at h_inner_le
      have h_int_S : IntegrableOn
          (fun t : ℝ≥0 ↦ (laplaceL2Embed lam (νN M) : ℝ≥0 → ℝ) t - (g : ℝ≥0 → ℝ) t) S lam :=
        ((Lp.memLp (laplaceL2Embed lam (νN M))).integrable one_le_two).sub
          ((Lp.memLp g).integrable one_le_two) |>.integrableOn
      have h_nonneg_S : ∀ᵐ t ∂(lam.restrict S),
          0 ≤ (laplaceL2Embed lam (νN M) : ℝ≥0 → ℝ) t - (g : ℝ≥0 → ℝ) t := by
        rw [ae_restrict_iff' hS_meas]
        exact ae_of_all _ fun t htS ↦ sub_nonneg.mpr (le_of_lt htS)
      have h_zero_S : (∫ t in S,
          ((laplaceL2Embed lam (νN M) : ℝ≥0 → ℝ) t - (g : ℝ≥0 → ℝ) t) ∂lam) = 0 :=
        le_antisymm h_inner_le (integral_nonneg_of_ae h_nonneg_S)
      have h_ae_zero_S : ∀ᵐ t ∂(lam.restrict S),
          ((laplaceL2Embed lam (νN M) : ℝ≥0 → ℝ) t - (g : ℝ≥0 → ℝ) t) = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae h_nonneg_S h_int_S).mp h_zero_S
      rw [ae_restrict_iff' hS_meas] at h_ae_zero_S
      filter_upwards [h_ae_zero_S] with t ht
      by_contra hlt
      push Not at hlt
      have h0_eq := ht hlt
      linarith
    have h_sum_le_ν : ∀ᵐ t : ℝ≥0 ∂lam,
        (∑ k ∈ Finset.range M, Real.exp (-((b k : ℝ) * (t : ℝ)))) ≤
          TauCeti.laplaceTransform (ν : Measure ℝ≥0) (t : ℝ) := by
      have h_coe_M : (laplaceL2Embed lam (νN M) : ℝ≥0 → ℝ) =ᵐ[lam]
          fun t : ℝ≥0 ↦ ∑ k ∈ Finset.range M, Real.exp (-((b k : ℝ) * (t : ℝ))) := by
        refine (laplaceL2Embed_coeFn lam (νN M)).trans (ae_of_all _ fun t ↦ ?_)
        change TauCeti.laplaceTransform
          (∑ k ∈ Finset.range M, Measure.dirac (b k : ℝ≥0)) (t : ℝ) = _
        rw [TauCeti.laplaceTransform_apply]
        have h_sum_dirac (s : Finset ℕ) :
            (∫ x : ℝ≥0, Real.exp (-((t : ℝ) * (x : ℝ))) ∂(∑ k ∈ s, Measure.dirac (b k : ℝ≥0))) =
              ∑ k ∈ s, Real.exp (-((b k : ℝ) * (t : ℝ))) := by
          induction s using Finset.induction_on with
          | empty => simp
          | insert k s hk ih =>
            rw [Finset.sum_insert hk, Finset.sum_insert hk]
            have hadd := integral_add_measure (μ := Measure.dirac (b k : ℝ≥0))
              (ν := ∑ j ∈ s, Measure.dirac (b j : ℝ≥0))
              (f := fun x : ℝ≥0 ↦ Real.exp (-((t : ℝ) * (x : ℝ))))
              (Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
                rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
                exact Real.exp_le_one_iff.mpr (by nlinarith [t.coe_nonneg, x.coe_nonneg])))
              (Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
                rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
                exact Real.exp_le_one_iff.mpr (by nlinarith [t.coe_nonneg, x.coe_nonneg])))
            rw [hadd, ih, integral_dirac' _ (b k : ℝ≥0) (by fun_prop : Continuous fun x : ℝ≥0 ↦
              Real.exp (-((t : ℝ) * (x : ℝ)))).stronglyMeasurable]
            congr 1
            simp only [NNReal.coe_natCast]
            congr 1
            ring
        exact h_sum_dirac (Finset.range M)
      have h_coe_ν : (g : ℝ≥0 → ℝ) =ᵐ[lam]
          fun t : ℝ≥0 ↦ TauCeti.laplaceTransform (ν : Measure ℝ≥0) (t : ℝ) := by
        rw [← hν_eq]
        exact laplaceL2Embed_coeFn lam ν
      filter_upwards [h_ae_le, h_coe_M, h_coe_ν] with t h1 h2 h3
      linarith
    let fsum : ℝ≥0 → ℝ := fun t ↦ ∑ k ∈ Finset.range M, Real.exp (-((b k : ℝ) * (t : ℝ)))
    have hfsum_cont : Continuous fsum := by fun_prop
    have hfsum0 : fsum 0 = (M : ℝ) := by simp [fsum]
    let U : Set ℝ≥0 := {t | (ν : Measure ℝ≥0).real Set.univ < fsum t}
    have hU_open : IsOpen U := isOpen_lt continuous_const hfsum_cont
    have hU_ne : U.Nonempty := ⟨0, by dsimp only [U, Set.mem_ofPred_eq]; rw [hfsum0]; exact hM⟩
    have hU_pos : 0 < lam U := hU_open.measure_pos lam hU_ne
    have h_disj : U ∩ {t | fsum t ≤ TauCeti.laplaceTransform (ν : Measure ℝ≥0) (t : ℝ)} = ∅ := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and,
        not_le]
      intro htU
      have hprof : IsLaplaceKernelProfile (TauCeti.laplaceTransform (ν : Measure ℝ≥0)) :=
        ⟨(ν : Measure ℝ≥0), inferInstance, fun _ _ ↦ rfl⟩
      have h_le0 := (hprof.nonneg_and_le_zero t.coe_nonneg).2.trans_eq
        (TauCeti.laplaceTransform_zero _)
      exact h_le0.trans_lt htU
    have hsub : U ⊆ {t | ¬ fsum t ≤ TauCeti.laplaceTransform (ν : Measure ℝ≥0) (t : ℝ)} := by
      intro t htU hle
      have : t ∈ U ∩ {t | fsum t ≤ TauCeti.laplaceTransform (ν : Measure ℝ≥0) (t : ℝ)} :=
        ⟨htU, hle⟩
      rw [h_disj] at this
      exact this
    have hle0 : lam U ≤ 0 := (measure_mono hsub).trans (ae_iff.mp h_sum_le_ν).le
    exact hU_pos.not_ge hle0
  · let νn : ℕ → FiniteMeasure ℝ≥0 := fun n ↦ ⟨Measure.dirac (n : ℝ≥0), inferInstance⟩
    let gFun : ℝ≥0 → ℝ := fun t ↦ if t = 0 then 1 else 0
    have hg_memLp : MemLp gFun 2 lam :=
      MemLp.of_bound
        (Measurable.ite (isClosed_singleton : IsClosed ({0} : Set ℝ≥0)).measurableSet
          measurable_const measurable_const).aestronglyMeasurable
        1 (ae_of_all _ fun t ↦ by
          dsimp only [gFun]
          split_ifs <;> simp)
    let g : Lp ℝ 2 lam := hg_memLp.toLp gFun
    have hg_coe : (g : ℝ≥0 → ℝ) =ᵐ[lam] gFun := MemLp.coeFn_toLp _
    have h_tendsto : Tendsto (fun n ↦ laplaceL2Embed lam (νn n)) atTop (𝓝 g) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have h_int_lim : Tendsto
          (fun n : ℕ ↦ ∫ t : ℝ≥0, (Real.exp (-((n : ℝ) * (t : ℝ))) - gFun t) ^ 2 ∂lam)
          atTop (𝓝 0) := by
        have hzero : (∫ _ : ℝ≥0, (0 : ℝ) ∂lam) = 0 := integral_zero _ _
        rw [← hzero]
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ (4 : ℝ))
          (fun n : ℕ ↦ (((by fun_prop : Continuous fun t : ℝ≥0 ↦
            Real.exp (-((n : ℝ) * (t : ℝ)))).aestronglyMeasurable.sub
            hg_memLp.aestronglyMeasurable).pow 2))
          (integrable_const _)
          (fun n : ℕ ↦ ae_of_all _ fun t ↦ ?_)
          (ae_of_all _ fun t ↦ ?_)
        · rw [Real.norm_of_nonneg (sq_nonneg _)]
          have h1 : |Real.exp (-((n : ℝ) * (t : ℝ))) - gFun t| ≤ 2 := by
            have he1 : |Real.exp (-((n : ℝ) * (t : ℝ)))| ≤ 1 := by
              rw [abs_of_nonneg (Real.exp_nonneg _)]
              exact Real.exp_le_one_iff.mpr (by nlinarith [t.coe_nonneg])
            have hg1 : |gFun t| ≤ 1 := by
              dsimp only [gFun]
              split_ifs <;> norm_num
            exact (abs_sub _ _).trans (by linarith)
          calc (Real.exp (-((n : ℝ) * (t : ℝ))) - gFun t) ^ 2
            _ = |Real.exp (-((n : ℝ) * (t : ℝ))) - gFun t| ^ 2 := (sq_abs _).symm
            _ ≤ 4 := by nlinarith [abs_nonneg (Real.exp (-((n : ℝ) * (t : ℝ))) - gFun t)]
        · by_cases ht : t = 0
          · simp [gFun, ht]
          · have ht_pos : 0 < (t : ℝ) :=
              lt_of_le_of_ne t.coe_nonneg (Ne.symm (NNReal.coe_ne_zero.mpr ht))
            have h_exp : Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) * (t : ℝ)))) atTop (𝓝 0) :=
              Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
                (Filter.Tendsto.atTop_mul_const ht_pos tendsto_natCast_atTop_atTop))
            simpa [gFun, ht] using (h_exp.sub_const 0).pow 2
      filter_upwards [Metric.tendsto_nhds.mp h_int_lim (ε ^ 2) (by positivity)] with n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hn
      rw [dist_eq_norm]
      let df := laplaceL2Embed lam (νn n) - g
      have h_coe_n : (laplaceL2Embed lam (νn n) : ℝ≥0 → ℝ) =ᵐ[lam]
          fun t : ℝ≥0 ↦ Real.exp (-((n : ℝ) * (t : ℝ))) := by
        refine (laplaceL2Embed_coeFn lam (νn n)).trans (ae_of_all _ fun t ↦ ?_)
        change TauCeti.laplaceTransform (Measure.dirac (n : ℝ≥0)) (t : ℝ) = _
        rw [TauCeti.laplaceTransform_dirac]
        simp only [NNReal.coe_natCast]
        congr 1
        ring
      have hdiff_coe : (df : ℝ≥0 → ℝ) =ᵐ[lam]
          fun t ↦ Real.exp (-((n : ℝ) * (t : ℝ))) - gFun t := by
        filter_upwards [Lp.coeFn_sub (laplaceL2Embed lam (νn n)) g, h_coe_n, hg_coe] with t h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3]
      have hnorm_sq : ‖df‖ ^ 2 =
          ∫ t : ℝ≥0, (Real.exp (-((n : ℝ) * (t : ℝ))) - gFun t) ^ 2 ∂lam := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae (hdiff_coe.mono fun t ht ↦ ?_)
        dsimp only
        rw [ht]
        simp [sq]
      exact lt_of_pow_lt_pow_left₀ 2 hε.le (hnorm_sq.trans_lt hn)
    have hg_mem : g ∈ LaplaceKernelProfileSet lam :=
      hclosed.mem_of_tendsto h_tendsto (Eventually.of_forall fun n ↦ ⟨νn n, rfl⟩)
    rcases hg_mem with ⟨ν, hν_eq⟩
    have hae : (fun t : ℝ≥0 ↦ TauCeti.laplaceTransform (ν : Measure ℝ≥0) (t : ℝ)) =ᵐ[lam] gFun := by
      filter_upwards [laplaceL2Embed_coeFn lam ν, hg_coe] with t h1 h2
      rw [← h1, hν_eq, h2]
    have h_at_0 : TauCeti.laplaceTransform (ν : Measure ℝ≥0) 0 = 1 := by
      by_contra hne
      have hsub : ({0} : Set ℝ≥0) ⊆
          {t : ℝ≥0 | TauCeti.laplaceTransform (ν : Measure ℝ≥0) (t : ℝ) ≠ gFun t} := by
        intro t ht
        rw [Set.mem_singleton_iff.mp ht]
        simpa [gFun] using hne
      have hle : lam {0} ≤ 0 := (measure_mono hsub).trans (ae_iff.mp hae).le
      exact h0 (le_antisymm hle zero_le)
    have h_pos_0 : ∀ t : ℝ≥0, 0 < t → TauCeti.laplaceTransform (ν : Measure ℝ≥0) (t : ℝ) = 0 := by
      intro t ht
      have hprof : IsLaplaceKernelProfile (TauCeti.laplaceTransform (ν : Measure ℝ≥0)) :=
        ⟨(ν : Measure ℝ≥0), inferInstance, fun _ _ ↦ rfl⟩
      have hcont : Continuous (fun s : ℝ≥0 ↦ TauCeti.laplaceTransform (ν : Measure ℝ≥0) (s : ℝ)) :=
        hprof.continuousOn.comp_continuous continuous_subtype_val fun s ↦ s.coe_nonneg
      have h_seq : ∃ seq : ℕ → ℝ≥0, Tendsto seq atTop (𝓝 t) ∧
          ∀ k, TauCeti.laplaceTransform (ν : Measure ℝ≥0) (seq k : ℝ) = 0 := by
        have h_ex (k : ℕ) : ∃ s' ∈ Metric.ball t (1 / ((k : ℝ) + 1)) ∩ Set.Ioi (0 : ℝ≥0),
            TauCeti.laplaceTransform (ν : Measure ℝ≥0) (s' : ℝ) = gFun s' := by
          let V : Set ℝ≥0 := Metric.ball t (1 / ((k : ℝ) + 1)) ∩ Set.Ioi (0 : ℝ≥0)
          have hV_open : IsOpen V := Metric.isOpen_ball.inter isOpen_Ioi
          have hV_ne : V.Nonempty := ⟨t, Metric.mem_ball_self (by positivity), ht⟩
          have hV_pos : 0 < lam V := hV_open.measure_pos lam hV_ne
          by_contra hnone
          push Not at hnone
          have hsub : V ⊆ {s' : ℝ≥0 |
              TauCeti.laplaceTransform (ν : Measure ℝ≥0) (s' : ℝ) ≠ gFun s'} :=
            fun s' hs' ↦ hnone s' hs'
          have hle : lam V ≤ 0 := (measure_mono hsub).trans (ae_iff.mp hae).le
          exact hV_pos.not_ge hle
        refine ⟨fun k ↦ (h_ex k).choose, ?_, fun k ↦ ?_⟩
        · rw [Metric.tendsto_nhds]
          intro ε hε
          obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
          filter_upwards [Filter.eventually_ge_atTop K] with k hk
          have hmem := (h_ex k).choose_spec.1.1
          rw [Metric.mem_ball] at hmem
          have hle : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
          exact lt_trans hmem (hle.trans_lt hK)
        · have hmem := (h_ex k).choose_spec
          rw [hmem.2]
          dsimp only [gFun]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_gt hmem.1.2)
      obtain ⟨seq, hseq_lim, hseq0⟩ := h_seq
      have h_lim : Tendsto (fun k ↦ TauCeti.laplaceTransform (ν : Measure ℝ≥0) (seq k : ℝ)) atTop
          (𝓝 (TauCeti.laplaceTransform (ν : Measure ℝ≥0) (t : ℝ))) :=
        (hcont.tendsto t).comp hseq_lim
      simp_rw [hseq0] at h_lim
      exact tendsto_nhds_unique h_lim tendsto_const_nhds
    have hprof : IsLaplaceKernelProfile (TauCeti.laplaceTransform (ν : Measure ℝ≥0)) :=
      ⟨(ν : Measure ℝ≥0), inferInstance, fun _ _ ↦ rfl⟩
    have hcont : Continuous (fun s : ℝ≥0 ↦ TauCeti.laplaceTransform (ν : Measure ℝ≥0) (s : ℝ)) :=
      hprof.continuousOn.comp_continuous continuous_subtype_val fun s ↦ s.coe_nonneg
    have h_to_0 : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)).toNNReal) atTop (𝓝 (0 : ℝ≥0)) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 := (continuous_real_toNNReal.tendsto 0).comp h1
      rw [Real.toNNReal_zero] at h2
      exact h2
    have h_lim : Tendsto
        (fun k : ℕ ↦ TauCeti.laplaceTransform (ν : Measure ℝ≥0)
          (((1 / ((k : ℝ) + 1)).toNNReal : ℝ≥0) : ℝ))
        atTop (𝓝 (TauCeti.laplaceTransform (ν : Measure ℝ≥0) 0)) :=
      (hcont.tendsto 0).comp h_to_0
    have h_k_0 : ∀ k : ℕ,
        TauCeti.laplaceTransform (ν : Measure ℝ≥0) (((1 / ((k : ℝ) + 1)).toNNReal : ℝ≥0) : ℝ) =
          0 := by
      intro k
      refine h_pos_0 _ ?_
      rw [Real.toNNReal_pos]
      positivity
    simp_rw [h_k_0] at h_lim
    have h0_eq_0 : TauCeti.laplaceTransform (ν : Measure ℝ≥0) 0 = 0 :=
      tendsto_nhds_unique h_lim tendsto_const_nhds
    exact one_ne_zero (h_at_0.symm.trans h0_eq_0)

/-- Laplace transform of a finite Borel measure on $[0, \infty)$ viewed as an element of
$C([0, \infty), \mathbb{R})$ equipped with the topology of compact convergence
(`ContinuousMap.compactOpen`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def laplaceContinuous (ν : FiniteMeasure ℝ≥0) : C(ℝ≥0, ℝ) where
  toFun t := TauCeti.laplaceTransform (ν : Measure ℝ≥0) (t : ℝ)
  continuous_toFun :=
    have : IsFiniteMeasure (ν : Measure ℝ≥0) := inferInstance
    let hprof : IsLaplaceKernelProfile (TauCeti.laplaceTransform (ν : Measure ℝ≥0)) :=
      ⟨(ν : Measure ℝ≥0), inferInstance, fun _ _ ↦ rfl⟩
    hprof.continuousOn.comp_continuous continuous_subtype_val fun t ↦ t.coe_nonneg

/-- The space $\Phi_\infty \subseteq C([0, \infty), \mathbb{R})$ of Laplace transforms of finite
Borel measures on $[0, \infty)$, carrying the concrete topology of compact convergence
(`ContinuousMap.compactOpen`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def LaplaceKernelProfileSpace : Set C(ℝ≥0, ℝ) :=
  Set.range laplaceContinuous

@[nolint defsWithUnderscore]
noncomputable instance instMeasurableSpaceLaplaceKernelProfileSpace :
    MeasurableSpace LaplaceKernelProfileSpace := borel LaplaceKernelProfileSpace

instance instBorelSpaceLaplaceKernelProfileSpace : BorelSpace LaplaceKernelProfileSpace := ⟨rfl⟩

private lemma abs_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  suffices h : ∀ u v : ℝ, 0 ≤ u → u ≤ v → Real.exp (-u) - Real.exp (-v) ≤ v - u by
    rcases le_total a b with hab | hba
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hab))),
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
      exact h a b ha hab
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hba))),
        abs_of_nonneg (sub_nonneg.mpr hba)]
      exact h b a hb hba
  intro u v hu huv
  have h1 : 1 - (v - u) ≤ Real.exp (-(v - u)) := by
    linarith [Real.add_one_le_exp (-(v - u))]
  have h2 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h3 : Real.exp (-v) = Real.exp (-u) * Real.exp (-(v - u)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h3]
  have h4 : 1 - Real.exp (-(v - u)) ≤ v - u := by linarith
  nlinarith [Real.exp_nonneg (-u)]

private lemma tendsto_coclosedCompact_nnreal_of_support {f : ℝ≥0 → ℝ} (R : ℝ≥0)
    (hf : ∀ x : ℝ≥0, R ≤ x → f x = 0) :
    Tendsto f (coclosedCompact ℝ≥0) (𝓝 0) := by
  rw [coclosedCompact_eq_cocompact, Filter.hasBasis_cocompact.tendsto_left_iff]
  intro s hs
  refine ⟨Set.Icc (0 : ℝ≥0) R, isCompact_Icc, fun x hx ↦ ?_⟩
  have hR : R ≤ x := le_of_lt (not_le.mp fun h ↦ hx ⟨zero_le, h⟩)
  rw [hf x hR]
  exact mem_of_mem_nhds hs

private lemma laplace_stoneWeierstrass_approx
    (f : C(ℝ≥0, ℝ)) (hf : Tendsto f (coclosedCompact ℝ≥0) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (c : ℕ → ℝ), ∀ x : ℝ≥0,
      |f x - ∑ k ∈ Finset.range (m + 1), c k * Real.exp (-((k : ℝ) * (x : ℝ)))| < ε := by
  let F : C(OnePoint ℝ≥0, ℝ) := OnePoint.continuousMapMk f 0 hf
  let e1_fun : C(ℝ≥0, ℝ) := ⟨fun x : ℝ≥0 ↦ Real.exp (-(x : ℝ)), by fun_prop⟩
  have he1_lim : Tendsto e1_fun (coclosedCompact ℝ≥0) (𝓝 0) := by
    rw [coclosedCompact_eq_cocompact, Filter.hasBasis_cocompact.tendsto_left_iff]
    intro s hs
    obtain ⟨δ, hδ_pos, hδs⟩ := Metric.mem_nhds_iff.mp hs
    obtain ⟨R, hR⟩ :=
      (Real.tendsto_exp_atBot.eventually (eventually_lt_nhds hδ_pos)).exists_forall_of_atBot
    let R0 : ℝ≥0 := max (-R).toNNReal 0
    refine ⟨Set.Icc (0 : ℝ≥0) R0, isCompact_Icc, fun x hx ↦ hδs ?_⟩
    have hx_gt : R0 < x := not_le.mp fun h ↦ hx ⟨zero_le, h⟩
    have hx_le : -(x : ℝ) ≤ R := by
      have h1 : (-R : ℝ) ≤ R0 := le_trans (Real.le_coe_toNNReal (-R))
        (by exact_mod_cast le_max_left (-R).toNNReal 0)
      linarith [NNReal.coe_lt_coe.mpr hx_gt]
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    change |Real.exp (-(x : ℝ))| < δ
    rw [abs_of_nonneg (Real.exp_nonneg _)]
    exact hR (-(x : ℝ)) hx_le
  let e1 : C(OnePoint ℝ≥0, ℝ) := OnePoint.continuousMapMk e1_fun 0 he1_lim
  have he1_inj : Function.Injective e1 := by
    intro z₁ z₂ hz
    induction z₁ using OnePoint.rec with
    | infty =>
      induction z₂ using OnePoint.rec with
      | infty => rfl
      | coe y =>
        exfalso
        have h0 : e1 (OnePoint.infty : OnePoint ℝ≥0) = 0 := rfl
        have hy : e1 (y : OnePoint ℝ≥0) = Real.exp (-(y : ℝ)) := rfl
        rw [h0, hy] at hz
        exact (Real.exp_pos (-(y : ℝ))).ne hz
    | coe x =>
      induction z₂ using OnePoint.rec with
      | infty =>
        exfalso
        have hx : e1 (x : OnePoint ℝ≥0) = Real.exp (-(x : ℝ)) := rfl
        have h0 : e1 (OnePoint.infty : OnePoint ℝ≥0) = 0 := rfl
        rw [hx, h0] at hz
        exact (Real.exp_pos (-(x : ℝ))).ne' hz
      | coe y =>
        have hx : e1 (x : OnePoint ℝ≥0) = Real.exp (-(x : ℝ)) := rfl
        have hy : e1 (y : OnePoint ℝ≥0) = Real.exp (-(y : ℝ)) := rfl
        rw [hx, hy] at hz
        have hxy : -(x : ℝ) = -(y : ℝ) := Real.exp_injective hz
        have hcoe : (x : ℝ) = (y : ℝ) := by linarith
        exact congrArg OnePoint.some (NNReal.coe_injective hcoe)
  let A : Subalgebra ℝ C(OnePoint ℝ≥0, ℝ) := Algebra.adjoin ℝ ({e1} : Set C(OnePoint ℝ≥0, ℝ))
  have hA_sep : A.SeparatesPoints := by
    intro z₁ z₂ hz
    refine ⟨e1, ⟨e1, Algebra.subset_adjoin rfl, rfl⟩, fun h ↦ hz (he1_inj h)⟩
  obtain ⟨⟨g, hg_mem⟩, hg_dist⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints A hA_sep F ε hε
  let P : C(OnePoint ℝ≥0, ℝ) → Prop := fun h ↦
    ∃ (m : ℕ) (c : ℕ → ℝ), h = ∑ k ∈ Finset.range (m + 1), c k • e1 ^ k
  have hP_monomial (a : ℝ) (k : ℕ) : P (a • e1 ^ k) := by
    refine ⟨k, fun j ↦ if j = k then a else 0, ?_⟩
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      simp [hjk]
    · intro hk
      exact False.elim (hk (Finset.mem_range.mpr (Nat.lt_succ_self k)))
  have hP_zero : P 0 := ⟨0, fun _ ↦ 0, by simp⟩
  have hP_add {h₁ h₂ : C(OnePoint ℝ≥0, ℝ)} (hP₁ : P h₁) (hP₂ : P h₂) : P (h₁ + h₂) := by
    rcases hP₁ with ⟨m₁, c₁, rfl⟩
    rcases hP₂ with ⟨m₂, c₂, rfl⟩
    let m := max m₁ m₂
    let d₁ : ℕ → ℝ := fun k ↦ if k ≤ m₁ then c₁ k else 0
    let d₂ : ℕ → ℝ := fun k ↦ if k ≤ m₂ then c₂ k else 0
    refine ⟨m, fun k ↦ d₁ k + d₂ k, ?_⟩
    have hs₁ : ∑ k ∈ Finset.range (m₁ + 1), c₁ k • e1 ^ k =
        ∑ k ∈ Finset.range (m + 1), d₁ k • e1 ^ k := by
      have hcongr : ∑ k ∈ Finset.range (m₁ + 1), c₁ k • e1 ^ k =
          ∑ k ∈ Finset.range (m₁ + 1), d₁ k • e1 ^ k := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ m₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        simp [d₁, hk_le]
      rw [hcongr]
      refine Finset.sum_subset
        (Finset.range_mono (Nat.succ_le_succ (le_max_left m₁ m₂))) fun k hk hkn ↦ ?_
      have hgt : ¬ k ≤ m₁ := fun hk' ↦
        hkn (Finset.mem_range.mpr (Nat.lt_succ_of_le hk'))
      simp [d₁, hgt]
    have hs₂ : ∑ k ∈ Finset.range (m₂ + 1), c₂ k • e1 ^ k =
        ∑ k ∈ Finset.range (m + 1), d₂ k • e1 ^ k := by
      have hcongr : ∑ k ∈ Finset.range (m₂ + 1), c₂ k • e1 ^ k =
          ∑ k ∈ Finset.range (m₂ + 1), d₂ k • e1 ^ k := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ m₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        simp [d₂, hk_le]
      rw [hcongr]
      refine Finset.sum_subset
        (Finset.range_mono (Nat.succ_le_succ (le_max_right m₁ m₂))) fun k hk hkn ↦ ?_
      have hgt : ¬ k ≤ m₂ := fun hk' ↦
        hkn (Finset.mem_range.mpr (Nat.lt_succ_of_le hk'))
      simp [d₂, hgt]
    rw [hs₁, hs₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_smul]
  have hP_sum {ι : Type} (s : Finset ι) (u : ι → C(OnePoint ℝ≥0, ℝ))
      (hu : ∀ i ∈ s, P (u i)) : P (∑ i ∈ s, u i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using hP_zero
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact hP_add (hu a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))
  have hP_mul {h₁ h₂ : C(OnePoint ℝ≥0, ℝ)} (hP₁ : P h₁) (hP₂ : P h₂) : P (h₁ * h₂) := by
    rcases hP₁ with ⟨m₁, c₁, rfl⟩
    rcases hP₂ with ⟨m₂, c₂, rfl⟩
    rw [Finset.sum_mul]
    refine hP_sum (Finset.range (m₁ + 1)) _ fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine hP_sum (Finset.range (m₂ + 1)) _ fun j _ ↦ ?_
    have hmul : (c₁ i • e1 ^ i) * (c₂ j • e1 ^ j) = (c₁ i * c₂ j) • e1 ^ (i + j) := by
      ext z
      simp [pow_add]
      ring
    rw [hmul]
    exact hP_monomial (c₁ i * c₂ j) (i + j)
  have hg_P : P g := by
    refine Algebra.adjoin_induction ?_ ?_ (fun _ _ _ _ ha hb ↦ hP_add ha hb)
      (fun _ _ _ _ ha hb ↦ hP_mul ha hb) hg_mem
    · rintro u hu
      rw [Set.mem_singleton_iff.mp hu]
      simpa using hP_monomial 1 1
    · intro r
      simpa [Algebra.algebraMap_eq_smul_one] using hP_monomial r 0
  rcases hg_P with ⟨m, c, hg_eq⟩
  refine ⟨m, c, fun x ↦ ?_⟩
  have hx_diff : |(g : C(OnePoint ℝ≥0, ℝ)) (x : OnePoint ℝ≥0) - F (x : OnePoint ℝ≥0)| < ε := by
    have h1 := ContinuousMap.norm_coe_le_norm ((g : C(OnePoint ℝ≥0, ℝ)) - F) (x : OnePoint ℝ≥0)
    exact lt_of_le_of_lt h1 hg_dist
  have hF_x : F (x : OnePoint ℝ≥0) = f x := rfl
  have hg_x : (g : C(OnePoint ℝ≥0, ℝ)) (x : OnePoint ℝ≥0) =
      ∑ k ∈ Finset.range (m + 1), c k * Real.exp (-((k : ℝ) * (x : ℝ))) := by
    rw [hg_eq]
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul, Pi.smul_apply,
      smul_eq_mul, ContinuousMap.coe_pow, Pi.pow_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have he1_x : e1 (x : OnePoint ℝ≥0) = Real.exp (-(x : ℝ)) := rfl
    rw [he1_x, ← Real.exp_nat_mul]
    congr 2
    ring
  rw [hF_x, hg_x, abs_sub_comm] at hx_diff
  exact hx_diff

private lemma nnreal_tight_compl_lt (ν : FiniteMeasure ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℕ, 0 < R ∧ (ν : Measure ℝ≥0).real (Set.Iic (R : ℝ≥0))ᶜ < δ := by
  have h_iic_lim : Tendsto
      (fun R : ℕ ↦ (ν : Measure ℝ≥0) (Set.Iic (R : ℝ≥0)))
      atTop (𝓝 ((ν : Measure ℝ≥0) Set.univ)) := by
    have h_univ : (⋃ R : ℕ, Set.Iic (R : ℝ≥0)) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_univ, iff_true]
      exact exists_nat_ge x
    have h_mono : Monotone (fun R : ℕ ↦ Set.Iic (R : ℝ≥0)) :=
      fun a b hab ↦ Set.Iic_subset_Iic.mpr (Nat.cast_le.mpr hab)
    have h_lim := tendsto_measure_iUnion_atTop (μ := (ν : Measure ℝ≥0)) h_mono
    rw [h_univ] at h_lim
    exact h_lim
  have h_real_lim : Tendsto
      (fun R : ℕ ↦ (ν : Measure ℝ≥0).real (Set.Iic (R : ℝ≥0)))
      atTop (𝓝 ((ν : Measure ℝ≥0).real Set.univ)) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h_iic_lim
  have h_compl : Tendsto
      (fun R : ℕ ↦ (ν : Measure ℝ≥0).real (Set.Iic (R : ℝ≥0))ᶜ) atTop (𝓝 0) := by
    have h_eq (R : ℕ) : (ν : Measure ℝ≥0).real (Set.Iic (R : ℝ≥0))ᶜ =
        (ν : Measure ℝ≥0).real Set.univ - (ν : Measure ℝ≥0).real (Set.Iic (R : ℝ≥0)) :=
      measureReal_compl measurableSet_Iic
    simp_rw [h_eq]
    simpa using (tendsto_const_nhds (x := (ν : Measure ℝ≥0).real Set.univ)).sub h_real_lim
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp (h_compl.eventually (gt_mem_nhds hδ))
  exact ⟨max R₀ 1, by omega, hR₀ _ (le_max_left _ _)⟩

/-- Homeomorphism between $\mathcal{M}_+([0, \infty))$ (narrow/weak convergence) and
$\Phi_\infty \subseteq C([0, \infty), \mathbb{R})$ (compact convergence) via Laplace transforms
(Example 5.3). -/
@[expose, nolint defsWithUnderscore]
noncomputable def laplaceKernelProfileSpaceHomeomorph :
    FiniteMeasure ℝ≥0 ≃ₜ LaplaceKernelProfileSpace :=
  let toL : FiniteMeasure ℝ≥0 → LaplaceKernelProfileSpace :=
    fun ν ↦ ⟨laplaceContinuous ν, ⟨ν, rfl⟩⟩
  have h_inj : Function.Injective toL := by
    intro μ ν h
    have hnat : ∀ n : ℕ,
        TauCeti.laplaceTransform (μ : Measure ℝ≥0) n =
          TauCeti.laplaceTransform (ν : Measure ℝ≥0) n := fun n ↦ by
      have h0 := congrArg (fun f : LaplaceKernelProfileSpace ↦ f.1 (n : ℝ≥0)) h
      simpa [toL, laplaceContinuous] using h0
    exact Subtype.ext
      (TauCeti.Measure.ext_of_forall_laplaceTransform_natCast_eq
        (μ := (μ : Measure ℝ≥0)) (ν := (ν : Measure ℝ≥0)) hnat)
  have h_surj : Function.Surjective toL := by
    rintro ⟨f, ν, rfl⟩
    exact ⟨ν, rfl⟩
  let e : FiniteMeasure ℝ≥0 ≃ LaplaceKernelProfileSpace :=
    Equiv.ofBijective toL ⟨h_inj, h_surj⟩
  { toEquiv := e
    continuous_toFun := by
      have : PolishSpace (FiniteMeasure ℝ≥0) := inferInstance
      refine continuous_iff_seqContinuous.mpr fun νs ν₀ hlim ↦ ?_
      change Tendsto (fun n ↦ toL (νs n)) atTop (𝓝 (toL ν₀))
      rw [tendsto_subtype_rng]
      change Tendsto (fun n ↦ laplaceContinuous (νs n)) atTop (𝓝 (laplaceContinuous ν₀))
      rw [ContinuousMap.tendsto_iff_tendstoLocallyUniformly,
        tendstoLocallyUniformly_iff_forall_isCompact]
      intro K hK
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have h_pt (t : ℝ≥0) :
          Tendsto (fun n ↦ TauCeti.laplaceTransform (νs n : Measure ℝ≥0) (t : ℝ)) atTop
            (𝓝 (TauCeti.laplaceTransform (ν₀ : Measure ℝ≥0) (t : ℝ))) := by
        let f_t : BoundedContinuousFunction ℝ≥0 ℝ :=
          BoundedContinuousFunction.mkOfBound
            ⟨fun x : ℝ≥0 ↦ Real.exp (-((t : ℝ) * (x : ℝ))), by fun_prop⟩ 1 fun x y ↦ by
              have hb (z : ℝ≥0) : 0 ≤ Real.exp (-((t : ℝ) * (z : ℝ))) ∧
                  Real.exp (-((t : ℝ) * (z : ℝ))) ≤ 1 :=
                ⟨Real.exp_nonneg _,
                  Real.exp_le_one_iff.mpr (by nlinarith [t.coe_nonneg, z.coe_nonneg])⟩
              rw [Real.dist_eq, abs_le]
              dsimp only [ContinuousMap.coe_mk]
              constructor <;> linarith [(hb x).1, (hb x).2, (hb y).1, (hb y).2]
        have h_int := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) f_t
        simpa [TauCeti.laplaceTransform_apply, f_t] using h_int
      have h_mass : Tendsto (fun n ↦ (νs n : Measure ℝ≥0).real Set.univ) atTop
          (𝓝 ((ν₀ : Measure ℝ≥0).real Set.univ)) := by
        simpa [TauCeti.laplaceTransform_zero] using h_pt 0
      obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
        (Metric.tendsto_nhds.mp h_mass 1 zero_lt_one)
      let M : ℝ := max ((ν₀ : Measure ℝ≥0).real Set.univ + 1)
        (Finset.sup (Finset.range (N₀ + 1)) (fun n ↦ ⟨(νs n : Measure ℝ≥0).real Set.univ,
          measureReal_nonneg⟩) : ℝ≥0)
      have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
      have hM_bound (n : ℕ) : (νs n : Measure ℝ≥0).real Set.univ ≤ M := by
        by_cases hn : n < N₀
        · have hle : (⟨(νs n : Measure ℝ≥0).real Set.univ, measureReal_nonneg⟩ : ℝ≥0) ≤
              Finset.sup (Finset.range (N₀ + 1)) fun k ↦
                ⟨(νs k : Measure ℝ≥0).real Set.univ, measureReal_nonneg⟩ :=
            Finset.le_sup
              (f := fun k ↦ (⟨(νs k : Measure ℝ≥0).real Set.univ, measureReal_nonneg⟩ : ℝ≥0))
              (Finset.mem_range.mpr (Nat.lt_succ_of_lt hn))
          exact le_trans (by exact_mod_cast hle) (le_max_right _ _)
        · have hlt := hN₀ n (not_lt.mp hn)
          rw [Real.dist_eq, abs_lt] at hlt
          exact le_trans (by linarith) (le_max_left _ _)
      have hM₀ : (ν₀ : Measure ℝ≥0).real Set.univ ≤ M := le_trans (by linarith) (le_max_left _ _)
      obtain ⟨R, hR_pos, hR_lt⟩ := nnreal_tight_compl_lt ν₀ (by positivity : (0 : ℝ) < ε / 16)
      let χ : BoundedContinuousFunction ℝ≥0 ℝ :=
        BoundedContinuousFunction.mkOfBound
          ⟨fun x : ℝ≥0 ↦ max 0 (min 1 (2 - (x : ℝ) / (R : ℝ))), by fun_prop⟩ 1 fun x y ↦ by
            have h1 (z : ℝ≥0) :
                0 ≤ max 0 (min 1 (2 - (z : ℝ) / (R : ℝ))) ∧
                  max 0 (min 1 (2 - (z : ℝ) / (R : ℝ))) ≤ 1 :=
              ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
            rw [Real.dist_eq, abs_le]
            dsimp only [ContinuousMap.coe_mk]
            constructor <;> linarith [(h1 x).1, (h1 x).2, (h1 y).1, (h1 y).2]
      let g : BoundedContinuousFunction ℝ≥0 ℝ := 1 - χ
      have hg_nonneg (x : ℝ≥0) : 0 ≤ g x := by
        change 0 ≤ 1 - max 0 (min 1 (2 - (x : ℝ) / (R : ℝ)))
        linarith [max_le zero_le_one (min_le_left (1 : ℝ) (2 - (x : ℝ) / (R : ℝ)))]
      have hg_le_one (x : ℝ≥0) : g x ≤ 1 := by
        change 1 - max 0 (min 1 (2 - (x : ℝ) / (R : ℝ))) ≤ 1
        linarith [le_max_left (0 : ℝ) (min 1 (2 - (x : ℝ) / (R : ℝ)))]
      have hg_zero_iic (x : ℝ≥0) (hx : (x : ℝ) ≤ R) : g x = 0 := by
        change 1 - max 0 (min 1 (2 - (x : ℝ) / (R : ℝ))) = 0
        have hR : (0 : ℝ) < R := Nat.cast_pos.mpr hR_pos
        have hdiv : (x : ℝ) / (R : ℝ) ≤ 1 := (div_le_one hR).mpr hx
        have hmin : min (1 : ℝ) (2 - (x : ℝ) / (R : ℝ)) = 1 := min_eq_left (by linarith)
        rw [hmin]
        simp
      have hχ_supp (x : ℝ≥0) (hx : 2 * (R : ℝ) ≤ (x : ℝ)) : χ x = 0 := by
        change max 0 (min 1 (2 - (x : ℝ) / (R : ℝ))) = 0
        have hR : (0 : ℝ) < R := Nat.cast_pos.mpr hR_pos
        have hdiv : 2 ≤ (x : ℝ) / (R : ℝ) := (le_div_iff₀ hR).mpr hx
        have hmin : min (1 : ℝ) (2 - (x : ℝ) / (R : ℝ)) ≤ 0 := min_le_of_right_le (by linarith)
        exact max_eq_left hmin
      have hg_int0 : ∫ x : ℝ≥0, g x ∂(ν₀ : Measure ℝ≥0) < ε / 16 := by
        have hle : (g : ℝ≥0 → ℝ) ≤ (Set.Iic (R : ℝ≥0))ᶜ.indicator 1 := by
          intro x
          by_cases hx : x ∈ Set.Iic (R : ℝ≥0)
          · rw [Set.mem_Iic] at hx
            rw [hg_zero_iic x (by exact_mod_cast hx),
              Set.indicator_of_notMem (by simpa [Set.mem_Iic] using hx)]
          · rw [Set.indicator_of_mem hx, Pi.one_apply]
            exact hg_le_one x
        have h_int_le := integral_mono (g.integrable (ν₀ : Measure ℝ≥0))
          ((integrable_const (1 : ℝ)).indicator measurableSet_Iic.compl) hle
        rw [integral_indicator_const 1 measurableSet_Iic.compl, smul_eq_mul, mul_one]
          at h_int_le
        exact h_int_le.trans_lt hR_lt
      have h_g_tendsto := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) g
      have h_ev_g : ∀ᶠ n in atTop, ∫ x : ℝ≥0, g x ∂(νs n : Measure ℝ≥0) < ε / 16 :=
        h_g_tendsto.eventually (gt_mem_nhds hg_int0)
      let δ : ℝ := ε / (32 * ((R : ℝ) + 1) * (M + 1))
      have hδ_pos : 0 < δ := by positivity
      obtain ⟨t, ht_sub⟩ := hK.elim_finite_subcover
        (fun s : ℝ≥0 ↦ Metric.ball s δ) (fun _ ↦ Metric.isOpen_ball)
        (fun s _ ↦ Set.mem_iUnion.mpr ⟨s, Metric.mem_ball_self hδ_pos⟩)
      have h_ev_pts : ∀ᶠ n in atTop, ∀ s ∈ t,
          |TauCeti.laplaceTransform (νs n : Measure ℝ≥0) (s : ℝ) -
            TauCeti.laplaceTransform (ν₀ : Measure ℝ≥0) (s : ℝ)| < ε / 4 := by
        rw [Filter.eventually_all_finset]
        intro s _
        simpa [Real.dist_eq] using Metric.tendsto_nhds.mp (h_pt s) (ε / 4) (by positivity)
      filter_upwards [h_ev_g, h_ev_pts] with n hn_g hn_pts s hsK
      have hs_cov : s ∈ ⋃ y ∈ t, Metric.ball y δ := ht_sub hsK
      obtain ⟨s₀, hs₀t, hs_ball⟩ := Set.mem_iUnion₂.mp hs_cov
      have h_osc (p : FiniteMeasure ℝ≥0) (hp_mass : (p : Measure ℝ≥0).real Set.univ ≤ M)
          (hp : ∫ x : ℝ≥0, g x ∂(p : Measure ℝ≥0) < ε / 16) :
          |TauCeti.laplaceTransform (p : Measure ℝ≥0) (s : ℝ) -
            TauCeti.laplaceTransform (p : Measure ℝ≥0) (s₀ : ℝ)| < 3 * ε / 8 := by
        rw [TauCeti.laplaceTransform_apply, TauCeti.laplaceTransform_apply]
        have hi (u : ℝ≥0) :
            Integrable (fun x : ℝ≥0 ↦ Real.exp (-((u : ℝ) * (x : ℝ)))) (p : Measure ℝ≥0) :=
          Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
            rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
            exact Real.exp_le_one_iff.mpr (by nlinarith [u.coe_nonneg, x.coe_nonneg]))
        have h_diff_eq :
            (∫ x : ℝ≥0, Real.exp (-((s : ℝ) * (x : ℝ))) ∂(p : Measure ℝ≥0)) -
              (∫ x : ℝ≥0, Real.exp (-((s₀ : ℝ) * (x : ℝ))) ∂(p : Measure ℝ≥0)) =
              ∫ x : ℝ≥0, (Real.exp (-((s : ℝ) * (x : ℝ))) -
                Real.exp (-((s₀ : ℝ) * (x : ℝ)))) ∂(p : Measure ℝ≥0) :=
          (integral_sub (hi s) (hi s₀)).symm
        rw [h_diff_eq]
        have h_pt_bound (x : ℝ≥0) :
            ‖Real.exp (-((s : ℝ) * (x : ℝ))) - Real.exp (-((s₀ : ℝ) * (x : ℝ)))‖ ≤
              2 * (R : ℝ) * dist s s₀ + 2 * g x := by
          rw [Real.norm_eq_abs]
          by_cases hx : (x : ℝ) < 2 * (R : ℝ)
          · have h1 := abs_exp_neg_sub_exp_neg_le
              (mul_nonneg s.coe_nonneg x.coe_nonneg) (mul_nonneg s₀.coe_nonneg x.coe_nonneg)
            have h2 : |(s : ℝ) * (x : ℝ) - (s₀ : ℝ) * (x : ℝ)| ≤ 2 * (R : ℝ) * dist s s₀ := by
              rw [← sub_mul, abs_mul, abs_of_nonneg x.coe_nonneg, ← Real.dist_eq]
              have h_dist : dist (s : ℝ) (s₀ : ℝ) = dist s s₀ := rfl
              rw [h_dist, mul_comm (dist s s₀) (x : ℝ)]
              exact mul_le_mul_of_nonneg_right hx.le dist_nonneg
            linarith [hg_nonneg x]
          · push Not at hx
            have hgx : g x = 1 := by
              change 1 - χ x = 1
              rw [hχ_supp x hx, sub_zero]
            have h_norm2 :
                |Real.exp (-((s : ℝ) * (x : ℝ))) - Real.exp (-((s₀ : ℝ) * (x : ℝ)))| ≤ 2 := by
              have hb (u : ℝ≥0) : |Real.exp (-((u : ℝ) * (x : ℝ)))| ≤ 1 := by
                rw [abs_of_nonneg (Real.exp_nonneg _)]
                exact Real.exp_le_one_iff.mpr (by nlinarith [u.coe_nonneg, x.coe_nonneg])
              exact (abs_sub _ _).trans (by linarith [hb s, hb s₀])
            rw [hgx]
            have h_prod_nonneg : 0 ≤ 2 * (R : ℝ) * dist s s₀ := by positivity
            linarith
        have h_norm_int :
            |∫ x : ℝ≥0, (Real.exp (-((s : ℝ) * (x : ℝ))) -
              Real.exp (-((s₀ : ℝ) * (x : ℝ)))) ∂(p : Measure ℝ≥0)| ≤
              ∫ x : ℝ≥0, (2 * (R : ℝ) * dist s s₀ + 2 * g x) ∂(p : Measure ℝ≥0) := by
          rw [← Real.norm_eq_abs]
          exact (norm_integral_le_integral_norm _).trans
            (integral_mono
              (Integrable.norm ((hi s).sub (hi s₀)))
              ((integrable_const (2 * (R : ℝ) * dist s s₀)).add ((g.integrable _).const_mul 2))
              h_pt_bound)
        rw [integral_add (integrable_const _) ((g.integrable _).const_mul 2),
          integral_const, integral_const_mul, smul_eq_mul] at h_norm_int
        have h_dist_lt : (p : Measure ℝ≥0).real Set.univ * (2 * (R : ℝ) * dist s s₀) < ε / 8 := by
          rw [Metric.mem_ball] at hs_ball
          calc (p : Measure ℝ≥0).real Set.univ * (2 * (R : ℝ) * dist s s₀)
            _ ≤ M * (2 * ((R : ℝ) + 1) * dist s s₀) := by
              refine mul_le_mul hp_mass ?_ (by positivity) hM_pos.le
              have : 0 ≤ dist s s₀ := dist_nonneg
              nlinarith
            _ ≤ (M + 1) * (2 * ((R : ℝ) + 1) * dist s s₀) := by
              have : 0 ≤ 2 * ((R : ℝ) + 1) * dist s s₀ := by positivity
              nlinarith
            _ < (M + 1) * (2 * ((R : ℝ) + 1) * δ) := by gcongr
            _ = ε / 16 := by
              dsimp only [δ]
              field_simp
              ring
            _ < ε / 8 := by linarith
        linarith
      have h1 := h_osc (νs n) (hM_bound n) hn_g
      have h2 := hn_pts s₀ hs₀t
      have h3 := h_osc ν₀ hM₀ hg_int0
      rw [Real.dist_eq]
      change |TauCeti.laplaceTransform (ν₀ : Measure ℝ≥0) (s : ℝ) -
          TauCeti.laplaceTransform (νs n : Measure ℝ≥0) (s : ℝ)| < ε
      rw [abs_sub_comm]
      have h_tri :
          |TauCeti.laplaceTransform (νs n : Measure ℝ≥0) (s : ℝ) -
              TauCeti.laplaceTransform (ν₀ : Measure ℝ≥0) (s : ℝ)| ≤
            |TauCeti.laplaceTransform (νs n : Measure ℝ≥0) (s : ℝ) -
                TauCeti.laplaceTransform (νs n : Measure ℝ≥0) (s₀ : ℝ)| +
              |TauCeti.laplaceTransform (νs n : Measure ℝ≥0) (s₀ : ℝ) -
                TauCeti.laplaceTransform (ν₀ : Measure ℝ≥0) (s₀ : ℝ)| +
              |TauCeti.laplaceTransform (ν₀ : Measure ℝ≥0) (s₀ : ℝ) -
                TauCeti.laplaceTransform (ν₀ : Measure ℝ≥0) (s : ℝ)| := by
        have h_id : TauCeti.laplaceTransform (νs n : Measure ℝ≥0) (s : ℝ) -
              TauCeti.laplaceTransform (ν₀ : Measure ℝ≥0) (s : ℝ) =
            ((TauCeti.laplaceTransform (νs n : Measure ℝ≥0) (s : ℝ) -
              TauCeti.laplaceTransform (νs n : Measure ℝ≥0) (s₀ : ℝ)) +
            (TauCeti.laplaceTransform (νs n : Measure ℝ≥0) (s₀ : ℝ) -
              TauCeti.laplaceTransform (ν₀ : Measure ℝ≥0) (s₀ : ℝ))) +
            (TauCeti.laplaceTransform (ν₀ : Measure ℝ≥0) (s₀ : ℝ) -
              TauCeti.laplaceTransform (ν₀ : Measure ℝ≥0) (s : ℝ)) := by ring
        rw [h_id]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      have h3' : |TauCeti.laplaceTransform (ν₀ : Measure ℝ≥0) (s₀ : ℝ) -
          TauCeti.laplaceTransform (ν₀ : Measure ℝ≥0) (s : ℝ)| < 3 * ε / 8 := by
        rw [abs_sub_comm]
        exact h3
      linarith
    continuous_invFun := by
      have : SecondCountableTopology C(ℝ≥0, ℝ) := inferInstance
      have : FirstCountableTopology LaplaceKernelProfileSpace :=
        TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _
      refine continuous_iff_seqContinuous.mpr fun f_seq f₀ hlim ↦ ?_
      rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]
      intro b
      let νs : ℕ → FiniteMeasure ℝ≥0 := fun n ↦ e.symm (f_seq n)
      let ν₀ : FiniteMeasure ℝ≥0 := e.symm f₀
      have h_pt (t : ℝ≥0) :
          Tendsto (fun n ↦ TauCeti.laplaceTransform (νs n : Measure ℝ≥0) (t : ℝ)) atTop
            (𝓝 (TauCeti.laplaceTransform (ν₀ : Measure ℝ≥0) (t : ℝ))) := by
        have h_coe_lim : Tendsto (fun n ↦ (f_seq n).1) atTop (𝓝 f₀.1) :=
          (continuous_subtype_val.tendsto f₀).comp hlim
        have h_pt_f : Tendsto (fun n ↦ (f_seq n).1 t) atTop (𝓝 (f₀.1 t)) :=
          (continuous_eval_const t).continuousAt.tendsto.comp h_coe_lim
        have h_eq (g : LaplaceKernelProfileSpace) :
            TauCeti.laplaceTransform ((e.symm g : FiniteMeasure ℝ≥0) : Measure ℝ≥0) (t : ℝ) =
              g.1 t := by
          have hgp := e.apply_symm_apply g
          exact congrArg (fun x : LaplaceKernelProfileSpace ↦ x.1 t) hgp
        simpa [νs, ν₀, h_eq] using h_pt_f
      have h_mass : Tendsto (fun n ↦ (νs n : Measure ℝ≥0).real Set.univ) atTop
          (𝓝 ((ν₀ : Measure ℝ≥0).real Set.univ)) := by
        simpa [TauCeti.laplaceTransform_zero] using h_pt 0
      obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
        (Metric.tendsto_nhds.mp h_mass 1 zero_lt_one)
      let M : ℝ := max ((ν₀ : Measure ℝ≥0).real Set.univ + 1)
        (Finset.sup (Finset.range (N₀ + 1)) (fun n ↦ ⟨(νs n : Measure ℝ≥0).real Set.univ,
          measureReal_nonneg⟩) : ℝ≥0)
      have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
      have hM_bound (n : ℕ) : (νs n : Measure ℝ≥0).real Set.univ ≤ M := by
        by_cases hn : n < N₀
        · have hle : (⟨(νs n : Measure ℝ≥0).real Set.univ, measureReal_nonneg⟩ : ℝ≥0) ≤
              Finset.sup (Finset.range (N₀ + 1)) fun k ↦
                ⟨(νs k : Measure ℝ≥0).real Set.univ, measureReal_nonneg⟩ :=
            Finset.le_sup
              (f := fun k ↦ (⟨(νs k : Measure ℝ≥0).real Set.univ, measureReal_nonneg⟩ : ℝ≥0))
              (Finset.mem_range.mpr (Nat.lt_succ_of_lt hn))
          exact le_trans (by exact_mod_cast hle) (le_max_right _ _)
        · have hlt := hN₀ n (not_lt.mp hn)
          rw [Real.dist_eq, abs_lt] at hlt
          exact le_trans (by linarith) (le_max_left _ _)
      have hM₀ : (ν₀ : Measure ℝ≥0).real Set.univ ≤ M := le_trans (by linarith) (le_max_left _ _)
      have h_approx_int (h : C(ℝ≥0, ℝ)) (hh : Tendsto h (coclosedCompact ℝ≥0) (𝓝 0))
          (hbdd : ∃ C, ∀ x, |h x| ≤ C) :
          Tendsto (fun n ↦ ∫ x : ℝ≥0, h x ∂(νs n : Measure ℝ≥0)) atTop
            (𝓝 (∫ x : ℝ≥0, h x ∂(ν₀ : Measure ℝ≥0))) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨m, c, hc⟩ := laplace_stoneWeierstrass_approx h hh
          (ε := ε / (8 * (M + 1))) (by positivity)
        let p_fun : ℝ≥0 → ℝ := fun x ↦
          ∑ k ∈ Finset.range (m + 1), c k * Real.exp (-((k : ℝ) * (x : ℝ)))
        have hterm (ν : FiniteMeasure ℝ≥0) (k : ℕ) :
            Integrable (fun x : ℝ≥0 ↦ c k * Real.exp (-((k : ℝ) * (x : ℝ)))) (ν : Measure ℝ≥0) :=
          Integrable.of_bound (by fun_prop) |c k| (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
            have hexp : Real.exp (-((k : ℝ) * (x : ℝ))) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith [x.coe_nonneg])
            nlinarith [abs_nonneg (c k)])
        have hp_i_set (ν : FiniteMeasure ℝ≥0) (t : Finset ℕ) :
            Integrable (fun x : ℝ≥0 ↦
              ∑ k ∈ t, c k * Real.exp (-((k : ℝ) * (x : ℝ)))) (ν : Measure ℝ≥0) := by
          induction t using Finset.induction_on with
          | empty => simp
          | insert k s hk ih =>
            simp_rw [Finset.sum_insert hk]
            exact (hterm ν k).add ih
        have hp_i (ν : FiniteMeasure ℝ≥0) : Integrable p_fun (ν : Measure ℝ≥0) :=
          hp_i_set ν (Finset.range (m + 1))
        have hp_int (ν : FiniteMeasure ℝ≥0) :
            ∫ x : ℝ≥0, p_fun x ∂(ν : Measure ℝ≥0) =
              ∑ k ∈ Finset.range (m + 1),
                c k * TauCeti.laplaceTransform (ν : Measure ℝ≥0) (k : ℝ) := by
          dsimp only [p_fun]
          induction (Finset.range (m + 1)) using Finset.induction_on with
          | empty => simp
          | insert k s hk ih =>
            simp_rw [Finset.sum_insert hk]
            rw [integral_add (hterm ν k) (hp_i_set ν s), ih, integral_const_mul,
              TauCeti.laplaceTransform_apply]
        have hh_int (ν : FiniteMeasure ℝ≥0) : Integrable (fun x : ℝ≥0 ↦ h x) (ν : Measure ℝ≥0) :=
          Integrable.of_bound h.continuous.aestronglyMeasurable hbdd.choose
            (ae_of_all _ hbdd.choose_spec)
        have hp_lim :
            Tendsto (fun n ↦ ∫ x : ℝ≥0, p_fun x ∂(νs n : Measure ℝ≥0)) atTop
              (𝓝 (∫ x : ℝ≥0, p_fun x ∂(ν₀ : Measure ℝ≥0))) := by
          simp_rw [hp_int]
          induction (Finset.range (m + 1)) using Finset.induction_on with
          | empty => simp
          | insert k s hk ih =>
            simp only [Finset.sum_insert hk]
            exact (tendsto_const_nhds.mul (by simpa using h_pt (k : ℕ))).add ih
        filter_upwards [Metric.tendsto_nhds.mp hp_lim (ε / 2) (by positivity)] with n hn
        have herr (ν : FiniteMeasure ℝ≥0) (hνM : (ν : Measure ℝ≥0).real Set.univ ≤ M) :
            |∫ x : ℝ≥0, h x ∂(ν : Measure ℝ≥0) - ∫ x : ℝ≥0, p_fun x ∂(ν : Measure ℝ≥0)| ≤
              M * (ε / (8 * (M + 1))) := by
          rw [← integral_sub (hh_int ν) (hp_i ν), ← Real.norm_eq_abs]
          refine (norm_integral_le_integral_norm _).trans ?_
          have h_mono := integral_mono ((hh_int ν).sub (hp_i ν)).norm
            (integrable_const (ε / (8 * (M + 1)))) (fun x ↦ (hc x).le)
          rw [integral_const, smul_eq_mul] at h_mono
          exact h_mono.trans (mul_le_mul_of_nonneg_right hνM (by positivity))
        have h_err_n := herr (νs n) (hM_bound n)
        have h_err_0 := herr ν₀ hM₀
        have h_err_0' :
            |∫ x : ℝ≥0, p_fun x ∂(ν₀ : Measure ℝ≥0) - ∫ x : ℝ≥0, h x ∂(ν₀ : Measure ℝ≥0)| ≤
              M * (ε / (8 * (M + 1))) := by
          rw [abs_sub_comm]
          exact h_err_0
        have h_M_lt : M * (ε / (8 * (M + 1))) < ε / 4 := by
          calc M * (ε / (8 * (M + 1)))
            _ < (M + 1) * (ε / (8 * (M + 1))) := by
              have : 0 < ε / (8 * (M + 1)) := by positivity
              nlinarith
            _ = ε / 8 := by field_simp
            _ < ε / 4 := by linarith
        rw [Real.dist_eq] at hn ⊢
        have h_id : ∫ x : ℝ≥0, h x ∂(νs n : Measure ℝ≥0) - ∫ x : ℝ≥0, h x ∂(ν₀ : Measure ℝ≥0) =
            (∫ x : ℝ≥0, h x ∂(νs n : Measure ℝ≥0) - ∫ x : ℝ≥0, p_fun x ∂(νs n : Measure ℝ≥0)) +
            ((∫ x : ℝ≥0, p_fun x ∂(νs n : Measure ℝ≥0) - ∫ x : ℝ≥0, p_fun x ∂(ν₀ : Measure ℝ≥0)) +
            (∫ x : ℝ≥0, p_fun x ∂(ν₀ : Measure ℝ≥0) -
              ∫ x : ℝ≥0, h x ∂(ν₀ : Measure ℝ≥0))) := by ring
        rw [h_id]
        refine (abs_add_le _ _).trans_lt ?_
        have h2 :
            |∫ x : ℝ≥0, p_fun x ∂(νs n : Measure ℝ≥0) - ∫ x : ℝ≥0, p_fun x ∂(ν₀ : Measure ℝ≥0) +
              (∫ x : ℝ≥0, p_fun x ∂(ν₀ : Measure ℝ≥0) - ∫ x : ℝ≥0, h x ∂(ν₀ : Measure ℝ≥0))| <
              ε / 2 + M * (ε / (8 * (M + 1))) :=
          (abs_add_le _ _).trans_lt (add_lt_add_of_lt_of_le hn h_err_0')
        linarith
      rw [Metric.tendsto_nhds]
      intro ε hε
      let B : ℝ := ‖b‖ + 1
      have hB_pos : 0 < B := by positivity
      have hb_le (x : ℝ≥0) : |b x| ≤ B := by
        have h := b.norm_coe_le_norm x
        rw [Real.norm_eq_abs] at h
        linarith
      obtain ⟨R, hR_pos, hR_lt⟩ :=
        nnreal_tight_compl_lt ν₀ (by positivity : (0 : ℝ) < ε / (16 * B))
      let χ : C(ℝ≥0, ℝ) := ⟨fun x : ℝ≥0 ↦ max 0 (min 1 ((R : ℝ) + 1 - (x : ℝ))), by fun_prop⟩
      have hχ_nonneg (x : ℝ≥0) : 0 ≤ χ x := le_max_left _ _
      have hχ_le_one (x : ℝ≥0) : χ x ≤ 1 := max_le zero_le_one (min_le_left _ _)
      have hχ_one_iic (x : ℝ≥0) (hx : (x : ℝ) ≤ R) : χ x = 1 := by
        change max 0 (min 1 ((R : ℝ) + 1 - (x : ℝ))) = 1
        have hmin : min (1 : ℝ) ((R : ℝ) + 1 - (x : ℝ)) = 1 := min_eq_left (by linarith)
        rw [hmin]
        norm_num
      have hχ_zero_ge (x : ℝ≥0) (hx : (R + 1 : ℝ≥0) ≤ x) : χ x = 0 := by
        change max 0 (min 1 ((R : ℝ) + 1 - (x : ℝ))) = 0
        have hx' : (R : ℝ) + 1 ≤ (x : ℝ) := by exact_mod_cast hx
        have hmin : min (1 : ℝ) ((R : ℝ) + 1 - (x : ℝ)) ≤ 0 := min_le_of_right_le (by linarith)
        exact max_eq_left hmin
      let χb : C(ℝ≥0, ℝ) := ⟨fun x ↦ χ x * b x, χ.continuous.mul b.continuous⟩
      have hχ_lim : Tendsto χ (coclosedCompact ℝ≥0) (𝓝 0) :=
        tendsto_coclosedCompact_nnreal_of_support (R + 1 : ℝ≥0) hχ_zero_ge
      have hχb_lim : Tendsto χb (coclosedCompact ℝ≥0) (𝓝 0) :=
        tendsto_coclosedCompact_nnreal_of_support (R + 1 : ℝ≥0) fun x hx ↦ by
          change χ x * b x = 0
          rw [hχ_zero_ge x hx, zero_mul]
      have h_int_χ := h_approx_int χ hχ_lim ⟨1, fun x ↦ by
        rw [abs_of_nonneg (hχ_nonneg x)]; exact hχ_le_one x⟩
      have h_int_χb := h_approx_int χb hχb_lim ⟨B, fun x ↦ by
        change |χ x * b x| ≤ B
        rw [abs_mul, abs_of_nonneg (hχ_nonneg x)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hχ_le_one x)).trans (hb_le x)⟩
      have h_tail_lim :
          Tendsto (fun n ↦ ∫ x : ℝ≥0, (1 - χ x) ∂(νs n : Measure ℝ≥0)) atTop
            (𝓝 (∫ x : ℝ≥0, (1 - χ x) ∂(ν₀ : Measure ℝ≥0))) := by
        have heq (ν : FiniteMeasure ℝ≥0) :
            ∫ x : ℝ≥0, (1 - χ x) ∂(ν : Measure ℝ≥0) =
              (ν : Measure ℝ≥0).real Set.univ - ∫ x : ℝ≥0, χ x ∂(ν : Measure ℝ≥0) := by
          have hiχ : Integrable (fun x : ℝ≥0 ↦ χ x) (ν : Measure ℝ≥0) :=
            Integrable.of_bound χ.continuous.aestronglyMeasurable 1
              (ae_of_all _ fun x ↦ by
                rw [Real.norm_eq_abs, abs_of_nonneg (hχ_nonneg x)]; exact hχ_le_one x)
          rw [integral_sub (integrable_const 1) hiχ, integral_const, smul_eq_mul, mul_one]
        simp_rw [heq]
        exact h_mass.sub h_int_χ
      have h_tail0 : ∫ x : ℝ≥0, (1 - χ x) ∂(ν₀ : Measure ℝ≥0) < ε / (16 * B) := by
        have hle : (fun x : ℝ≥0 ↦ 1 - χ x) ≤ (Set.Iic (R : ℝ≥0))ᶜ.indicator 1 := by
          intro x
          by_cases hx : x ∈ Set.Iic (R : ℝ≥0)
          · rw [Set.mem_Iic] at hx
            dsimp only
            rw [hχ_one_iic x (by exact_mod_cast hx), sub_self,
              Set.indicator_of_notMem (by simpa [Set.mem_Iic] using hx)]
          · rw [Set.indicator_of_mem hx, Pi.one_apply]
            linarith [hχ_nonneg x]
        have hi_sub : Integrable (fun x : ℝ≥0 ↦ 1 - χ x) (ν₀ : Measure ℝ≥0) :=
          (integrable_const 1).sub (Integrable.of_bound χ.continuous.aestronglyMeasurable 1
            (ae_of_all _ fun x ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (hχ_nonneg x)]; exact hχ_le_one x))
        have h_int_le := integral_mono hi_sub
          ((integrable_const (1 : ℝ)).indicator measurableSet_Iic.compl) hle
        rw [integral_indicator_const 1 measurableSet_Iic.compl, smul_eq_mul, mul_one] at h_int_le
        exact h_int_le.trans_lt hR_lt
      have h_ev_tail : ∀ᶠ n in atTop,
          ∫ x : ℝ≥0, (1 - χ x) ∂(νs n : Measure ℝ≥0) < ε / (8 * B) :=
        h_tail_lim.eventually
          (gt_mem_nhds (lt_trans h_tail0 (div_lt_div_of_pos_left hε (by positivity) (by linarith))))
      have h_ev_χb : ∀ᶠ n in atTop,
          |∫ x : ℝ≥0, χb x ∂(νs n : Measure ℝ≥0) -
            ∫ x : ℝ≥0, χb x ∂(ν₀ : Measure ℝ≥0)| < ε / 4 := by
        simpa [Real.dist_eq] using Metric.tendsto_nhds.mp h_int_χb (ε / 4) (by positivity)
      filter_upwards [h_ev_tail, h_ev_χb] with n hn_tail hn_χb
      have h_rem (ν : FiniteMeasure ℝ≥0) :
          |∫ x : ℝ≥0, b x ∂(ν : Measure ℝ≥0) - ∫ x : ℝ≥0, χb x ∂(ν : Measure ℝ≥0)| ≤
            B * ∫ x : ℝ≥0, (1 - χ x) ∂(ν : Measure ℝ≥0) := by
        have hiχb : Integrable (fun x : ℝ≥0 ↦ χb x) (ν : Measure ℝ≥0) :=
          Integrable.of_bound χb.continuous.aestronglyMeasurable B
            (ae_of_all _ fun x ↦ by
              rw [Real.norm_eq_abs]
              change |χ x * b x| ≤ B
              rw [abs_mul, abs_of_nonneg (hχ_nonneg x)]
              exact (mul_le_of_le_one_left (abs_nonneg _) (hχ_le_one x)).trans (hb_le x))
        rw [← integral_sub (b.integrable _) hiχb, ← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        have h_pt (x : ℝ≥0) : ‖b x - χb x‖ ≤ B * (1 - χ x) := by
          rw [Real.norm_eq_abs]
          change |b x - χ x * b x| ≤ B * (1 - χ x)
          have hfact : b x - χ x * b x = (1 - χ x) * b x := by ring
          rw [hfact, abs_mul, abs_of_nonneg (by linarith [hχ_le_one x])]
          nlinarith [hb_le x, hχ_le_one x]
        have hi_rhs : Integrable (fun x : ℝ≥0 ↦ B * (1 - χ x)) (ν : Measure ℝ≥0) :=
          ((integrable_const 1).sub (Integrable.of_bound χ.continuous.aestronglyMeasurable 1
            (ae_of_all _ fun x ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (hχ_nonneg x)]; exact hχ_le_one x))).const_mul B
        have h_mono := integral_mono ((b.integrable _).sub hiχb).norm hi_rhs h_pt
        rw [integral_const_mul] at h_mono
        exact h_mono
      have h1 : |∫ x : ℝ≥0, b x ∂(νs n : Measure ℝ≥0) - ∫ x : ℝ≥0, χb x ∂(νs n : Measure ℝ≥0)| <
          ε / 8 := by
        calc _ ≤ B * ∫ x : ℝ≥0, (1 - χ x) ∂(νs n : Measure ℝ≥0) := h_rem (νs n)
          _ < B * (ε / (8 * B)) := mul_lt_mul_of_pos_left hn_tail hB_pos
          _ = ε / 8 := by field_simp
      have h3 : |∫ x : ℝ≥0, b x ∂(ν₀ : Measure ℝ≥0) - ∫ x : ℝ≥0, χb x ∂(ν₀ : Measure ℝ≥0)| <
          ε / 16 := by
        calc _ ≤ B * ∫ x : ℝ≥0, (1 - χ x) ∂(ν₀ : Measure ℝ≥0) := h_rem ν₀
          _ < B * (ε / (16 * B)) := mul_lt_mul_of_pos_left h_tail0 hB_pos
          _ = ε / 16 := by field_simp
      have h3' : |∫ x : ℝ≥0, χb x ∂(ν₀ : Measure ℝ≥0) - ∫ x : ℝ≥0, b x ∂(ν₀ : Measure ℝ≥0)| <
          ε / 16 := by
        rw [abs_sub_comm]
        exact h3
      rw [Real.dist_eq]
      change |∫ x : ℝ≥0, b x ∂(νs n : Measure ℝ≥0) - ∫ x : ℝ≥0, b x ∂(ν₀ : Measure ℝ≥0)| < ε
      have h_id : ∫ x : ℝ≥0, b x ∂(νs n : Measure ℝ≥0) - ∫ x : ℝ≥0, b x ∂(ν₀ : Measure ℝ≥0) =
          (∫ x : ℝ≥0, b x ∂(νs n : Measure ℝ≥0) - ∫ x : ℝ≥0, χb x ∂(νs n : Measure ℝ≥0)) +
          ((∫ x : ℝ≥0, χb x ∂(νs n : Measure ℝ≥0) - ∫ x : ℝ≥0, χb x ∂(ν₀ : Measure ℝ≥0)) +
          (∫ x : ℝ≥0, χb x ∂(ν₀ : Measure ℝ≥0) - ∫ x : ℝ≥0, b x ∂(ν₀ : Measure ℝ≥0))) := by ring
      rw [h_id]
      refine (abs_add_le _ _).trans_lt ?_
      have h_tail_tri :
          |∫ x : ℝ≥0, χb x ∂(νs n : Measure ℝ≥0) - ∫ x : ℝ≥0, χb x ∂(ν₀ : Measure ℝ≥0) +
            (∫ x : ℝ≥0, χb x ∂(ν₀ : Measure ℝ≥0) - ∫ x : ℝ≥0, b x ∂(ν₀ : Measure ℝ≥0))| <
            ε / 4 + ε / 16 :=
        (abs_add_le _ _).trans_lt (add_lt_add hn_χb h3')
      linarith }

/-- **Example 5.3** (Amended unconditional statement, compact convergence on $\Phi_\infty$):
Let $\lambda$ be any probability measure on $[0, \infty)$ with full support, and let
$\varphi \in \Phi_\infty^+$. Equipping $\Phi_\infty \subseteq C([0, \infty), \mathbb{R})$ with
the concrete topology of compact convergence (`ContinuousMap.compactOpen`), the kernel
$k(f, g) := \varphi(\|f - g\|_{L^2(\lambda)}^2)$ is integrally strictly positive definite with
respect to $\mathcal{M}(\Phi_\infty)$. -/
theorem radialKernelProfileSet_isIntegrallyStrictlyPosDef
    (lam : Measure ℝ≥0) [IsProbabilityMeasure lam] [lam.IsOpenPosMeasure]
    {φ : ℝ → ℝ} (hφ : IsStrictLaplaceKernelProfile φ) :
    IsIntegrallyStrictlyPosDef
      (fun f g : LaplaceKernelProfileSpace ↦ φ (∫ t : ℝ≥0, (f.1 t - g.1 t) ^ 2 ∂lam))
      Set.univ := by
  have : PolishSpace (FiniteMeasure ℝ≥0) := inferInstance
  have : PolishSpace LaplaceKernelProfileSpace :=
    laplaceKernelProfileSpaceHomeomorph.symm.isClosedEmbedding.polishSpace
  have : TopologicalSpace.SeparableSpace (Lp ℝ 2 lam) := separableSpace_lp_real_two lam
  let T : LaplaceKernelProfileSpace → Lp ℝ 2 lam :=
    fun f ↦ laplaceL2Embed lam (laplaceKernelProfileSpaceHomeomorph.symm f)
  have hT_cont : Continuous T :=
    (laplaceL2Embed_continuous lam).comp laplaceKernelProfileSpaceHomeomorph.symm.continuous
  have hT_inj : Function.Injective T :=
    (laplaceL2Embed_injective lam).comp laplaceKernelProfileSpaceHomeomorph.symm.injective
  have h_coe (f : LaplaceKernelProfileSpace) : (T f : ℝ≥0 → ℝ) =ᵐ[lam] f.1 := by
    have h_eq :
        (fun t : ℝ≥0 ↦ TauCeti.laplaceTransform
          ((laplaceKernelProfileSpaceHomeomorph.symm f : FiniteMeasure ℝ≥0) : Measure ℝ≥0)
          (t : ℝ)) = f.1 := by
      have hgp := laplaceKernelProfileSpaceHomeomorph.apply_symm_apply f
      ext t
      exact congrArg (fun x : LaplaceKernelProfileSpace ↦ x.1 t) hgp
    exact (laplaceL2Embed_coeFn lam _).trans (ae_of_all _ fun t ↦ congrFun h_eq t)
  have h_norm_sq (f g : LaplaceKernelProfileSpace) :
      ‖T f - T g‖ ^ 2 = ∫ t : ℝ≥0, (f.1 t - g.1 t) ^ 2 ∂lam := by
    let df := T f - T g
    have hdiff_coe : (df : ℝ≥0 → ℝ) =ᵐ[lam] fun t ↦ f.1 t - g.1 t := by
      filter_upwards [Lp.coeFn_sub (T f) (T g), h_coe f, h_coe g] with t h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (hdiff_coe.mono fun t ht ↦ ?_)
    dsimp only
    rw [ht]
    simp [sq]
  have hfun : (fun f g : LaplaceKernelProfileSpace ↦ φ (∫ t : ℝ≥0, (f.1 t - g.1 t) ^ 2 ∂lam)) =
      fun f g : LaplaceKernelProfileSpace ↦ φ (‖T f - T g‖ ^ 2) :=
    funext fun f ↦ funext fun g ↦ congrArg φ (h_norm_sq f g).symm
  rw [hfun]
  exact polishHilbertMapKernel_of_continuous hT_cont hT_inj hφ

/-- **Example 5.3 (Closed-$L^2$ version)**: Whenever $\Phi_\infty$ is closed in
$L^2(\lambda; \mathbb{R})$ (which, by `not_isClosed_laplaceKernelProfileSet`, fails for every
full-support probability measure $\lambda$ on $[0, \infty)$, though it holds e.g. when
$\lambda = \delta_0$), the kernel $k(f, g) := \varphi(\|f - g\|_{L^2(\lambda)}^2)$ is integrally
strictly positive definite with respect to $\mathcal{M}(\Phi_\infty)$ equipped with the
$L^2(\lambda)$-norm topology. -/
theorem radialKernelProfileSet_isIntegrallyStrictlyPosDef_of_isClosed
    (lam : Measure ℝ≥0) [IsProbabilityMeasure lam]
    [MeasurableSpace (LaplaceKernelProfileSet lam)]
    [BorelSpace (LaplaceKernelProfileSet lam)]
    (hclosed : IsClosed (LaplaceKernelProfileSet lam))
    {φ : ℝ → ℝ} (hφ : IsStrictLaplaceKernelProfile φ) :
    IsIntegrallyStrictlyPosDef
      (fun f g : LaplaceKernelProfileSet lam ↦ φ (‖(f : Lp ℝ 2 lam) - (g : Lp ℝ 2 lam)‖ ^ 2))
      Set.univ := by
  have : TopologicalSpace.SeparableSpace (Lp ℝ 2 lam) := separableSpace_lp_real_two lam
  have : SecondCountableTopology (Lp ℝ 2 lam) :=
    UniformSpace.secondCountable_of_separable _
  have : TopologicalSpace.IsCompletelyMetrizableSpace (Lp ℝ 2 lam) :=
    MetricSpace.toIsCompletelyMetrizableSpace
  have : PolishSpace (Lp ℝ 2 lam) := ⟨⟩
  have : PolishSpace (LaplaceKernelProfileSet lam) := hclosed.polishSpace
  exact polishHilbertMapKernel_of_continuous continuous_subtype_val Subtype.val_injective hφ

example : IsClosed (LaplaceKernelProfileSet (Measure.dirac (0 : ℝ≥0))) := by
  let lam : Measure ℝ≥0 := Measure.dirac 0
  have hae_zero : ∀ᵐ t ∂lam, t = 0 := by rw [ae_iff]; simp [lam]
  let one : Lp ℝ 2 lam := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
  have hone_coe : (one : ℝ≥0 → ℝ) =ᵐ[lam] fun _ ↦ 1 := MemLp.coeFn_toLp _
  have hint_eq (f : Lp ℝ 2 lam) : inner ℝ one f = ∫ t : ℝ≥0, (f : ℝ≥0 → ℝ) t ∂lam := by
    rw [L2.inner_def]
    refine integral_congr_ae (hone_coe.mono fun t ht ↦ ?_)
    dsimp only
    rw [ht]
    simp
  have hset : LaplaceKernelProfileSet lam = {f : Lp ℝ 2 lam | 0 ≤ inner ℝ one f} := by
    ext f
    simp only [LaplaceKernelProfileSet, Set.mem_range, Set.mem_ofPred_eq, hint_eq]
    constructor
    · rintro ⟨ν, rfl⟩
      refine integral_nonneg_of_ae ?_
      filter_upwards [laplaceL2Embed_coeFn lam ν] with t ht
      rw [ht, TauCeti.laplaceTransform_apply]
      exact integral_nonneg fun _ ↦ Real.exp_nonneg _
    · intro hnonneg
      let c : ℝ := ∫ t : ℝ≥0, (f : ℝ≥0 → ℝ) t ∂lam
      let ν₀ : FiniteMeasure ℝ≥0 := ⟨ENNReal.ofReal c • Measure.dirac 0, ⟨by simp⟩⟩
      refine ⟨ν₀, ?_⟩
      ext1
      have hconst_eq : c = (f : ℝ≥0 → ℝ) 0 := by
        dsimp only [c]
        rw [integral_congr_ae (hae_zero.mono fun t ht ↦ by rw [ht])]
        simp [lam]
      filter_upwards [laplaceL2Embed_coeFn lam ν₀, hae_zero] with t ht1 ht0
      subst ht0
      rw [ht1, NNReal.coe_zero, TauCeti.laplaceTransform_zero]
      rw [Measure.real_def]
      change ((ENNReal.ofReal c • Measure.dirac (0 : ℝ≥0)) Set.univ).toReal = (f : ℝ≥0 → ℝ) 0
      rw [smul_apply, smul_eq_mul, measure_univ, mul_one,
        ENNReal.toReal_ofReal hnonneg]
      exact hconst_eq
  rw [hset]
  exact isClosed_le continuous_const (continuous_const.inner continuous_id)

/-- General closed-$L^2(\lambda)$ corollary for radial kernel profile spaces: for any probability
measure $\lambda$ on $[0, \infty)$ and any closed subset
$\mathcal{L} \subseteq L^2(\lambda; \mathbb{R})$, $k(f, g) = \varphi(\|f - g\|_{L^2(\lambda)}^2)$
is integrally strictly positive definite on $\mathcal{L}$. -/
theorem radialKernelSpace_isIntegrallyStrictlyPosDef
    (lam : Measure ℝ≥0) [IsProbabilityMeasure lam]
    (L : Set (Lp ℝ 2 lam)) (hL_closed : IsClosed L)
    [MeasurableSpace L] [BorelSpace L]
    {φ : ℝ → ℝ} (hφ : IsStrictLaplaceKernelProfile φ) :
    IsIntegrallyStrictlyPosDef (fun f g : L ↦ φ (‖f.1 - g.1‖ ^ 2)) Set.univ := by
  have : TopologicalSpace.SeparableSpace (Lp ℝ 2 lam) := separableSpace_lp_real_two lam
  have : PolishSpace L := hL_closed.polishSpace
  exact polishHilbertMapKernel_of_continuous continuous_subtype_val Subtype.coe_injective hφ

end RadialProfileExamples

end Papers.arxiv_2206_07588
