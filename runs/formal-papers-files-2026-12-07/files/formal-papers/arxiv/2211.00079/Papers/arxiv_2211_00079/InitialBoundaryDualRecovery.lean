module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amit Acharya, "A dual variational principle for nonlinear dislocation dynamics",
arXiv:2211.00079 (2022-10-27), https://arxiv.org/abs/2211.00079. Original paper copyright
(c) 2022 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2211_00079.InitialBoundaryDualVariation

import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Dual Variational Principle for Initial-Boundary Value PDE Systems: IBVP Action and Recovery

This module formalizes the concluding derivations of Section 5 (`\label{sec:nonlin_bc}`,
lines 307 and 363–388) of Amit Acharya, *A dual variational principle for nonlinear dislocation
dynamics*: the spacetime integration-by-parts expansion of $\delta S$, the augmented IBVP dual
action $S_{ibvp}[\lambda, \gamma, \rho]$, admissible dual variations,
Euler--Lagrange recovery of `IsIbvpSolution` (`\label{eq:H-J_ibc}` and `\label{eq:ibc}`), and the
empty $\partial\Omega_{\nabla u}$ prescription remark.

## Main declarations

* `ibvpInteriorFirstVariation_eq_collected`: spacetime integration by parts of $\delta S$
  collecting interior PDE residuals and initial/boundary terms (lines 363–374).
* `ibvpDualAction`, `ibvpFirstVariation`, `hasDerivAt_ibvpDualAction`: augmented IBVP dual
  functional $S_{ibvp}[\lambda, \gamma, \rho]$ (`\label{eq:S_ibvp}`, lines 376–380) and its
  first variation.
* `IsIbvpAdmissibleVariation`, `ibvpFirstVariation_eq_collected_of_admissible`: boundary and
  terminal-time admissibility conditions (lines 381–384) and residual-boundary expansion.
* `IsStationaryIbvpDualAction`, `isIbvpSolution_of_stationary_ibvpDualAction`,
  `isIbvpGradCondition_empty`: full Euler--Lagrange recovery of `\label{eq:H-J_ibc}` and
  `\label{eq:ibc}`, and the empty $\partial\Omega_{\nabla u}$ remark (line 307).

## Source correspondence

* `Dislocations_dual.tex` (`arXiv:2211.00079v1`), Section 5
  (`\label{sec:nonlin_bc}`, lines 307, 363–388):
  - Spacetime IBP of $\delta S$ (lines 363–374): `ibvpInteriorFirstVariation_eq_collected`.
  - Augmented IBVP dual action `\label{eq:S_ibvp}` (lines 376–386): `ibvpDualAction`,
    `ibvpFirstVariation`, `hasDerivAt_ibvpDualAction`, `IsIbvpAdmissibleVariation`,
    `ibvpFirstVariation_eq_collected_of_admissible`.
  - Euler--Lagrange recovery of `\label{eq:H-J_ibc}` and `\label{eq:ibc}`:
    `IsStationaryIbvpDualAction`, `isIbvpSolution_of_stationary_ibvpDualAction`.
  - Empty $\partial\Omega_{\nabla u}$ remark (line 307): `isIbvpGradCondition_empty`.

## Formalization Notes

* Display typo note on `Dislocations_dual.tex`
  (`arXiv:2211.00079v1`, Section 5, line 368): the collected boundary integral for $\delta\lambda_I$
  writes $(\mathbb{M}_{jk} \mathfrak{A}_{Ij}(U_H) + u^H_J \mathbb{B}_{IJk} +
  \mathbb{C}_{IJik} B^H_{JI}) n_k$, whereas integration by parts of line 359
  ($\mathfrak{A}_{Ik}(U_H) \partial_k \delta\lambda_I$) and line 358
  ($B^H_{Ii} \mathbb{C}_{JIil} \partial_l \delta\lambda_J$) yields
  $(\mathfrak{A}_{Ik}(U_H) + \mathbb{B}_{IJk} u^H_J + \mathbb{C}_{IJik} B^H_{Ji}) n_k$, matching
  the traction boundary condition `\label{eq:ibc}` (lines 299–300) and canceling the
  $\partial\Omega_\tau$ boundary term in `\label{eq:S_ibvp}` (line 379).
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2211_00079

private lemma integrableOn_finset_sum {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} (t : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ t, IntegrableOn (f i) s μ) :
    IntegrableOn (fun x ↦ ∑ i ∈ t, f i x) s μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_finset_sum {α ι : Type*} [TopologicalSpace α]
    {s : Set α} (t : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ t, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} (t : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ t, IntegrableOn (f i) s μ) :
    ∫ x in s, (∑ i ∈ t, f i x) ∂μ = ∑ i ∈ t, ∫ x in s, f i x ∂μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, integral_zero]
  | insert a t ha ih =>
    have ha_int : IntegrableOn (f a) s μ := hf a (Finset.mem_insert_self a t)
    have ht_int : IntegrableOn (fun x ↦ ∑ i ∈ t, f i x) s μ :=
      integrableOn_finset_sum t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd := integral_add ha_int ht_int
    simp only [Finset.sum_insert ha]
    rw [hadd, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-! ### Spacetime Integration by Parts of `\delta S` -/

section SpacetimeIBP

variable {d n : ℕ}

private lemma integrableOn_frontier_of_continuousOn
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {D : MeasureTheory.GaussGreenBundle d}
    (hΩ_bdd : Bornology.IsBounded Ω) (hD : MeasureTheory.IsGaussGreenBoundaryDomain Ω D)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContinuousOn g (frontier Ω)) :
    IntegrableOn g (frontier Ω) D.boundaryMeasure := by
  obtain ⟨_, _, _, hfin_bd, _, _, _, _⟩ := MeasureTheory.isGaussGreenBoundaryDomain_iff.mp hD
  have : IsFiniteMeasure (D.boundaryMeasure.restrict (frontier Ω)) := inferInstance
  exact hg.integrableOn_compact
    (hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure)

private lemma integrableOn_Ioo_integral_frontier_of_continuousOn
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {D : MeasureTheory.GaussGreenBundle d} {T : ℝ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hD : MeasureTheory.IsGaussGreenBoundaryDomain Ω D)
    {g : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hg : ContinuousOn g (frontier Ω ×ˢ Icc 0 T)) :
    IntegrableOn (fun t ↦ ∫ y in frontier Ω, g (y, t) ∂D.boundaryMeasure)
      (Ioo 0 T) volume := by
  obtain ⟨_, _, _, hfin_bd, _, _, _, _⟩ := MeasureTheory.isGaussGreenBoundaryDomain_iff.mp hD
  obtain ⟨C, hC⟩ := ((hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier
    frontier_subset_closure).prod isCompact_Icc).exists_bound_of_continuousOn hg
  let μ_fr := D.boundaryMeasure.restrict (frontier Ω)
  let ν_t := (volume : Measure ℝ).restrict (Ioo 0 T)
  have : IsFiniteMeasure μ_fr := inferInstance
  have : IsFiniteMeasure ν_t := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono Ioo_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top⟩
  have hjoint : Integrable g (μ_fr.prod ν_t) := by
    have hg_meas : AEStronglyMeasurable g (μ_fr.prod ν_t) := by
      rw [Measure.prod_restrict]
      exact (hg.aestronglyMeasurable (isClosed_frontier.measurableSet.prod measurableSet_Icc)
        ).mono_set (prod_mono subset_rfl Ioo_subset_Icc_self)
    refine Integrable.mono' (integrable_const C) hg_meas ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (isClosed_frontier.measurableSet.prod measurableSet_Ioo)]
      with p hp
    exact hC p ⟨hp.1, Ioo_subset_Icc_self hp.2⟩
  exact hjoint.integral_prod_right

private lemma integral_Ioo_frontier_add
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {D : MeasureTheory.GaussGreenBundle d} {T : ℝ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hD : MeasureTheory.IsGaussGreenBoundaryDomain Ω D)
    {f g : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hf : ContinuousOn f (frontier Ω ×ˢ Icc 0 T))
    (hg : ContinuousOn g (frontier Ω ×ˢ Icc 0 T)) :
    (∫ t in Ioo 0 T, ∫ y in frontier Ω, (f (y, t) + g (y, t)) ∂D.boundaryMeasure) =
      (∫ t in Ioo 0 T, ∫ y in frontier Ω, f (y, t) ∂D.boundaryMeasure) +
      (∫ t in Ioo 0 T, ∫ y in frontier Ω, g (y, t) ∂D.boundaryMeasure) := by
  have hcongr : EqOn (fun t ↦ ∫ y in frontier Ω, (f (y, t) + g (y, t)) ∂D.boundaryMeasure)
      (fun t ↦ (∫ y in frontier Ω, f (y, t) ∂D.boundaryMeasure) +
        (∫ y in frontier Ω, g (y, t) ∂D.boundaryMeasure)) (Ioo 0 T) := fun t ht ↦
    integral_add
      (integrableOn_frontier_of_continuousOn hΩ_bdd hD
        (hf.comp (continuousOn_id.prodMk continuousOn_const)
          fun y hy ↦ ⟨hy, Ioo_subset_Icc_self ht⟩))
      (integrableOn_frontier_of_continuousOn hΩ_bdd hD
        (hg.comp (continuousOn_id.prodMk continuousOn_const)
          fun y hy ↦ ⟨hy, Ioo_subset_Icc_self ht⟩))
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
    integral_add (integrableOn_Ioo_integral_frontier_of_continuousOn hΩ_bdd hD hf)
      (integrableOn_Ioo_integral_frontier_of_continuousOn hΩ_bdd hD hg)]

private lemma ibvp_ibp_time_lam
    {Ω U_open : Set (EuclideanSpace ℝ (Fin d))} {J : Set ℝ} {T : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hT : 0 < T)
    (hU_open : IsOpen U_open) (hJ : IsOpen J) (hsub : closure Ω ×ˢ Icc 0 T ⊆ U_open ×ˢ J)
    {uH δlam : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → ℝ}
    (huH : ContDiffOn ℝ 1 uH (U_open ×ˢ J)) (hδlam : ContDiffOn ℝ 1 δlam (U_open ×ˢ J)) :
    (∫ p in Ω ×ˢ Ioo 0 T, ∑ I : Fin n, uH p I * timePartial (fun q ↦ δlam q I) p) =
      (∫ x in Ω, ∑ I : Fin n, δlam (x, T) I * uH (x, T) I) -
      (∫ x in Ω, ∑ I : Fin n, δlam (x, 0) I * uH (x, 0) I) -
      ∫ p in Ω ×ˢ Ioo 0 T, ∑ I : Fin n, δlam p I * timePartial (fun q ↦ uH q I) p := by
  have h1 : ∀ I : Fin n, IntegrableOn
      (fun p ↦ uH p I * timePartial (fun q ↦ δlam q I) p) (Ω ×ˢ Ioo 0 T) volume := fun I ↦
    integrableOn_prod_of_continuousOn hΩ_bdd
      (((Iff.mp contDiffOn_pi huH I).continuousOn.mul
        (continuousOn_timePartial hU_open hJ (Iff.mp contDiffOn_pi hδlam I))).mono hsub)
  have h2 : ∀ I : Fin n, IntegrableOn
      (fun p ↦ δlam p I * timePartial (fun q ↦ uH q I) p) (Ω ×ˢ Ioo 0 T) volume := fun I ↦
    integrableOn_prod_of_continuousOn hΩ_bdd
      (((Iff.mp contDiffOn_pi hδlam I).continuousOn.mul
        (continuousOn_timePartial hU_open hJ (Iff.mp contDiffOn_pi huH I))).mono hsub)
  have hT_int : ∀ I : Fin n, IntegrableOn (fun x ↦ δlam (x, T) I * uH (x, T) I) Ω volume :=
    fun I ↦ integrableOn_of_continuousOn_closure hΩ_bdd
      ((((Iff.mp contDiffOn_pi hδlam I).continuousOn.mul
        (Iff.mp contDiffOn_pi huH I).continuousOn).mono hsub).comp
        (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, right_mem_Icc.mpr hT.le⟩)
  have h0_int : ∀ I : Fin n, IntegrableOn (fun x ↦ δlam (x, 0) I * uH (x, 0) I) Ω volume :=
    fun I ↦ integrableOn_of_continuousOn_closure hΩ_bdd
      ((((Iff.mp contDiffOn_pi hδlam I).continuousOn.mul
        (Iff.mp contDiffOn_pi huH I).continuousOn).mono hsub).comp
        (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, left_mem_Icc.mpr hT.le⟩)
  rw [integral_finset_sum _ fun I _ ↦ h1 I,
    integral_finset_sum _ fun I _ ↦ hT_int I,
    integral_finset_sum _ fun I _ ↦ h0_int I,
    integral_finset_sum _ fun I _ ↦ h2 I]
  have hterm : ∀ I : Fin n,
      (∫ p in Ω ×ˢ Ioo 0 T, uH p I * timePartial (fun q ↦ δlam q I) p) =
        (∫ x in Ω, δlam (x, T) I * uH (x, T) I) -
        (∫ x in Ω, δlam (x, 0) I * uH (x, 0) I) -
        ∫ p in Ω ×ˢ Ioo 0 T, δlam p I * timePartial (fun q ↦ uH q I) p := fun I ↦ by
    rw [integral_prod_mul_timePartial hΩ_bdd hT hU_open hJ hsub
      (Iff.mp contDiffOn_pi huH I) (Iff.mp contDiffOn_pi hδlam I)]
    congr 1
    · congr 1
      · refine setIntegral_congr_fun hΩ_open.measurableSet fun x _ ↦ mul_comm _ _
      · refine setIntegral_congr_fun hΩ_open.measurableSet fun x _ ↦ mul_comm _ _
    · refine setIntegral_congr_fun (hΩ_open.measurableSet.prod measurableSet_Ioo)
        fun p _ ↦ mul_comm _ _
  simp_rw [hterm, Finset.sum_sub_distrib]

private lemma ibvp_ibp_space_γ
    {Ω U_open : Set (EuclideanSpace ℝ (Fin d))} {D : MeasureTheory.GaussGreenBundle d}
    {J : Set ℝ} {T : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hD : MeasureTheory.IsGaussGreenBoundaryDomain Ω D) (hT : 0 < T)
    (hU_open : IsOpen U_open) (hJ : IsOpen J) (hsub : closure Ω ×ˢ Icc 0 T ⊆ U_open ×ˢ J)
    {uH : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → ℝ}
    {δγ : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → ℝ}
    (huH : ContDiffOn ℝ 1 uH (U_open ×ˢ J)) (hδγ : ContDiffOn ℝ 1 δγ (U_open ×ˢ J)) :
    (∫ p in Ω ×ˢ Ioo 0 T,
        ∑ I : Fin n, ∑ i : Fin d, uH p I * spacePartial i (fun q ↦ δγ q I i) p) =
      (∫ t in Ioo 0 T, ∫ y in frontier Ω,
        ∑ I : Fin n, ∑ i : Fin d, δγ (y, t) I i * uH (y, t) I * D.outwardNormal y i
          ∂D.boundaryMeasure) -
      ∫ p in Ω ×ˢ Ioo 0 T,
        ∑ I : Fin n, ∑ i : Fin d, δγ p I i * spacePartial i (fun q ↦ uH q I) p := by
  have h1 : ∀ (I : Fin n) (i : Fin d), IntegrableOn
      (fun p ↦ uH p I * spacePartial i (fun q ↦ δγ q I i) p) (Ω ×ˢ Ioo 0 T) volume := fun I i ↦
    integrableOn_prod_of_continuousOn hΩ_bdd
      (((Iff.mp contDiffOn_pi huH I).continuousOn.mul
        (continuousOn_spacePartial i hU_open hJ
          (Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi hδγ I) i))).mono hsub)
  have h2 : ∀ (I : Fin n) (i : Fin d), IntegrableOn
      (fun p ↦ δγ p I i * spacePartial i (fun q ↦ uH q I) p) (Ω ×ˢ Ioo 0 T) volume := fun I i ↦
    integrableOn_prod_of_continuousOn hΩ_bdd
      (((Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi hδγ I) i).continuousOn.mul
        (continuousOn_spacePartial i hU_open hJ (Iff.mp contDiffOn_pi huH I))).mono hsub)
  have hb_cont : ∀ (I : Fin n) (i : Fin d), ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ δγ p I i * uH p I) (frontier Ω ×ˢ Icc 0 T) :=
    fun I i ↦ (((Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi hδγ I) i).continuousOn.mul
      (Iff.mp contDiffOn_pi huH I).continuousOn).mono hsub).mono
      (prod_mono frontier_subset_closure subset_rfl)
  rw [integral_finset_sum _ fun I _ ↦ integrableOn_finset_sum _ fun i _ ↦ h1 I i,
    integral_finset_sum _ fun I _ ↦ integrableOn_finset_sum _ fun i _ ↦ h2 I i]
  simp_rw [integral_finset_sum _ fun i _ ↦ h1 _ i, integral_finset_sum _ fun i _ ↦ h2 _ i]
  have hterm : ∀ (I : Fin n) (i : Fin d),
      (∫ p in Ω ×ˢ Ioo 0 T, uH p I * spacePartial i (fun q ↦ δγ q I i) p) =
        (∫ t in Ioo 0 T, ∫ y in frontier Ω,
          δγ (y, t) I i * uH (y, t) I * D.outwardNormal y i ∂D.boundaryMeasure) -
        ∫ p in Ω ×ˢ Ioo 0 T, δγ p I i * spacePartial i (fun q ↦ uH q I) p := fun I i ↦ by
    rw [integral_prod_mul_spacePartial hΩ_bdd hD hT hU_open hJ hsub i
      (Iff.mp contDiffOn_pi huH I) (Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi hδγ I) i)]
    congr 1
    · refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦
        setIntegral_congr_fun isClosed_frontier.measurableSet fun y _ ↦ by ring
    · refine setIntegral_congr_fun (hΩ_open.measurableSet.prod measurableSet_Ioo)
        fun p _ ↦ mul_comm _ _
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hbd_eq : (∑ I : Fin n, ∑ i : Fin d, ∫ t in Ioo 0 T, ∫ y in frontier Ω,
        δγ (y, t) I i * uH (y, t) I * D.outwardNormal y i ∂D.boundaryMeasure) =
      ∫ t in Ioo 0 T, ∫ y in frontier Ω,
        ∑ I : Fin n, ∑ i : Fin d, δγ (y, t) I i * uH (y, t) I * D.outwardNormal y i
          ∂D.boundaryMeasure := by
    have h1_in : ∀ (I : Fin n) (i : Fin d), IntegrableOn
        (fun t ↦ ∫ y in frontier Ω, δγ (y, t) I i * uH (y, t) I * D.outwardNormal y i
          ∂D.boundaryMeasure) (Ioo 0 T) volume := fun I i ↦
      integrableOn_Ioo_integral_frontier_normal hΩ_bdd hD i (hb_cont I i)
    simp_rw [← integral_finset_sum _ fun i _ ↦ h1_in _ i]
    rw [← integral_finset_sum _ fun I _ ↦ integrableOn_finset_sum _ fun i _ ↦ h1_in I i]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hf_in : ∀ (I : Fin n) (i : Fin d), IntegrableOn
        (fun y ↦ δγ (y, t) I i * uH (y, t) I * D.outwardNormal y i)
        (frontier Ω) D.boundaryMeasure :=
      fun I i ↦ by
        obtain ⟨_, _, _, hfin_bd, _, hmeas_ν, hunit_ν, _⟩ :=
          MeasureTheory.isGaussGreenBoundaryDomain_iff.mp hD
        have : IsFiniteMeasure (D.boundaryMeasure.restrict (frontier Ω)) := inferInstance
        obtain ⟨C, hC⟩ := ((hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier
          frontier_subset_closure).prod isCompact_Icc).exists_bound_of_continuousOn (hb_cont I i)
        have hm1 : AEStronglyMeasurable (fun y ↦ δγ (y, t) I i * uH (y, t) I)
            (D.boundaryMeasure.restrict (frontier Ω)) :=
          ((hb_cont I i).comp (continuousOn_id.prodMk continuousOn_const)
            fun y hy ↦ ⟨hy, Ioo_subset_Icc_self ht⟩).aestronglyMeasurable
            isClosed_frontier.measurableSet
        have hm2 : AEStronglyMeasurable (fun y ↦ D.outwardNormal y i)
            (D.boundaryMeasure.restrict (frontier Ω)) :=
          (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
            hmeas_ν).aestronglyMeasurable)
        refine Integrable.mono' (integrable_const C) (hm1.mul hm2) ?_
        filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with y hy
        have hni := (PiLp.norm_apply_le (D.outwardNormal y) i).trans_eq (hunit_ν y hy)
        calc ‖δγ (y, t) I i * uH (y, t) I * D.outwardNormal y i‖
            = ‖δγ (y, t) I i * uH (y, t) I‖ * ‖D.outwardNormal y i‖ := norm_mul _ _
          _ ≤ C * 1 := mul_le_mul (hC (y, t) ⟨hy, Ioo_subset_Icc_self ht⟩) hni (norm_nonneg _)
                (le_trans (norm_nonneg _) (hC (y, t) ⟨hy, Ioo_subset_Icc_self ht⟩))
          _ = C := mul_one C
    simp_rw [← integral_finset_sum _ fun i _ ↦ hf_in _ i]
    rw [← integral_finset_sum _ fun I _ ↦ integrableOn_finset_sum _ fun i _ ↦ hf_in I i]
  rw [hbd_eq]

private lemma integrableOn_frontier_normal_mul
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {D : MeasureTheory.GaussGreenBundle d} {T : ℝ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hD : MeasureTheory.IsGaussGreenBoundaryDomain Ω D)
    {g : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hg : ContinuousOn g (frontier Ω ×ˢ Icc 0 T))
    (k : Fin d) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    IntegrableOn (fun y ↦ g (y, t) * D.outwardNormal y k) (frontier Ω) D.boundaryMeasure := by
  obtain ⟨_, _, _, hfin_bd, _, hmeas_ν, hunit_ν, _⟩ :=
    MeasureTheory.isGaussGreenBoundaryDomain_iff.mp hD
  have : IsFiniteMeasure (D.boundaryMeasure.restrict (frontier Ω)) := inferInstance
  obtain ⟨C, hC⟩ := ((hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier
    frontier_subset_closure).prod isCompact_Icc).exists_bound_of_continuousOn hg
  have hm1 : AEStronglyMeasurable (fun y ↦ g (y, t))
      (D.boundaryMeasure.restrict (frontier Ω)) :=
    (hg.comp (continuousOn_id.prodMk continuousOn_const)
      fun y hy ↦ ⟨hy, Ioo_subset_Icc_self ht⟩).aestronglyMeasurable
      isClosed_frontier.measurableSet
  have hm2 : AEStronglyMeasurable (fun y ↦ D.outwardNormal y k)
      (D.boundaryMeasure.restrict (frontier Ω)) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable.comp
      hmeas_ν).aestronglyMeasurable)
  refine Integrable.mono' (integrable_const C) (hm1.mul hm2) ?_
  filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with y hy
  have hni := (PiLp.norm_apply_le (D.outwardNormal y) k).trans_eq (hunit_ν y hy)
  calc ‖g (y, t) * D.outwardNormal y k‖ = ‖g (y, t)‖ * ‖D.outwardNormal y k‖ := norm_mul _ _
    _ ≤ C * 1 := mul_le_mul (hC (y, t) ⟨hy, Ioo_subset_Icc_self ht⟩) hni (norm_nonneg _)
        (le_trans (norm_nonneg _) (hC (y, t) ⟨hy, Ioo_subset_Icc_self ht⟩))
    _ = C := mul_one C

private lemma ibvp_ibp_space_B_lam
    (B_const : Fin n → Fin n → Fin d → ℝ)
    {Ω U_open : Set (EuclideanSpace ℝ (Fin d))} {D : MeasureTheory.GaussGreenBundle d}
    {J : Set ℝ} {T : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hD : MeasureTheory.IsGaussGreenBoundaryDomain Ω D) (hT : 0 < T)
    (hU_open : IsOpen U_open) (hJ : IsOpen J) (hsub : closure Ω ×ˢ Icc 0 T ⊆ U_open ×ˢ J)
    {uH δlam : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → ℝ}
    (huH : ContDiffOn ℝ 1 uH (U_open ×ˢ J)) (hδlam : ContDiffOn ℝ 1 δlam (U_open ×ˢ J)) :
    (∫ p in Ω ×ˢ Ioo 0 T, ∑ I : Fin n, uH p I *
        (∑ J' : Fin n, ∑ k : Fin d, B_const J' I k * spacePartial k (fun q ↦ δlam q J') p)) =
      (∫ t in Ioo 0 T, ∫ y in frontier Ω,
        ∑ I : Fin n, δlam (y, t) I *
          ∑ k : Fin d, (∑ J' : Fin n, B_const I J' k * uH (y, t) J') * D.outwardNormal y k
            ∂D.boundaryMeasure) -
      ∫ p in Ω ×ˢ Ioo 0 T, ∑ I : Fin n, δlam p I *
        (∑ J' : Fin n, ∑ k : Fin d, B_const I J' k * spacePartial k (fun q ↦ uH q J') p) := by
  have h1 : ∀ (I J' : Fin n) (k : Fin d), IntegrableOn
      (fun p ↦ uH p I * (B_const J' I k * spacePartial k (fun q ↦ δlam q J') p))
      (Ω ×ˢ Ioo 0 T) volume := fun I J' k ↦
    integrableOn_prod_of_continuousOn hΩ_bdd
      (((Iff.mp contDiffOn_pi huH I).continuousOn.mul
        (continuousOn_const.mul (continuousOn_spacePartial k hU_open hJ
          (Iff.mp contDiffOn_pi hδlam J')))).mono hsub)
  have h2 : ∀ (I J' : Fin n) (k : Fin d), IntegrableOn
      (fun p ↦ δlam p I * (B_const I J' k * spacePartial k (fun q ↦ uH q J') p))
      (Ω ×ˢ Ioo 0 T) volume := fun I J' k ↦
    integrableOn_prod_of_continuousOn hΩ_bdd
      (((Iff.mp contDiffOn_pi hδlam I).continuousOn.mul
        (continuousOn_const.mul (continuousOn_spacePartial k hU_open hJ
          (Iff.mp contDiffOn_pi huH J')))).mono hsub)
  have hb_cont : ∀ (I J' : Fin n) (k : Fin d), ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ δlam p I * (B_const I J' k * uH p J'))
      (frontier Ω ×ˢ Icc 0 T) := fun I J' k ↦
    (((Iff.mp contDiffOn_pi hδlam I).continuousOn.mul
      (continuousOn_const.mul (Iff.mp contDiffOn_pi huH J').continuousOn)).mono hsub).mono
      (prod_mono frontier_subset_closure subset_rfl)
  have hswap1 : (∫ p in Ω ×ˢ Ioo 0 T, ∑ I : Fin n, uH p I *
        (∑ J' : Fin n, ∑ k : Fin d, B_const J' I k * spacePartial k (fun q ↦ δlam q J') p)) =
      ∑ I : Fin n, ∑ J' : Fin n, ∑ k : Fin d,
        ∫ p in Ω ×ˢ Ioo 0 T,
          uH p J' * (B_const I J' k * spacePartial k (fun q ↦ δlam q I) p) := by
    have hpt : ∀ p, (∑ I : Fin n, uH p I *
          (∑ J' : Fin n, ∑ k : Fin d, B_const J' I k * spacePartial k (fun q ↦ δlam q J') p)) =
        ∑ I : Fin n, ∑ J' : Fin n, ∑ k : Fin d,
          uH p J' * (B_const I J' k * spacePartial k (fun q ↦ δlam q I) p) := fun p ↦ by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    simp_rw [hpt]
    rw [integral_finset_sum _ fun I _ ↦ integrableOn_finset_sum _ fun J' _ ↦
      integrableOn_finset_sum _ fun k _ ↦ h1 J' I k]
    simp_rw [integral_finset_sum _ fun J' _ ↦ integrableOn_finset_sum _ fun k _ ↦ h1 J' _ k,
      integral_finset_sum _ fun k _ ↦ h1 _ _ k]
  have hterm : ∀ (I J' : Fin n) (k : Fin d),
      (∫ p in Ω ×ˢ Ioo 0 T, uH p J' * (B_const I J' k * spacePartial k (fun q ↦ δlam q I) p)) =
        (∫ t in Ioo 0 T, ∫ y in frontier Ω,
          δlam (y, t) I * (B_const I J' k * uH (y, t) J') * D.outwardNormal y k
            ∂D.boundaryMeasure) -
        ∫ p in Ω ×ˢ Ioo 0 T, δlam p I * (B_const I J' k * spacePartial k (fun q ↦ uH q J') p) :=
    fun I J' k ↦ by
      have ha : (∫ p in Ω ×ˢ Ioo 0 T,
            uH p J' * (B_const I J' k * spacePartial k (fun q ↦ δlam q I) p)) =
          B_const I J' k * ∫ p in Ω ×ˢ Ioo 0 T,
            uH p J' * spacePartial k (fun q ↦ δlam q I) p := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun (hΩ_open.measurableSet.prod measurableSet_Ioo)
          fun p _ ↦ by ring
      rw [ha, integral_prod_mul_spacePartial hΩ_bdd hD hT hU_open hJ hsub k
        (Iff.mp contDiffOn_pi huH J') (Iff.mp contDiffOn_pi hδlam I), mul_sub]
      congr 1
      · rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
        rw [← integral_const_mul]
        refine setIntegral_congr_fun isClosed_frontier.measurableSet fun y _ ↦ by ring
      · rw [← integral_const_mul]
        refine setIntegral_congr_fun (hΩ_open.measurableSet.prod measurableSet_Ioo)
          fun p _ ↦ by ring
  rw [hswap1]
  simp_rw [hterm, Finset.sum_sub_distrib]
  congr 1
  · have h1_in : ∀ (I J' : Fin n) (k : Fin d), IntegrableOn
        (fun t ↦ ∫ y in frontier Ω,
          δlam (y, t) I * (B_const I J' k * uH (y, t) J') * D.outwardNormal y k
            ∂D.boundaryMeasure) (Ioo 0 T) volume := fun I J' k ↦
      integrableOn_Ioo_integral_frontier_normal hΩ_bdd hD k (hb_cont I J' k)
    simp_rw [← integral_finset_sum _ fun k _ ↦ h1_in _ _ k,
      ← integral_finset_sum _ fun J' _ ↦ integrableOn_finset_sum _ fun k _ ↦ h1_in _ J' k]
    rw [← integral_finset_sum _ fun I _ ↦ integrableOn_finset_sum _ fun J' _ ↦
      integrableOn_finset_sum _ fun k _ ↦ h1_in I J' k]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    simp_rw [← integral_finset_sum _ fun k _ ↦ integrableOn_frontier_normal_mul hΩ_bdd hD
        (hb_cont _ _ k) k ht,
      ← integral_finset_sum _ fun J' _ ↦ integrableOn_finset_sum _ fun k _ ↦
        integrableOn_frontier_normal_mul hΩ_bdd hD (hb_cont _ J' k) k ht]
    rw [← integral_finset_sum _ fun I _ ↦ integrableOn_finset_sum _ fun J' _ ↦
      integrableOn_finset_sum _ fun k _ ↦
        integrableOn_frontier_normal_mul hΩ_bdd hD (hb_cont I J' k) k ht]
    refine setIntegral_congr_fun isClosed_frontier.measurableSet fun y _ ↦ ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun J' _ ↦ by ring
  · simp_rw [← integral_finset_sum _ fun k _ ↦ h2 _ _ k,
      ← integral_finset_sum _ fun J' _ ↦ integrableOn_finset_sum _ fun k _ ↦ h2 _ J' k]
    rw [← integral_finset_sum _ fun I _ ↦ integrableOn_finset_sum _ fun J' _ ↦
      integrableOn_finset_sum _ fun k _ ↦ h2 I J' k]
    refine setIntegral_congr_fun (hΩ_open.measurableSet.prod measurableSet_Ioo) fun p _ ↦ ?_
    simp only [Finset.mul_sum]

private lemma ibvp_ibp_space_C_lam
    (C_const : Fin n → Fin n → Fin d → Fin d → ℝ)
    {Ω U_open : Set (EuclideanSpace ℝ (Fin d))} {D : MeasureTheory.GaussGreenBundle d}
    {J : Set ℝ} {T : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hD : MeasureTheory.IsGaussGreenBoundaryDomain Ω D) (hT : 0 < T)
    (hU_open : IsOpen U_open) (hJ : IsOpen J) (hsub : closure Ω ×ˢ Icc 0 T ⊆ U_open ×ˢ J)
    {BH : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → ℝ}
    {δlam : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → ℝ}
    (hBH : ContDiffOn ℝ 1 BH (U_open ×ˢ J)) (hδlam : ContDiffOn ℝ 1 δlam (U_open ×ˢ J)) :
    (∫ p in Ω ×ˢ Ioo 0 T, ∑ I : Fin n, ∑ i : Fin d, BH p I i *
        (∑ J' : Fin n, ∑ l : Fin d, C_const J' I i l * spacePartial l (fun q ↦ δlam q J') p)) =
      (∫ t in Ioo 0 T, ∫ y in frontier Ω,
        ∑ I : Fin n, δlam (y, t) I *
          ∑ k : Fin d, (∑ J' : Fin n, ∑ i : Fin d, C_const I J' i k * BH (y, t) J' i) *
            D.outwardNormal y k ∂D.boundaryMeasure) -
      ∫ p in Ω ×ˢ Ioo 0 T, ∑ I : Fin n, δlam p I *
        (∑ J' : Fin n, ∑ i : Fin d, ∑ l : Fin d,
          C_const I J' i l * spacePartial l (fun q ↦ BH q J' i) p) := by
  have h1 : ∀ (I J' : Fin n) (i l : Fin d), IntegrableOn
      (fun p ↦ BH p I i * (C_const J' I i l * spacePartial l (fun q ↦ δlam q J') p))
      (Ω ×ˢ Ioo 0 T) volume := fun I J' i l ↦
    integrableOn_prod_of_continuousOn hΩ_bdd
      (((Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi hBH I) i).continuousOn.mul
        (continuousOn_const.mul (continuousOn_spacePartial l hU_open hJ
          (Iff.mp contDiffOn_pi hδlam J')))).mono hsub)
  have h2 : ∀ (I J' : Fin n) (i l : Fin d), IntegrableOn
      (fun p ↦ δlam p I * (C_const I J' i l * spacePartial l (fun q ↦ BH q J' i) p))
      (Ω ×ˢ Ioo 0 T) volume := fun I J' i l ↦
    integrableOn_prod_of_continuousOn hΩ_bdd
      (((Iff.mp contDiffOn_pi hδlam I).continuousOn.mul
        (continuousOn_const.mul (continuousOn_spacePartial l hU_open hJ
          (Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi hBH J') i)))).mono hsub)
  have hb_cont : ∀ (I J' : Fin n) (i l : Fin d), ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ δlam p I * (C_const I J' i l * BH p J' i))
      (frontier Ω ×ˢ Icc 0 T) := fun I J' i l ↦
    (((Iff.mp contDiffOn_pi hδlam I).continuousOn.mul
      (continuousOn_const.mul
        (Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi hBH J') i).continuousOn)).mono hsub).mono
      (prod_mono frontier_subset_closure subset_rfl)
  have hswap1 : (∫ p in Ω ×ˢ Ioo 0 T, ∑ I : Fin n, ∑ i : Fin d, BH p I i *
        (∑ J' : Fin n, ∑ l : Fin d, C_const J' I i l * spacePartial l (fun q ↦ δlam q J') p)) =
      ∑ I : Fin n, ∑ J' : Fin n, ∑ i : Fin d, ∑ l : Fin d,
        ∫ p in Ω ×ˢ Ioo 0 T,
          BH p J' i * (C_const I J' i l * spacePartial l (fun q ↦ δlam q I) p) := by
    have hpt : ∀ p, (∑ I : Fin n, ∑ i : Fin d, BH p I i *
          (∑ J' : Fin n, ∑ l : Fin d, C_const J' I i l * spacePartial l (fun q ↦ δlam q J') p)) =
        ∑ I : Fin n, ∑ J' : Fin n, ∑ i : Fin d, ∑ l : Fin d,
          BH p J' i * (C_const I J' i l * spacePartial l (fun q ↦ δlam q I) p) := fun p ↦ by
      simp_rw [Finset.mul_sum]
      exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
    simp_rw [hpt]
    rw [integral_finset_sum _ fun I _ ↦ integrableOn_finset_sum _ fun J' _ ↦
      integrableOn_finset_sum _ fun i _ ↦ integrableOn_finset_sum _ fun l _ ↦ h1 J' I i l]
    simp_rw [integral_finset_sum _ fun J' _ ↦ integrableOn_finset_sum _ fun i _ ↦
        integrableOn_finset_sum _ fun l _ ↦ h1 J' _ i l,
      integral_finset_sum _ fun i _ ↦ integrableOn_finset_sum _ fun l _ ↦ h1 _ _ i l,
      integral_finset_sum _ fun l _ ↦ h1 _ _ _ l]
  have hterm : ∀ (I J' : Fin n) (i l : Fin d),
      (∫ p in Ω ×ˢ Ioo 0 T, BH p J' i * (C_const I J' i l * spacePartial l (fun q ↦ δlam q I) p)) =
        (∫ t in Ioo 0 T, ∫ y in frontier Ω,
          δlam (y, t) I * (C_const I J' i l * BH (y, t) J' i) * D.outwardNormal y l
            ∂D.boundaryMeasure) -
        ∫ p in Ω ×ˢ Ioo 0 T, δlam p I * (C_const I J' i l * spacePartial l (fun q ↦ BH q J' i) p) :=
    fun I J' i l ↦ by
      have ha : (∫ p in Ω ×ˢ Ioo 0 T,
            BH p J' i * (C_const I J' i l * spacePartial l (fun q ↦ δlam q I) p)) =
          C_const I J' i l * ∫ p in Ω ×ˢ Ioo 0 T,
            BH p J' i * spacePartial l (fun q ↦ δlam q I) p := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun (hΩ_open.measurableSet.prod measurableSet_Ioo)
          fun p _ ↦ by ring
      rw [ha, integral_prod_mul_spacePartial hΩ_bdd hD hT hU_open hJ hsub l
        (Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi hBH J') i) (Iff.mp contDiffOn_pi hδlam I),
        mul_sub]
      congr 1
      · rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
        rw [← integral_const_mul]
        refine setIntegral_congr_fun isClosed_frontier.measurableSet fun y _ ↦ by ring
      · rw [← integral_const_mul]
        refine setIntegral_congr_fun (hΩ_open.measurableSet.prod measurableSet_Ioo)
          fun p _ ↦ by ring
  rw [hswap1]
  simp_rw [hterm, Finset.sum_sub_distrib]
  congr 1
  · have h1_in : ∀ (I J' : Fin n) (i l : Fin d), IntegrableOn
        (fun t ↦ ∫ y in frontier Ω,
          δlam (y, t) I * (C_const I J' i l * BH (y, t) J' i) * D.outwardNormal y l
            ∂D.boundaryMeasure) (Ioo 0 T) volume := fun I J' i l ↦
      integrableOn_Ioo_integral_frontier_normal hΩ_bdd hD l (hb_cont I J' i l)
    simp_rw [← integral_finset_sum _ fun l _ ↦ h1_in _ _ _ l,
      ← integral_finset_sum _ fun i _ ↦ integrableOn_finset_sum _ fun l _ ↦ h1_in _ _ i l,
      ← integral_finset_sum _ fun J' _ ↦ integrableOn_finset_sum _ fun i _ ↦
        integrableOn_finset_sum _ fun l _ ↦ h1_in _ J' i l]
    rw [← integral_finset_sum _ fun I _ ↦ integrableOn_finset_sum _ fun J' _ ↦
      integrableOn_finset_sum _ fun i _ ↦ integrableOn_finset_sum _ fun l _ ↦ h1_in I J' i l]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    simp_rw [← integral_finset_sum _ fun l _ ↦ integrableOn_frontier_normal_mul hΩ_bdd hD
        (hb_cont _ _ _ l) l ht,
      ← integral_finset_sum _ fun i _ ↦ integrableOn_finset_sum _ fun l _ ↦
        integrableOn_frontier_normal_mul hΩ_bdd hD (hb_cont _ _ i l) l ht,
      ← integral_finset_sum _ fun J' _ ↦ integrableOn_finset_sum _ fun i _ ↦
        integrableOn_finset_sum _ fun l _ ↦
          integrableOn_frontier_normal_mul hΩ_bdd hD (hb_cont _ J' i l) l ht]
    rw [← integral_finset_sum _ fun I _ ↦ integrableOn_finset_sum _ fun J' _ ↦
      integrableOn_finset_sum _ fun i _ ↦ integrableOn_finset_sum _ fun l _ ↦
        integrableOn_frontier_normal_mul hΩ_bdd hD (hb_cont I J' i l) l ht]
    refine setIntegral_congr_fun isClosed_frontier.measurableSet fun y _ ↦ ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    calc
      (∑ J' : Fin n, ∑ i : Fin d, ∑ l : Fin d,
          δlam (y, t) I * (C_const I J' i l * BH (y, t) J' i) * D.outwardNormal y l)
        = ∑ J' : Fin n, ∑ l : Fin d, ∑ i : Fin d,
            δlam (y, t) I * (C_const I J' i l * BH (y, t) J' i) * D.outwardNormal y l :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ l : Fin d, ∑ J' : Fin n, ∑ i : Fin d,
            δlam (y, t) I * (C_const I J' i l * BH (y, t) J' i) * D.outwardNormal y l :=
          Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ by ring
  · simp_rw [← integral_finset_sum _ fun l _ ↦ h2 _ _ _ l,
      ← integral_finset_sum _ fun i _ ↦ integrableOn_finset_sum _ fun l _ ↦ h2 _ _ i l,
      ← integral_finset_sum _ fun J' _ ↦ integrableOn_finset_sum _ fun i _ ↦
        integrableOn_finset_sum _ fun l _ ↦ h2 _ J' i l]
    rw [← integral_finset_sum _ fun I _ ↦ integrableOn_finset_sum _ fun J' _ ↦
      integrableOn_finset_sum _ fun i _ ↦ integrableOn_finset_sum _ fun l _ ↦ h2 I J' i l]
    refine setIntegral_congr_fun (hΩ_open.measurableSet.prod measurableSet_Ioo) fun p _ ↦ ?_
    simp only [Finset.mul_sum]

private lemma ibvp_ibp_space_ρ
    {Ω U_open : Set (EuclideanSpace ℝ (Fin d))} {D : MeasureTheory.GaussGreenBundle d}
    {J : Set ℝ} {T : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hD : MeasureTheory.IsGaussGreenBoundaryDomain Ω D) (hT : 0 < T)
    (hU_open : IsOpen U_open) (hJ : IsOpen J) (hsub : closure Ω ×ˢ Icc 0 T ⊆ U_open ×ˢ J)
    {BH : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → ℝ}
    {δρ : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → Fin d → ℝ}
    (hBH : ContDiffOn ℝ 1 BH (U_open ×ˢ J)) (hδρ : ContDiffOn ℝ 1 δρ (U_open ×ˢ J)) :
    (∫ p in Ω ×ˢ Ioo 0 T, ∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d,
        BH p I i * spacePartial j (fun q ↦ δρ q I i j) p) =
      (∫ t in Ioo 0 T, ∫ y in frontier Ω,
        ∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d,
          δρ (y, t) I i j * BH (y, t) I i * D.outwardNormal y j ∂D.boundaryMeasure) -
      ∫ p in Ω ×ˢ Ioo 0 T, ∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d,
        δρ p I i j * spacePartial j (fun q ↦ BH q I i) p := by
  have h1 : ∀ (I : Fin n) (i j : Fin d), IntegrableOn
      (fun p ↦ BH p I i * spacePartial j (fun q ↦ δρ q I i j) p) (Ω ×ˢ Ioo 0 T) volume :=
    fun I i j ↦ integrableOn_prod_of_continuousOn hΩ_bdd
      (((Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi hBH I) i).continuousOn.mul
        (continuousOn_spacePartial j hU_open hJ
          (Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi
            (Iff.mp contDiffOn_pi hδρ I) i) j))).mono hsub)
  have h2 : ∀ (I : Fin n) (i j : Fin d), IntegrableOn
      (fun p ↦ δρ p I i j * spacePartial j (fun q ↦ BH q I i) p) (Ω ×ˢ Ioo 0 T) volume :=
    fun I i j ↦ integrableOn_prod_of_continuousOn hΩ_bdd
      (((Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi
        (Iff.mp contDiffOn_pi hδρ I) i) j).continuousOn.mul
        (continuousOn_spacePartial j hU_open hJ
          (Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi hBH I) i))).mono hsub)
  have hb_cont : ∀ (I : Fin n) (i j : Fin d), ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ δρ p I i j * BH p I i) (frontier Ω ×ˢ Icc 0 T) :=
    fun I i j ↦ (((Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi
      (Iff.mp contDiffOn_pi hδρ I) i) j).continuousOn.mul
      (Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi hBH I) i).continuousOn).mono hsub).mono
      (prod_mono frontier_subset_closure subset_rfl)
  rw [integral_finset_sum _ fun I _ ↦ integrableOn_finset_sum _ fun i _ ↦
      integrableOn_finset_sum _ fun j _ ↦ h1 I i j,
    integral_finset_sum _ fun I _ ↦ integrableOn_finset_sum _ fun i _ ↦
      integrableOn_finset_sum _ fun j _ ↦ h2 I i j]
  simp_rw [integral_finset_sum _ fun i _ ↦ integrableOn_finset_sum _ fun j _ ↦ h1 _ i j,
    integral_finset_sum _ fun j _ ↦ h1 _ _ j,
    integral_finset_sum _ fun i _ ↦ integrableOn_finset_sum _ fun j _ ↦ h2 _ i j,
    integral_finset_sum _ fun j _ ↦ h2 _ _ j]
  have hterm : ∀ (I : Fin n) (i j : Fin d),
      (∫ p in Ω ×ˢ Ioo 0 T, BH p I i * spacePartial j (fun q ↦ δρ q I i j) p) =
        (∫ t in Ioo 0 T, ∫ y in frontier Ω,
          δρ (y, t) I i j * BH (y, t) I i * D.outwardNormal y j ∂D.boundaryMeasure) -
        ∫ p in Ω ×ˢ Ioo 0 T, δρ p I i j * spacePartial j (fun q ↦ BH q I i) p := fun I i j ↦ by
    rw [integral_prod_mul_spacePartial hΩ_bdd hD hT hU_open hJ hsub j
      (Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi hBH I) i)
      (Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi hδρ I) i) j)]
    congr 1
    · refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦
        setIntegral_congr_fun isClosed_frontier.measurableSet fun y _ ↦ by ring
    · refine setIntegral_congr_fun (hΩ_open.measurableSet.prod measurableSet_Ioo)
        fun p _ ↦ mul_comm _ _
  simp_rw [hterm, Finset.sum_sub_distrib]
  congr 1
  have h1_in : ∀ (I : Fin n) (i j : Fin d), IntegrableOn
      (fun t ↦ ∫ y in frontier Ω, δρ (y, t) I i j * BH (y, t) I i * D.outwardNormal y j
        ∂D.boundaryMeasure) (Ioo 0 T) volume := fun I i j ↦
    integrableOn_Ioo_integral_frontier_normal hΩ_bdd hD j (hb_cont I i j)
  simp_rw [← integral_finset_sum _ fun j _ ↦ h1_in _ _ j,
    ← integral_finset_sum _ fun i _ ↦ integrableOn_finset_sum _ fun j _ ↦ h1_in _ i j]
  rw [← integral_finset_sum _ fun I _ ↦ integrableOn_finset_sum _ fun i _ ↦
    integrableOn_finset_sum _ fun j _ ↦ h1_in I i j]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  simp_rw [← integral_finset_sum _ fun j _ ↦ integrableOn_frontier_normal_mul hΩ_bdd hD
      (hb_cont _ _ j) j ht,
    ← integral_finset_sum _ fun i _ ↦ integrableOn_finset_sum _ fun j _ ↦
      integrableOn_frontier_normal_mul hΩ_bdd hD (hb_cont _ i j) j ht]
  rw [← integral_finset_sum _ fun I _ ↦ integrableOn_finset_sum _ fun i _ ↦
    integrableOn_finset_sum _ fun j _ ↦
      integrableOn_frontier_normal_mul hΩ_bdd hD (hb_cont I i j) j ht]

private lemma ibvp_ibp_space_Anl_lam
    {f_nl : (Fin n → ℝ) → (Fin n → Fin d → ℝ) → (Fin n → Fin d → Fin d → ℝ) → Fin n → ℝ}
    {A_nl : (Fin n → ℝ) → (Fin n → Fin d → ℝ) → (Fin n → Fin d → Fin d → ℝ) →
      Fin n → Fin d → ℝ}
    {Ω U_open : Set (EuclideanSpace ℝ (Fin d))} {D : MeasureTheory.GaussGreenBundle d}
    {J : Set ℝ} {T : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hD : MeasureTheory.IsGaussGreenBoundaryDomain Ω D) (hT : 0 < T)
    (hU_open : IsOpen U_open) (hJ : IsOpen J) (hsub : closure Ω ×ˢ Icc 0 T ⊆ U_open ×ˢ J)
    {uH : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → ℝ}
    {BH : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → ℝ}
    {CH : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → Fin d → ℝ}
    {δlam : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → ℝ}
    (huH : ContDiffOn ℝ 1 uH (U_open ×ˢ J)) (hBH : ContDiffOn ℝ 1 BH (U_open ×ˢ J))
    (hCH : ContDiffOn ℝ 1 CH (U_open ×ˢ J)) (hδlam : ContDiffOn ℝ 1 δlam (U_open ×ˢ J))
    (hF_cd : ContDiff ℝ 1 (ibvpNonlinearFlux f_nl A_nl)) :
    (∫ p in Ω ×ˢ Ioo 0 T, ∑ I : Fin n, ∑ k : Fin d,
        A_nl (uH p) (BH p) (CH p) I k * spacePartial k (fun q ↦ δlam q I) p) =
      (∫ t in Ioo 0 T, ∫ y in frontier Ω,
        ∑ I : Fin n, δlam (y, t) I *
          ∑ k : Fin d, A_nl (uH (y, t)) (BH (y, t)) (CH (y, t)) I k * D.outwardNormal y k
            ∂D.boundaryMeasure) -
      ∫ p in Ω ×ˢ Ioo 0 T, ∑ I : Fin n, δlam p I *
        ∑ k : Fin d, spacePartial k (fun q ↦ A_nl (uH q) (BH q) (CH q) I k) p := by
  have hAnl_cd : ∀ (I : Fin n) (k : Fin d),
      ContDiffOn ℝ 1 (fun p ↦ A_nl (uH p) (BH p) (CH p) I k) (U_open ×ˢ J) := fun I k ↦ by
    have hcomp : ContDiffOn ℝ 1
        (fun p ↦ (f_nl (uH p) (BH p) (CH p), A_nl (uH p) (BH p) (CH p))) (U_open ×ˢ J) := by
      simpa only [Function.comp_def, ibvpNonlinearFlux_apply] using
        hF_cd.comp_contDiffOn (huH.prodMk (hBH.prodMk hCH))
    exact Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi hcomp.snd I) k
  have h1 : ∀ (I : Fin n) (k : Fin d), IntegrableOn
      (fun p ↦ A_nl (uH p) (BH p) (CH p) I k * spacePartial k (fun q ↦ δlam q I) p)
      (Ω ×ˢ Ioo 0 T) volume := fun I k ↦
    integrableOn_prod_of_continuousOn hΩ_bdd
      (((hAnl_cd I k).continuousOn.mul
        (continuousOn_spacePartial k hU_open hJ (Iff.mp contDiffOn_pi hδlam I))).mono hsub)
  have h2 : ∀ (I : Fin n) (k : Fin d), IntegrableOn
      (fun p ↦ δlam p I * spacePartial k (fun q ↦ A_nl (uH q) (BH q) (CH q) I k) p)
      (Ω ×ˢ Ioo 0 T) volume := fun I k ↦
    integrableOn_prod_of_continuousOn hΩ_bdd
      (((Iff.mp contDiffOn_pi hδlam I).continuousOn.mul
        (continuousOn_spacePartial k hU_open hJ (hAnl_cd I k))).mono hsub)
  have hb_cont : ∀ (I : Fin n) (k : Fin d), ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ δlam p I * A_nl (uH p) (BH p) (CH p) I k)
      (frontier Ω ×ˢ Icc 0 T) := fun I k ↦
    (((Iff.mp contDiffOn_pi hδlam I).continuousOn.mul (hAnl_cd I k).continuousOn).mono hsub).mono
      (prod_mono frontier_subset_closure subset_rfl)
  simp_rw [Finset.mul_sum]
  rw [integral_finset_sum Finset.univ fun I _ ↦
      integrableOn_finset_sum Finset.univ fun k _ ↦ h1 I k,
    integral_finset_sum Finset.univ fun I _ ↦
      integrableOn_finset_sum Finset.univ fun k _ ↦ h2 I k]
  simp_rw [integral_finset_sum Finset.univ fun k _ ↦ h1 _ k,
    integral_finset_sum Finset.univ fun k _ ↦ h2 _ k]
  have hterm : ∀ (I : Fin n) (k : Fin d),
      (∫ p in Ω ×ˢ Ioo 0 T,
          A_nl (uH p) (BH p) (CH p) I k * spacePartial k (fun q ↦ δlam q I) p) =
        (∫ t in Ioo 0 T, ∫ y in frontier Ω,
          δlam (y, t) I * A_nl (uH (y, t)) (BH (y, t)) (CH (y, t)) I k * D.outwardNormal y k
            ∂D.boundaryMeasure) -
        ∫ p in Ω ×ˢ Ioo 0 T,
          δlam p I * spacePartial k (fun q ↦ A_nl (uH q) (BH q) (CH q) I k) p := fun I k ↦ by
    rw [integral_prod_mul_spacePartial hΩ_bdd hD hT hU_open hJ hsub k
      (hAnl_cd I k) (Iff.mp contDiffOn_pi hδlam I)]
    congr 1
    · refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦
        setIntegral_congr_fun isClosed_frontier.measurableSet fun y _ ↦ by ring
    · refine setIntegral_congr_fun (hΩ_open.measurableSet.prod measurableSet_Ioo)
        fun p _ ↦ mul_comm _ _
  simp_rw [hterm, Finset.sum_sub_distrib]
  congr 1
  · have h1_in : ∀ (I : Fin n) (k : Fin d), IntegrableOn
        (fun t ↦ ∫ y in frontier Ω,
          δlam (y, t) I * A_nl (uH (y, t)) (BH (y, t)) (CH (y, t)) I k * D.outwardNormal y k
            ∂D.boundaryMeasure) (Ioo 0 T) volume := fun I k ↦
      integrableOn_Ioo_integral_frontier_normal hΩ_bdd hD k (hb_cont I k)
    simp_rw [← integral_finset_sum _ fun k _ ↦ h1_in _ k]
    rw [← integral_finset_sum _ fun I _ ↦ integrableOn_finset_sum _ fun k _ ↦ h1_in I k]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    simp_rw [← integral_finset_sum _ fun k _ ↦ integrableOn_frontier_normal_mul hΩ_bdd hD
        (hb_cont _ k) k ht]
    rw [← integral_finset_sum _ fun I _ ↦ integrableOn_finset_sum _ fun k _ ↦
      integrableOn_frontier_normal_mul hΩ_bdd hD (hb_cont I k) k ht]
    refine setIntegral_congr_fun isClosed_frontier.measurableSet fun y _ ↦ ?_
    refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Spacetime integration by parts of the interior first variation $\delta S$**
(`Dislocations_dual.tex`, Section 5, lines 363–374): integrates $\delta S$ by parts in time and
space on $\Omega \times (0, T)$, collecting the initial and terminal time terms at $t = 0, T$, the
interior PDE residuals `ibvpEvolutionResidual`, `ibvpGradResidual`, `ibvpHessResidual`, and the
lateral boundary integrals involving `ibvpTractionFlux`, $u^H$, and $B^H$. -/
theorem ibvpInteriorFirstVariation_eq_collected
    {A_const : Fin n → Fin n → ℝ} {B_const : Fin n → Fin n → Fin d → ℝ}
    {C_const : Fin n → Fin n → Fin d → Fin d → ℝ}
    {f_nl : (Fin n → ℝ) → (Fin n → Fin d → ℝ) → (Fin n → Fin d → Fin d → ℝ) → Fin n → ℝ}
    {A_nl : (Fin n → ℝ) → (Fin n → Fin d → ℝ) → (Fin n → Fin d → Fin d → ℝ) →
      Fin n → Fin d → ℝ}
    {Ω U_open : Set (EuclideanSpace ℝ (Fin d))} {D : MeasureTheory.GaussGreenBundle d}
    {J : Set ℝ} {T : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hD : MeasureTheory.IsGaussGreenBoundaryDomain Ω D) (hT : 0 < T)
    (hU_open : IsOpen U_open) (hJ : IsOpen J) (hsub : closure Ω ×ˢ Icc 0 T ⊆ U_open ×ˢ J)
    {uH δlam : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → ℝ}
    {BH δγ : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → ℝ}
    {CH δρ : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → Fin d → ℝ}
    (huH : ContDiffOn ℝ 1 uH (U_open ×ˢ J)) (hBH : ContDiffOn ℝ 1 BH (U_open ×ˢ J))
    (hCH : ContDiffOn ℝ 1 CH (U_open ×ˢ J))
    (hδlam : ContDiffOn ℝ 1 δlam (U_open ×ˢ J)) (hδγ : ContDiffOn ℝ 1 δγ (U_open ×ˢ J))
    (hδρ : ContDiffOn ℝ 1 δρ (U_open ×ˢ J))
    (hF_cd : ContDiff ℝ 1 (ibvpNonlinearFlux f_nl A_nl)) :
    ibvpInteriorFirstVariation A_const B_const C_const f_nl A_nl Ω T uH BH CH δlam δγ δρ =
      (∫ x in Ω, ∑ I : Fin n, δlam (x, 0) I * uH (x, 0) I) -
      (∫ x in Ω, ∑ I : Fin n, δlam (x, T) I * uH (x, T) I) +
      (∫ p in Ω ×ˢ Ioo 0 T, ∑ I : Fin n,
        δlam p I * ibvpEvolutionResidual A_const B_const C_const f_nl A_nl uH BH CH p I) +
      (∫ t in Ioo 0 T, ∫ y in frontier Ω,
        ∑ I : Fin n, δlam (y, t) I *
          ∑ k : Fin d,
            ibvpTractionFlux B_const C_const A_nl (uH (y, t)) (BH (y, t)) (CH (y, t)) I k *
            D.outwardNormal y k ∂D.boundaryMeasure) -
      (∫ t in Ioo 0 T, ∫ y in frontier Ω,
        ∑ I : Fin n, ∑ i : Fin d, δγ (y, t) I i * uH (y, t) I * D.outwardNormal y i
          ∂D.boundaryMeasure) +
      (∫ p in Ω ×ˢ Ioo 0 T, ∑ I : Fin n, ∑ i : Fin d,
        δγ p I i * ibvpGradResidual uH BH p I i) -
      (∫ t in Ioo 0 T, ∫ y in frontier Ω,
        ∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d,
          δρ (y, t) I i j * BH (y, t) I i * D.outwardNormal y j ∂D.boundaryMeasure) +
      (∫ p in Ω ×ˢ Ioo 0 T, ∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d,
        δρ p I i j * ibvpHessResidual BH CH p I i j) := by
  have hF_comp : ContDiffOn ℝ 1
      (fun p ↦ (f_nl (uH p) (BH p) (CH p), A_nl (uH p) (BH p) (CH p))) (U_open ×ˢ J) := by
    simpa only [Function.comp_def, ibvpNonlinearFlux_apply] using
      hF_cd.comp_contDiffOn (huH.prodMk (hBH.prodMk hCH))
  have hf_cd : ContDiffOn ℝ 1 (fun p ↦ f_nl (uH p) (BH p) (CH p)) (U_open ×ˢ J) := hF_comp.fst
  have hAnl_cd : ∀ (I : Fin n) (k : Fin d),
      ContDiffOn ℝ 1 (fun p ↦ A_nl (uH p) (BH p) (CH p) I k) (U_open ×ˢ J) := fun I k ↦
    Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi hF_comp.snd I) k
  have h_int : ∀ {g : EuclideanSpace ℝ (Fin d) × ℝ → ℝ},
      ContinuousOn g (U_open ×ˢ J) → IntegrableOn g (Ω ×ˢ Ioo 0 T) volume := fun hg ↦
    integrableOn_prod_of_continuousOn hΩ_bdd (hg.mono hsub)
  let T1 := fun p ↦ -(∑ I : Fin n, uH p I * timePartial (fun q ↦ δlam q I) p)
  let T2 := fun p ↦ -(∑ I : Fin n, ∑ i : Fin d, uH p I * spacePartial i (fun q ↦ δγ q I i) p)
  let T3 := fun p ↦ ∑ I : Fin n, uH p I *
    (∑ J' : Fin n, ∑ k : Fin d, B_const J' I k * spacePartial k (fun q ↦ δlam q J') p)
  let T4 := fun p ↦ -(∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d,
    BH p I i * spacePartial j (fun q ↦ δρ q I i j) p)
  let T5 := fun p ↦ ∑ I : Fin n, ∑ i : Fin d, BH p I i *
    (∑ J' : Fin n, ∑ l : Fin d, C_const J' I i l * spacePartial l (fun q ↦ δlam q J') p)
  let T6 := fun p ↦ ∑ I : Fin n, ∑ k : Fin d,
    A_nl (uH p) (BH p) (CH p) I k * spacePartial k (fun q ↦ δlam q I) p
  let T7 := fun p ↦ -(∑ I : Fin n, δlam p I *
    ((∑ J' : Fin n, A_const I J' * uH p J') + f_nl (uH p) (BH p) (CH p) I))
  let T8 := fun p ↦ -(∑ I : Fin n, ∑ i : Fin d, δγ p I i * BH p I i) -
    (∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d, δρ p I i j * CH p I i j)
  have hT1 : IntegrableOn T1 (Ω ×ˢ Ioo 0 T) volume :=
    (integrableOn_finset_sum _ fun I _ ↦ h_int ((Iff.mp contDiffOn_pi huH I).continuousOn.mul
      (continuousOn_timePartial hU_open hJ (Iff.mp contDiffOn_pi hδlam I)))).neg
  have hT2 : IntegrableOn T2 (Ω ×ˢ Ioo 0 T) volume :=
    (integrableOn_finset_sum _ fun I _ ↦ integrableOn_finset_sum _ fun i _ ↦
      h_int ((Iff.mp contDiffOn_pi huH I).continuousOn.mul
        (continuousOn_spacePartial i hU_open hJ
          (Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi hδγ I) i)))).neg
  have hT3 : IntegrableOn T3 (Ω ×ˢ Ioo 0 T) volume :=
    integrableOn_finset_sum Finset.univ fun I _ ↦
      (integrableOn_finset_sum Finset.univ fun J' _ ↦
        integrableOn_finset_sum Finset.univ fun k _ ↦ h_int
          ((Iff.mp contDiffOn_pi huH I).continuousOn.mul
            ((continuousOn_const (c := B_const J' I k)).mul
              (continuousOn_spacePartial k hU_open hJ
                (Iff.mp contDiffOn_pi hδlam J'))))).congr_fun
        (fun p _ ↦ by simp only [Finset.mul_sum, Pi.mul_apply])
        (hΩ_open.measurableSet.prod measurableSet_Ioo)
  have hT4 : IntegrableOn T4 (Ω ×ˢ Ioo 0 T) volume :=
    (integrableOn_finset_sum _ fun I _ ↦ integrableOn_finset_sum _ fun i _ ↦
      integrableOn_finset_sum _ fun j _ ↦
        h_int ((Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi hBH I) i).continuousOn.mul
          (continuousOn_spacePartial j hU_open hJ
            (Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi
              (Iff.mp contDiffOn_pi hδρ I) i) j)))).neg
  have hT5 : IntegrableOn T5 (Ω ×ˢ Ioo 0 T) volume :=
    integrableOn_finset_sum Finset.univ fun I _ ↦ integrableOn_finset_sum Finset.univ fun i _ ↦
      (integrableOn_finset_sum Finset.univ fun J' _ ↦
        integrableOn_finset_sum Finset.univ fun l _ ↦ h_int
          ((Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi hBH I) i).continuousOn.mul
            ((continuousOn_const (c := C_const J' I i l)).mul
              (continuousOn_spacePartial l hU_open hJ
                (Iff.mp contDiffOn_pi hδlam J'))))).congr_fun
        (fun p _ ↦ by simp only [Finset.mul_sum, Pi.mul_apply])
        (hΩ_open.measurableSet.prod measurableSet_Ioo)
  have hT6 : IntegrableOn T6 (Ω ×ˢ Ioo 0 T) volume :=
    integrableOn_finset_sum _ fun I _ ↦ integrableOn_finset_sum _ fun k _ ↦
      h_int ((hAnl_cd I k).continuousOn.mul
        (continuousOn_spacePartial k hU_open hJ (Iff.mp contDiffOn_pi hδlam I)))
  have hT7 : IntegrableOn T7 (Ω ×ˢ Ioo 0 T) volume :=
    (integrableOn_finset_sum _ fun I _ ↦ h_int ((Iff.mp contDiffOn_pi hδlam I).continuousOn.mul
      ((continuousOn_finset_sum _ fun J' _ ↦
          continuousOn_const.mul (Iff.mp contDiffOn_pi huH J').continuousOn).add
        (Iff.mp contDiffOn_pi hf_cd I).continuousOn))).neg
  have hT8 : IntegrableOn T8 (Ω ×ˢ Ioo 0 T) volume :=
    (integrableOn_finset_sum _ fun I _ ↦ integrableOn_finset_sum _ fun i _ ↦
      h_int ((Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi hδγ I) i).continuousOn.mul
        (Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi hBH I) i).continuousOn)).neg.sub
    (integrableOn_finset_sum _ fun I _ ↦ integrableOn_finset_sum _ fun i _ ↦
      integrableOn_finset_sum _ fun j _ ↦
        h_int ((Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi
          (Iff.mp contDiffOn_pi hδρ I) i) j).continuousOn.mul
          (Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi
            (Iff.mp contDiffOn_pi hCH I) i) j).continuousOn))
  have hsplit_pt : ∀ p,
      -ibvpPairingUP (uH p, BH p, CH p) (ibvpDualP A_const B_const C_const δlam δγ δρ p) -
        ibvpPairingLF (ibvpDualL δlam p) (ibvpNonlinearFlux f_nl A_nl (uH p, BH p, CH p)) =
      T1 p + T2 p + T3 p + T4 p + T5 p + T6 p + T7 p + T8 p := fun p ↦ by
    rw [ibvpInteriorFirstVariation_integrand_eq]
    dsimp only [T1, T2, T3, T4, T5, T6, T7, T8]
    have hA_swap : (∑ I : Fin n, uH p I * ∑ J' : Fin n, A_const J' I * δlam p J') =
        ∑ I : Fin n, δlam p I * ∑ J' : Fin n, A_const I J' * uH p J' := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    simp only [mul_sub, mul_add, Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      at hA_swap ⊢
    rw [hA_swap]
    simp_rw [mul_comm (f_nl _ _ _ _) _, mul_comm (BH _ _ _) (δγ _ _ _),
      mul_comm (CH _ _ _ _) (δρ _ _ _ _)]
    ring
  rw [ibvpInteriorFirstVariation_apply]
  simp_rw [hsplit_pt]
  have ha1 := integral_add (hT1.add hT2 |>.add hT3 |>.add hT4 |>.add hT5 |>.add hT6 |>.add hT7) hT8
  have ha2 := integral_add (hT1.add hT2 |>.add hT3 |>.add hT4 |>.add hT5 |>.add hT6) hT7
  have ha3 := integral_add (hT1.add hT2 |>.add hT3 |>.add hT4 |>.add hT5) hT6
  have ha4 := integral_add (hT1.add hT2 |>.add hT3 |>.add hT4) hT5
  have ha5 := integral_add (hT1.add hT2 |>.add hT3) hT4
  have ha6 := integral_add (hT1.add hT2) hT3
  have ha7 := integral_add hT1 hT2
  simp only [Pi.add_apply] at ha1 ha2 ha3 ha4 ha5 ha6 ha7
  rw [ha1, ha2, ha3, ha4, ha5, ha6, ha7]
  have hi1 : ∫ p in Ω ×ˢ Ioo 0 T, T1 p = -(∫ p in Ω ×ˢ Ioo 0 T, ∑ I : Fin n,
      uH p I * timePartial (fun q ↦ δlam q I) p) := integral_neg _
  have hi2 : ∫ p in Ω ×ˢ Ioo 0 T, T2 p = -(∫ p in Ω ×ˢ Ioo 0 T, ∑ I : Fin n, ∑ i : Fin d,
      uH p I * spacePartial i (fun q ↦ δγ q I i) p) := integral_neg _
  have hi4 : ∫ p in Ω ×ˢ Ioo 0 T, T4 p = -(∫ p in Ω ×ˢ Ioo 0 T, ∑ I : Fin n, ∑ i : Fin d,
      ∑ j : Fin d, BH p I i * spacePartial j (fun q ↦ δρ q I i j) p) := integral_neg _
  rw [hi1, hi2, hi4,
    ibvp_ibp_time_lam hΩ_open hΩ_bdd hT hU_open hJ hsub huH hδlam,
    ibvp_ibp_space_γ hΩ_open hΩ_bdd hD hT hU_open hJ hsub huH hδγ,
    ibvp_ibp_space_B_lam B_const hΩ_open hΩ_bdd hD hT hU_open hJ hsub huH hδlam,
    ibvp_ibp_space_ρ hΩ_open hΩ_bdd hD hT hU_open hJ hsub hBH hδρ,
    ibvp_ibp_space_C_lam C_const hΩ_open hΩ_bdd hD hT hU_open hJ hsub hBH hδlam,
    ibvp_ibp_space_Anl_lam hΩ_open hΩ_bdd hD hT hU_open hJ hsub huH hBH hCH hδlam hF_cd]
  have hbd_flux :
      (∫ t in Ioo 0 T, ∫ y in frontier Ω,
        ∑ I : Fin n, δlam (y, t) I *
          ∑ k : Fin d, (∑ J' : Fin n, B_const I J' k * uH (y, t) J') * D.outwardNormal y k
            ∂D.boundaryMeasure) +
      (∫ t in Ioo 0 T, ∫ y in frontier Ω,
        ∑ I : Fin n, δlam (y, t) I *
          ∑ k : Fin d, (∑ J' : Fin n, ∑ i : Fin d, C_const I J' i k * BH (y, t) J' i) *
            D.outwardNormal y k ∂D.boundaryMeasure) +
      (∫ t in Ioo 0 T, ∫ y in frontier Ω,
        ∑ I : Fin n, δlam (y, t) I *
          ∑ k : Fin d, A_nl (uH (y, t)) (BH (y, t)) (CH (y, t)) I k * D.outwardNormal y k
            ∂D.boundaryMeasure) =
      ∫ t in Ioo 0 T, ∫ y in frontier Ω,
        ∑ I : Fin n, δlam (y, t) I *
          ∑ k : Fin d,
            ibvpTractionFlux B_const C_const A_nl (uH (y, t)) (BH (y, t)) (CH (y, t)) I k *
            D.outwardNormal y k ∂D.boundaryMeasure := by
    have hcongr_t : EqOn
        (fun t ↦ (∫ y in frontier Ω,
            ∑ I : Fin n, δlam (y, t) I *
              ∑ k : Fin d, (∑ J' : Fin n, B_const I J' k * uH (y, t) J') * D.outwardNormal y k
                ∂D.boundaryMeasure) +
          (∫ y in frontier Ω,
            ∑ I : Fin n, δlam (y, t) I *
              ∑ k : Fin d, (∑ J' : Fin n, ∑ i : Fin d, C_const I J' i k * BH (y, t) J' i) *
                D.outwardNormal y k ∂D.boundaryMeasure) +
          (∫ y in frontier Ω,
            ∑ I : Fin n, δlam (y, t) I *
              ∑ k : Fin d, A_nl (uH (y, t)) (BH (y, t)) (CH (y, t)) I k * D.outwardNormal y k
                ∂D.boundaryMeasure))
        (fun t ↦ ∫ y in frontier Ω,
          ∑ I : Fin n, δlam (y, t) I *
            ∑ k : Fin d,
              ibvpTractionFlux B_const C_const A_nl (uH (y, t)) (BH (y, t)) (CH (y, t)) I k *
              D.outwardNormal y k ∂D.boundaryMeasure) (Ioo 0 T) := fun t ht ↦ by
      have hf1 : IntegrableOn (fun y ↦ ∑ I : Fin n, δlam (y, t) I *
          ∑ k : Fin d, (∑ J' : Fin n, B_const I J' k * uH (y, t) J') * D.outwardNormal y k)
          (frontier Ω) D.boundaryMeasure :=
        integrableOn_finset_sum Finset.univ fun I _ ↦
          (integrableOn_finset_sum Finset.univ fun k _ ↦
            integrableOn_frontier_normal_mul hΩ_bdd hD
              ((((Iff.mp contDiffOn_pi hδlam I).continuousOn.mul
                (continuousOn_finset_sum Finset.univ fun J' _ ↦
                  (continuousOn_const (c := B_const I J' k)).mul
                    (Iff.mp contDiffOn_pi huH J').continuousOn)).mono hsub).mono
                (prod_mono frontier_subset_closure subset_rfl)) k ht).congr_fun
            (fun y _ ↦ by
              simp only [Pi.mul_apply, Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
            isClosed_frontier.measurableSet
      have hf2 : IntegrableOn (fun y ↦ ∑ I : Fin n, δlam (y, t) I *
          ∑ k : Fin d, (∑ J' : Fin n, ∑ i : Fin d, C_const I J' i k * BH (y, t) J' i) *
            D.outwardNormal y k) (frontier Ω) D.boundaryMeasure :=
        integrableOn_finset_sum Finset.univ fun I _ ↦
          (integrableOn_finset_sum Finset.univ fun k _ ↦
            integrableOn_frontier_normal_mul hΩ_bdd hD
              ((((Iff.mp contDiffOn_pi hδlam I).continuousOn.mul
                (continuousOn_finset_sum Finset.univ fun J' _ ↦
                  continuousOn_finset_sum Finset.univ fun i _ ↦
                    (continuousOn_const (c := C_const I J' i k)).mul
                      (Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi hBH J') i).continuousOn)).mono
                hsub).mono (prod_mono frontier_subset_closure subset_rfl)) k ht).congr_fun
            (fun y _ ↦ by
              simp only [Pi.mul_apply, Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun _ _ ↦
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
            isClosed_frontier.measurableSet
      have hf3 : IntegrableOn (fun y ↦ ∑ I : Fin n, δlam (y, t) I *
          ∑ k : Fin d, A_nl (uH (y, t)) (BH (y, t)) (CH (y, t)) I k * D.outwardNormal y k)
          (frontier Ω) D.boundaryMeasure :=
        integrableOn_finset_sum Finset.univ fun I _ ↦
          (integrableOn_finset_sum Finset.univ fun k _ ↦
            integrableOn_frontier_normal_mul hΩ_bdd hD
              ((((Iff.mp contDiffOn_pi hδlam I).continuousOn.mul (hAnl_cd I k).continuousOn).mono
                hsub).mono (prod_mono frontier_subset_closure subset_rfl)) k ht).congr_fun
            (fun y _ ↦ by
              simp only [Pi.mul_apply, Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring)
            isClosed_frontier.measurableSet
      dsimp only
      have ha := integral_add hf1 hf2
      have hb := integral_add (hf1.add hf2) hf3
      simp only [Pi.add_apply] at ha hb
      rw [← ha, ← hb]
      refine setIntegral_congr_fun isClosed_frontier.measurableSet fun y _ ↦ ?_
      simp only [ibvpTractionFlux_apply, Finset.mul_sum, add_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hi_b1 : IntegrableOn (fun t ↦ ∫ y in frontier Ω, ∑ I : Fin n, δlam (y, t) I *
        ∑ k : Fin d, (∑ J' : Fin n, B_const I J' k * uH (y, t) J') * D.outwardNormal y k
          ∂D.boundaryMeasure) (Ioo 0 T) volume := by
      have hb1_cont : ∀ (I : Fin n) (k : Fin d), ContinuousOn
          (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
            δlam p I * ∑ J' : Fin n, B_const I J' k * uH p J')
          (frontier Ω ×ˢ Icc 0 T) := fun I k ↦
        (((Iff.mp contDiffOn_pi hδlam I).continuousOn.mul
          (continuousOn_finset_sum _ fun J' _ ↦
            continuousOn_const.mul (Iff.mp contDiffOn_pi huH J').continuousOn)).mono hsub).mono
          (prod_mono frontier_subset_closure subset_rfl)
      have hterm_i : ∀ (I : Fin n) (k : Fin d), IntegrableOn (fun t ↦ ∫ y in frontier Ω,
          (δlam (y, t) I * ∑ J' : Fin n, B_const I J' k * uH (y, t) J') * D.outwardNormal y k
            ∂D.boundaryMeasure) (Ioo 0 T) volume := fun I k ↦
        integrableOn_Ioo_integral_frontier_normal hΩ_bdd hD k (hb1_cont I k)
      refine (integrableOn_finset_sum Finset.univ fun I _ ↦
        integrableOn_finset_sum Finset.univ fun k _ ↦ hterm_i I k).congr_fun
        (fun t ht ↦ ?_) measurableSet_Ioo
      simp_rw [← integral_finset_sum _ fun k _ ↦
        integrableOn_frontier_normal_mul hΩ_bdd hD (hb1_cont _ k) k ht]
      rw [← integral_finset_sum _ fun I _ ↦ integrableOn_finset_sum _ fun k _ ↦
        integrableOn_frontier_normal_mul hΩ_bdd hD (hb1_cont I k) k ht]
      refine setIntegral_congr_fun isClosed_frontier.measurableSet fun y _ ↦ ?_
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hi_b2 : IntegrableOn (fun t ↦ ∫ y in frontier Ω, ∑ I : Fin n, δlam (y, t) I *
        ∑ k : Fin d, (∑ J' : Fin n, ∑ i : Fin d, C_const I J' i k * BH (y, t) J' i) *
          D.outwardNormal y k ∂D.boundaryMeasure) (Ioo 0 T) volume := by
      have hb2_cont : ∀ (I : Fin n) (k : Fin d), ContinuousOn
          (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
            δlam p I * ∑ J' : Fin n, ∑ i : Fin d, C_const I J' i k * BH p J' i)
          (frontier Ω ×ˢ Icc 0 T) := fun I k ↦
        (((Iff.mp contDiffOn_pi hδlam I).continuousOn.mul
          (continuousOn_finset_sum _ fun J' _ ↦ continuousOn_finset_sum _ fun i _ ↦
            continuousOn_const.mul
              (Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi hBH J') i).continuousOn)).mono hsub).mono
          (prod_mono frontier_subset_closure subset_rfl)
      have hterm_i : ∀ (I : Fin n) (k : Fin d), IntegrableOn (fun t ↦ ∫ y in frontier Ω,
          (δlam (y, t) I * ∑ J' : Fin n, ∑ i : Fin d, C_const I J' i k * BH (y, t) J' i) *
            D.outwardNormal y k ∂D.boundaryMeasure) (Ioo 0 T) volume := fun I k ↦
        integrableOn_Ioo_integral_frontier_normal hΩ_bdd hD k (hb2_cont I k)
      refine (integrableOn_finset_sum Finset.univ fun I _ ↦
        integrableOn_finset_sum Finset.univ fun k _ ↦ hterm_i I k).congr_fun
        (fun t ht ↦ ?_) measurableSet_Ioo
      simp_rw [← integral_finset_sum _ fun k _ ↦
        integrableOn_frontier_normal_mul hΩ_bdd hD (hb2_cont _ k) k ht]
      rw [← integral_finset_sum _ fun I _ ↦ integrableOn_finset_sum _ fun k _ ↦
        integrableOn_frontier_normal_mul hΩ_bdd hD (hb2_cont I k) k ht]
      refine setIntegral_congr_fun isClosed_frontier.measurableSet fun y _ ↦ ?_
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hi_b3 : IntegrableOn (fun t ↦ ∫ y in frontier Ω, ∑ I : Fin n, δlam (y, t) I *
        ∑ k : Fin d, A_nl (uH (y, t)) (BH (y, t)) (CH (y, t)) I k * D.outwardNormal y k
          ∂D.boundaryMeasure) (Ioo 0 T) volume := by
      have hb3_cont : ∀ (I : Fin n) (k : Fin d), ContinuousOn
          (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
            δlam p I * A_nl (uH p) (BH p) (CH p) I k)
          (frontier Ω ×ˢ Icc 0 T) := fun I k ↦
        (((Iff.mp contDiffOn_pi hδlam I).continuousOn.mul (hAnl_cd I k).continuousOn).mono
          hsub).mono (prod_mono frontier_subset_closure subset_rfl)
      have hterm_i : ∀ (I : Fin n) (k : Fin d), IntegrableOn (fun t ↦ ∫ y in frontier Ω,
          (δlam (y, t) I * A_nl (uH (y, t)) (BH (y, t)) (CH (y, t)) I k) * D.outwardNormal y k
            ∂D.boundaryMeasure) (Ioo 0 T) volume := fun I k ↦
        integrableOn_Ioo_integral_frontier_normal hΩ_bdd hD k (hb3_cont I k)
      refine (integrableOn_finset_sum Finset.univ fun I _ ↦
        integrableOn_finset_sum Finset.univ fun k _ ↦ hterm_i I k).congr_fun
        (fun t ht ↦ ?_) measurableSet_Ioo
      simp_rw [← integral_finset_sum _ fun k _ ↦
        integrableOn_frontier_normal_mul hΩ_bdd hD (hb3_cont _ k) k ht]
      rw [← integral_finset_sum _ fun I _ ↦ integrableOn_finset_sum _ fun k _ ↦
        integrableOn_frontier_normal_mul hΩ_bdd hD (hb3_cont I k) k ht]
      refine setIntegral_congr_fun isClosed_frontier.measurableSet fun y _ ↦ ?_
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    have hb1 := integral_add hi_b1 hi_b2
    have hb2 := integral_add (hi_b1.add hi_b2) hi_b3
    simp only [Pi.add_apply] at hb1 hb2
    rw [← hb1, ← hb2]
    exact setIntegral_congr_fun measurableSet_Ioo hcongr_t
  have hint_res :
      ((∫ p in Ω ×ˢ Ioo 0 T, ∑ I : Fin n, δlam p I * timePartial (fun q ↦ uH q I) p) -
        (∫ p in Ω ×ˢ Ioo 0 T, ∑ I : Fin n, δlam p I *
          (∑ J' : Fin n, ∑ k : Fin d, B_const I J' k * spacePartial k (fun q ↦ uH q J') p)) -
        (∫ p in Ω ×ˢ Ioo 0 T, ∑ I : Fin n, δlam p I *
          (∑ J' : Fin n, ∑ i : Fin d, ∑ l : Fin d,
            C_const I J' i l * spacePartial l (fun q ↦ BH q J' i) p)) -
        (∫ p in Ω ×ˢ Ioo 0 T, ∑ I : Fin n, δlam p I *
          ∑ k : Fin d, spacePartial k (fun q ↦ A_nl (uH q) (BH q) (CH q) I k) p) +
        ∫ p in Ω ×ˢ Ioo 0 T, T7 p) +
      ((∫ p in Ω ×ˢ Ioo 0 T,
          ∑ I : Fin n, ∑ i : Fin d, δγ p I i * spacePartial i (fun q ↦ uH q I) p) +
        (∫ p in Ω ×ˢ Ioo 0 T, ∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d,
          δρ p I i j * spacePartial j (fun q ↦ BH q I i) p) +
        ∫ p in Ω ×ˢ Ioo 0 T, T8 p) =
      (∫ p in Ω ×ˢ Ioo 0 T, ∑ I : Fin n,
        δlam p I * ibvpEvolutionResidual A_const B_const C_const f_nl A_nl uH BH CH p I) +
      (∫ p in Ω ×ˢ Ioo 0 T, ∑ I : Fin n, ∑ i : Fin d,
        δγ p I i * ibvpGradResidual uH BH p I i) +
      (∫ p in Ω ×ˢ Ioo 0 T, ∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d,
        δρ p I i j * ibvpHessResidual BH CH p I i j) := by
    have hr1 : IntegrableOn (fun p ↦ ∑ I : Fin n, δlam p I * timePartial (fun q ↦ uH q I) p)
        (Ω ×ˢ Ioo 0 T) volume := integrableOn_finset_sum _ fun I _ ↦ h_int
      ((Iff.mp contDiffOn_pi hδlam I).continuousOn.mul
        (continuousOn_timePartial hU_open hJ (Iff.mp contDiffOn_pi huH I)))
    have hr2 : IntegrableOn (fun p ↦ ∑ I : Fin n, δlam p I *
        (∑ J' : Fin n, ∑ k : Fin d, B_const I J' k * spacePartial k (fun q ↦ uH q J') p))
        (Ω ×ˢ Ioo 0 T) volume := integrableOn_finset_sum Finset.univ fun I _ ↦
      (integrableOn_finset_sum Finset.univ fun J' _ ↦
        integrableOn_finset_sum Finset.univ fun k _ ↦ h_int
          ((Iff.mp contDiffOn_pi hδlam I).continuousOn.mul
            ((continuousOn_const (c := B_const I J' k)).mul
              (continuousOn_spacePartial k hU_open hJ (Iff.mp contDiffOn_pi huH J'))))).congr_fun
        (fun p _ ↦ by simp only [Finset.mul_sum, Pi.mul_apply])
        (hΩ_open.measurableSet.prod measurableSet_Ioo)
    have hr3 : IntegrableOn (fun p ↦ ∑ I : Fin n, δlam p I *
        (∑ J' : Fin n, ∑ i : Fin d, ∑ l : Fin d,
          C_const I J' i l * spacePartial l (fun q ↦ BH q J' i) p))
        (Ω ×ˢ Ioo 0 T) volume := integrableOn_finset_sum Finset.univ fun I _ ↦
      (integrableOn_finset_sum Finset.univ fun J' _ ↦
        integrableOn_finset_sum Finset.univ fun i _ ↦
          integrableOn_finset_sum Finset.univ fun l _ ↦ h_int
            ((Iff.mp contDiffOn_pi hδlam I).continuousOn.mul
              ((continuousOn_const (c := C_const I J' i l)).mul
                (continuousOn_spacePartial l hU_open hJ
                  (Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi hBH J') i))))).congr_fun
        (fun p _ ↦ by simp only [Finset.mul_sum, Pi.mul_apply])
        (hΩ_open.measurableSet.prod measurableSet_Ioo)
    have hr4 : IntegrableOn (fun p ↦ ∑ I : Fin n, δlam p I *
        ∑ k : Fin d, spacePartial k (fun q ↦ A_nl (uH q) (BH q) (CH q) I k) p)
        (Ω ×ˢ Ioo 0 T) volume := integrableOn_finset_sum Finset.univ fun I _ ↦
      (integrableOn_finset_sum Finset.univ fun k _ ↦ h_int
        ((Iff.mp contDiffOn_pi hδlam I).continuousOn.mul
          (continuousOn_spacePartial k hU_open hJ (hAnl_cd I k)))).congr_fun
        (fun p _ ↦ by simp only [Finset.mul_sum, Pi.mul_apply])
        (hΩ_open.measurableSet.prod measurableSet_Ioo)
    have hr5 : IntegrableOn (fun p ↦ ∑ I : Fin n, ∑ i : Fin d,
        δγ p I i * spacePartial i (fun q ↦ uH q I) p) (Ω ×ˢ Ioo 0 T) volume :=
      integrableOn_finset_sum _ fun I _ ↦ integrableOn_finset_sum _ fun i _ ↦ h_int
        ((Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi hδγ I) i).continuousOn.mul
          (continuousOn_spacePartial i hU_open hJ (Iff.mp contDiffOn_pi huH I)))
    have hr6 : IntegrableOn (fun p ↦ ∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d,
        δρ p I i j * spacePartial j (fun q ↦ BH q I i) p) (Ω ×ˢ Ioo 0 T) volume :=
      integrableOn_finset_sum _ fun I _ ↦ integrableOn_finset_sum _ fun i _ ↦
        integrableOn_finset_sum _ fun j _ ↦ h_int
          ((Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi
            (Iff.mp contDiffOn_pi hδρ I) i) j).continuousOn.mul
            (continuousOn_spacePartial j hU_open hJ
              (Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi hBH I) i)))
    have hs1 := integral_sub hr1 hr2
    have hs2 := integral_sub (hr1.sub hr2) hr3
    have hs3 := integral_sub ((hr1.sub hr2).sub hr3) hr4
    have hs4 := integral_add (((hr1.sub hr2).sub hr3).sub hr4) hT7
    have hs5 := integral_add hr5 hr6
    have hs6 := integral_add (hr5.add hr6) hT8
    have hs7 := integral_add ((((hr1.sub hr2).sub hr3).sub hr4).add hT7) ((hr5.add hr6).add hT8)
    simp only [Pi.sub_apply, Pi.add_apply] at hs1 hs2 hs3 hs4 hs5 hs6 hs7
    rw [← hs1, ← hs2, ← hs3, ← hs4, ← hs5, ← hs6, ← hs7]
    have he1 : IntegrableOn (fun p ↦ ∑ I : Fin n,
        δlam p I * ibvpEvolutionResidual A_const B_const C_const f_nl A_nl uH BH CH p I)
        (Ω ×ˢ Ioo 0 T) volume :=
      (((((hr1.sub hr2).sub hr3).sub hr4).add hT7)).congr_fun (fun p _ ↦ by
        dsimp only [T7]
        simp only [Pi.sub_apply, Pi.add_apply, ibvpEvolutionResidual_apply, mul_sub, mul_add,
          Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have hC_swap : (∑ I : Fin n, δlam p I * ∑ J' : Fin n, ∑ i : Fin d, ∑ l : Fin d,
              C_const I J' i l * spacePartial l (fun q ↦ BH q J' i) p) =
            ∑ I : Fin n, δlam p I * ∑ J' : Fin n, ∑ k : Fin d, ∑ l : Fin d,
              C_const I J' k l * spacePartial l (fun q ↦ BH q J' k) p := rfl
        rw [hC_swap]; ring) (hΩ_open.measurableSet.prod measurableSet_Ioo)
    have he2 : IntegrableOn (fun p ↦ ∑ I : Fin n, ∑ i : Fin d,
        δγ p I i * ibvpGradResidual uH BH p I i) (Ω ×ˢ Ioo 0 T) volume :=
      integrableOn_finset_sum _ fun I _ ↦ integrableOn_finset_sum _ fun i _ ↦
        (h_int ((Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi hδγ I) i).continuousOn.mul
          ((continuousOn_spacePartial i hU_open hJ (Iff.mp contDiffOn_pi huH I)).sub
            (Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi hBH I) i).continuousOn))).congr_fun
          (fun p _ ↦ by simp only [Pi.mul_apply, Pi.sub_apply, ibvpGradResidual_apply])
          (hΩ_open.measurableSet.prod measurableSet_Ioo)
    have he3 : IntegrableOn (fun p ↦ ∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d,
        δρ p I i j * ibvpHessResidual BH CH p I i j) (Ω ×ˢ Ioo 0 T) volume :=
      integrableOn_finset_sum _ fun I _ ↦ integrableOn_finset_sum _ fun i _ ↦
        integrableOn_finset_sum _ fun j _ ↦
          (h_int ((Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi
            (Iff.mp contDiffOn_pi hδρ I) i) j).continuousOn.mul
            ((continuousOn_spacePartial j hU_open hJ
              (Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi hBH I) i)).sub
              (Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi
                (Iff.mp contDiffOn_pi hCH I) i) j).continuousOn))).congr_fun
            (fun p _ ↦ by simp only [Pi.mul_apply, Pi.sub_apply, ibvpHessResidual_apply])
            (hΩ_open.measurableSet.prod measurableSet_Ioo)
    have hse1 := integral_add he1 he2
    have hse2 := integral_add (he1.add he2) he3
    simp only [Pi.add_apply] at hse1 hse2
    rw [← hse1, ← hse2]
    refine setIntegral_congr_fun (hΩ_open.measurableSet.prod measurableSet_Ioo) fun p _ ↦ ?_
    dsimp only [T7, T8]
    simp only [ibvpEvolutionResidual_apply, ibvpGradResidual_apply, ibvpHessResidual_apply,
      mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  calc
    -((∫ x in Ω, ∑ I : Fin n, δlam (x, T) I * uH (x, T) I) -
        (∫ x in Ω, ∑ I : Fin n, δlam (x, 0) I * uH (x, 0) I) -
        ∫ p in Ω ×ˢ Ioo 0 T, ∑ I : Fin n, δlam p I * timePartial (fun q ↦ uH q I) p) +
      -((∫ t in Ioo 0 T, ∫ y in frontier Ω,
          ∑ I : Fin n, ∑ i : Fin d, δγ (y, t) I i * uH (y, t) I * D.outwardNormal y i
            ∂D.boundaryMeasure) -
        ∫ p in Ω ×ˢ Ioo 0 T,
          ∑ I : Fin n, ∑ i : Fin d, δγ p I i * spacePartial i (fun q ↦ uH q I) p) +
      ((∫ t in Ioo 0 T, ∫ y in frontier Ω,
          ∑ I : Fin n, δlam (y, t) I *
            ∑ k : Fin d, (∑ J' : Fin n, B_const I J' k * uH (y, t) J') * D.outwardNormal y k
              ∂D.boundaryMeasure) -
        ∫ p in Ω ×ˢ Ioo 0 T, ∑ I : Fin n, δlam p I *
          (∑ J' : Fin n, ∑ k : Fin d, B_const I J' k * spacePartial k (fun q ↦ uH q J') p)) +
      -((∫ t in Ioo 0 T, ∫ y in frontier Ω,
          ∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d,
            δρ (y, t) I i j * BH (y, t) I i * D.outwardNormal y j ∂D.boundaryMeasure) -
        ∫ p in Ω ×ˢ Ioo 0 T, ∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d,
          δρ p I i j * spacePartial j (fun q ↦ BH q I i) p) +
      ((∫ t in Ioo 0 T, ∫ y in frontier Ω,
          ∑ I : Fin n, δlam (y, t) I *
            ∑ k : Fin d, (∑ J' : Fin n, ∑ i : Fin d, C_const I J' i k * BH (y, t) J' i) *
              D.outwardNormal y k ∂D.boundaryMeasure) -
        ∫ p in Ω ×ˢ Ioo 0 T, ∑ I : Fin n, δlam p I *
          (∑ J' : Fin n, ∑ i : Fin d, ∑ l : Fin d,
            C_const I J' i l * spacePartial l (fun q ↦ BH q J' i) p)) +
      ((∫ t in Ioo 0 T, ∫ y in frontier Ω,
          ∑ I : Fin n, δlam (y, t) I *
            ∑ k : Fin d, A_nl (uH (y, t)) (BH (y, t)) (CH (y, t)) I k * D.outwardNormal y k
              ∂D.boundaryMeasure) -
        ∫ p in Ω ×ˢ Ioo 0 T, ∑ I : Fin n, δlam p I *
          ∑ k : Fin d, spacePartial k (fun q ↦ A_nl (uH q) (BH q) (CH q) I k) p) +
      (∫ p in Ω ×ˢ Ioo 0 T, T7 p) + (∫ p in Ω ×ˢ Ioo 0 T, T8 p)
    _ = ((∫ x in Ω, ∑ I : Fin n, δlam (x, 0) I * uH (x, 0) I) -
          (∫ x in Ω, ∑ I : Fin n, δlam (x, T) I * uH (x, T) I)) +
        (((∫ t in Ioo 0 T, ∫ y in frontier Ω,
            ∑ I : Fin n, δlam (y, t) I *
              ∑ k : Fin d, (∑ J' : Fin n, B_const I J' k * uH (y, t) J') * D.outwardNormal y k
                ∂D.boundaryMeasure) +
          (∫ t in Ioo 0 T, ∫ y in frontier Ω,
            ∑ I : Fin n, δlam (y, t) I *
              ∑ k : Fin d, (∑ J' : Fin n, ∑ i : Fin d, C_const I J' i k * BH (y, t) J' i) *
                D.outwardNormal y k ∂D.boundaryMeasure) +
          (∫ t in Ioo 0 T, ∫ y in frontier Ω,
            ∑ I : Fin n, δlam (y, t) I *
              ∑ k : Fin d, A_nl (uH (y, t)) (BH (y, t)) (CH (y, t)) I k * D.outwardNormal y k
                ∂D.boundaryMeasure)) -
          (∫ t in Ioo 0 T, ∫ y in frontier Ω,
            ∑ I : Fin n, ∑ i : Fin d, δγ (y, t) I i * uH (y, t) I * D.outwardNormal y i
              ∂D.boundaryMeasure) -
          (∫ t in Ioo 0 T, ∫ y in frontier Ω,
            ∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d,
              δρ (y, t) I i j * BH (y, t) I i * D.outwardNormal y j ∂D.boundaryMeasure)) +
        (((∫ p in Ω ×ˢ Ioo 0 T, ∑ I : Fin n, δlam p I * timePartial (fun q ↦ uH q I) p) -
          (∫ p in Ω ×ˢ Ioo 0 T, ∑ I : Fin n, δlam p I *
            (∑ J' : Fin n, ∑ k : Fin d, B_const I J' k * spacePartial k (fun q ↦ uH q J') p)) -
          (∫ p in Ω ×ˢ Ioo 0 T, ∑ I : Fin n, δlam p I *
            (∑ J' : Fin n, ∑ i : Fin d, ∑ l : Fin d,
              C_const I J' i l * spacePartial l (fun q ↦ BH q J' i) p)) -
          (∫ p in Ω ×ˢ Ioo 0 T, ∑ I : Fin n, δlam p I *
            ∑ k : Fin d, spacePartial k (fun q ↦ A_nl (uH q) (BH q) (CH q) I k) p) +
          ∫ p in Ω ×ˢ Ioo 0 T, T7 p) +
        ((∫ p in Ω ×ˢ Ioo 0 T,
            ∑ I : Fin n, ∑ i : Fin d, δγ p I i * spacePartial i (fun q ↦ uH q I) p) +
          (∫ p in Ω ×ˢ Ioo 0 T, ∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d,
            δρ p I i j * spacePartial j (fun q ↦ BH q I i) p) +
          ∫ p in Ω ×ˢ Ioo 0 T, T8 p)) := by ring
    _ = _ := by rw [hbd_flux, hint_res]; ring

end SpacetimeIBP

end Papers.arxiv_2211_00079

end
