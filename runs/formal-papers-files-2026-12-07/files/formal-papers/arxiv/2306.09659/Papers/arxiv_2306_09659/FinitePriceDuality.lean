module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinyi Guan and Velibor V. Mišić, "Randomized Robust Price Optimization", arXiv:2306.09659 (v2),
https://arxiv.org/abs/2306.09659v2. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Convex.Quasiconvex
public import Papers.arxiv_2306_09659.Defs

import PaperLib.Optimization.Minimax.SionMinimax
import PaperLib.Topology.FixedPoint.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Finite Price Sets, Minimax Duality, and Randomization Characterizations

This module formalizes Section 4.3 (`subsec:benefits_finite`), Sections EC.1.3–EC.1.6, and
Section EC.2.4 of Xinyi Guan and Velibor V. Mišić, "Randomized Robust Price Optimization"
(`arXiv:2306.09659v2`),
establishing the Sion minimax representation of the discrete-price randomized robust optimal value
$Z^*_{\mathrm{RR}}$, the measure-theoretic characterization of randomization-proofness together
with a noncompact counterexample to the unguarded equivalence, the strong duality sufficient
condition and convex-quasiconvex equivalence along with examples showing strong duality is not
necessary in general, the saddle-point sufficiency (`Corollary 2(a)`) and unique worst-case
minimizer characterization (`Corollary 2(b)`), and the Section EC.2.4 non-uniqueness example.

## Main declarations

- `minimaxParamValue`, `minimaxParamValue_def`, `minimaxParamValue_eq_sInf_sup'`,
  `rrpoDiscreteValue_le_minimaxParamValue`, `drpoParamValue_le_minimaxParamValue`: parametric
  minimax upper value $\inf_{u \in U} \max_{p \in P} R(p, u)$ and weak duality
  $Z^*_{\mathrm{DR}} \le Z^*_{\mathrm{RR}} \le \inf_{u \in U} \max_{p \in P} R(p, u)$.
- `rrpoDiscreteValue_eq_iInf_sup_integral_of_bdd`, `rrpoDiscreteValue_eq_iInf_sup_integral`:
  Sion minimax identity
  $Z^*_{\mathrm{RR}} = \inf_{Q \in \mathcal{P}(U)} \max_{p \in P} \int_U R(p, u)\,dQ(u)$ for
  bounded continuous revenue slices and for compact $U$.
- `randomizationProof_finite_Pcal_of_measure_le`, `randomizationProof_finite_Pcal_iff_of_compact`:
  sufficient condition (without compactness) and sharp equivalence (under compact Hausdorff $U$)
  for randomization-proofness via an adversarial probability distribution $Q \in \mathcal{P}(U)$.
- `theorem_finite_Pcal_noncompact_counterexample`, `not_finite_Pcal_iff_of_noncompact`:
  noncompact counterexample and refutation showing that without compactness of $U$, a
  randomization-proof finite-price semi-log instance need not admit $Q \in \mathcal{P}(U)$ with
  $\int_U R(p, u)\,dQ(u) \le Z^*_{\mathrm{DR}}$ for all $p \in P$.
- `randomizationProof_of_strongDuality`, `randomizationProof_iff_strongDuality_of_quasiconvexOn`,
  `randomizationProof_iff_strongDuality_of_convexOn`: strong duality sufficiency and equivalence
  when simplex combinations (or individual slices) are quasiconvex (resp. convex) on convex $U$.
- `strongDuality_counterexample_discrete`, `strongDuality_counterexample_compact_convex`,
  `not_strongDuality_of_randomizationProof_compact_convex`,
  `not_strongDuality_of_randomizationProof_discrete`: witnesses illustrating the v2 discussion that
  strong duality is not necessary for randomization-proofness in general (Corollary 1 converse
  fails), both for discrete linear-demand $U$ and compact convex $U = [0, 1]$.
- `randomizationProof_of_pDR_mem_argmax`: Corollary 2(a) saddle-point sufficiency without
  compactness of $U$ or continuity of $R$.
- `randomizationReceptive_iff_not_mem_argmax_of_unique`: Corollary 2(b) on compact Hausdorff $U$:
  with unique minimizer $u^* \in \arg\min_{u \in U} R(p^*_{\mathrm{DR}}, u)$, the problem is
  randomization-receptive iff $p^*_{\mathrm{DR}} \notin \arg\max_{p \in P} R(p, u^*)$.
- `nonuniqueMinimizerCounterexample`: Section EC.2.4 single-product linear-demand instance with
  $P = \{5, 8, 9\}$ and $U = \{(10, 1), (3, 1/10), (18/5, 1/5)\}$, showing uniqueness of $u^*$
  cannot be dropped.
- `randomizationProof_finite_Pcal_two_product_witness`,
  `randomizationReceptive_unique_minimizer_two_product_witness`: two-product (`I = 2`) linear
  witnesses for `randomizationProof_finite_Pcal_iff_of_compact` and
  `randomizationReceptive_iff_not_mem_argmax_of_unique`.

## Source correspondence

- Section 4.3 (`subsec:benefits_finite`), Section EC.1.3 (`proof_theorem:finite_Pcal`,
  `theorem:finite_Pcal`, `eq:finite_Pcal_intQ_leq_Z_DR`) of `arXiv:2306.09659v2`:
  `rrpoDiscreteValue_eq_iInf_sup_integral_of_bdd`, `rrpoDiscreteValue_eq_iInf_sup_integral`,
  `randomizationProof_finite_Pcal_of_measure_le`, `randomizationProof_finite_Pcal_iff_of_compact`,
  `theorem_finite_Pcal_noncompact_counterexample`.
- Section 4.3, Section EC.1.4 (`corollary:finite_Pcal_strong_duality`, `eq:strong_duality`), and
  Section EC.1.6 (`proposition:equivalence_SD_randproof_finitePcal`) of `arXiv:2306.09659v2`:
  `minimaxParamValue`, `randomizationProof_of_strongDuality`,
  `randomizationProof_iff_strongDuality_of_quasiconvexOn`,
  `randomizationProof_iff_strongDuality_of_convexOn`, `strongDuality_counterexample_discrete`,
  `strongDuality_counterexample_compact_convex`.
- Section 4.3, Section EC.1.5 (`corollary:finite_Pcal_pDR`), and Section EC.2.4
  (`counterexample_corollary:finite_Pcal_pDR`, `example:finitePcal_uniqueness_ustar`):
  `randomizationProof_of_pDR_mem_argmax`, `randomizationReceptive_iff_not_mem_argmax_of_unique`,
  and `nonuniqueMinimizerCounterexample`.

## Formalization notes

1. **`theorem:finite_Pcal` (Section 4.3 / EC.1.3, `arXiv:2306.09659v2`, lines 471–477,
   1461–1489)**: the stated equivalence omits compactness of $U$ (and continuity/lower-boundedness
   of $R$); attaining the infimum requires weak compactness of $\mathcal{P}(U)$. Without
   compactness, attainment can fail (`theorem_finite_Pcal_noncompact_counterexample`), while under
   compact Hausdorff $U$, Prokhorov gives `randomizationProof_finite_Pcal_iff_of_compact`.
2. **`corollary:finite_Pcal_strong_duality` (v2 lines 514–520, 1491–1504)**: `arXiv:2306.09659v2`
   states the sufficient condition (`randomizationProof_of_strongDuality`). Consistent with the
   paper's discussion (lines 533–536, 2033, 2074–2082), the converse fails in general
   (`strongDuality_counterexample_discrete`, `strongDuality_counterexample_compact_convex`) unless
   simplex mixtures are quasiconvex on convex $U$
   (`randomizationProof_iff_strongDuality_of_quasiconvexOn`,
   `randomizationProof_iff_strongDuality_of_convexOn`).
3. **`corollary:finite_Pcal_pDR` part (a) (v2 lines 522–529, 1512–1516)**:
   `randomizationProof_of_pDR_mem_argmax` holds without compactness of $U$ or continuity of $R$,
   requiring only `∀ p ∈ P, BddBelow ((fun u ↦ R p u) '' U)` to avoid `sInf` totalization to `0`.
-/

@[expose] public section

namespace Papers.arxiv_2306_09659

open MeasureTheory Set Topology
open scoped BoundedContinuousFunction NNReal ENNReal

/-! ### Private finite-simplex and measure helpers -/

section Helpers

private abbrev simplexCoe {E : Type*} (P : Finset E) : Set (P → ℝ) :=
  {π : P → ℝ | (∀ p : P, 0 ≤ π p) ∧ ∑ p : P, π p = 1}

private lemma sum_coe_eq_sum {E : Type*} (P : Finset E) (f : E → ℝ) :
    (∑ p : P, f p.1) = ∑ p ∈ P, f p :=
  Finset.sum_coe_sort P f

private lemma simplexVertex_mem {E : Type*} [DecidableEq E] {P : Finset E} {p : E} (hp : p ∈ P) :
    (fun q : P ↦ if q.1 = p then (1 : ℝ) else 0) ∈ simplexCoe P := by
  refine ⟨fun q ↦ by by_cases h : q.1 = p <;> simp [h], ?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨p, hp⟩ : P))]
  simp only [↓reduceIte]
  rw [Finset.sum_eq_zero fun q hq ↦ by
    have hne : q.1 ≠ p := fun heq ↦ (Finset.ne_of_mem_erase hq) (Subtype.ext heq)
    simp [hne], add_zero]

private lemma sum_simplexVertex_mul {E : Type*} [DecidableEq E] {P : Finset E} {p : E}
    (hp : p ∈ P) (w : P → ℝ) :
    (∑ q : P, (if q.1 = p then (1 : ℝ) else 0) * w q) = w ⟨p, hp⟩ := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨p, hp⟩ : P))]
  simp only [↓reduceIte, one_mul]
  rw [Finset.sum_eq_zero fun q hq ↦ by
    have hne : q.1 ≠ p := fun heq ↦ (Finset.ne_of_mem_erase hq) (Subtype.ext heq)
    simp [hne], add_zero]

private lemma sSup_simplexCoe_linear_eq_sup' {E : Type*} {P : Finset E} (hP : P.Nonempty)
    (w : E → ℝ) :
    sSup ((fun π : P → ℝ ↦ ∑ p : P, π p * w p.1) '' simplexCoe P) = P.sup' hP w := by
  classical
  have hne : (simplexCoe P).Nonempty := ⟨_, simplexVertex_mem hP.choose_spec⟩
  have hle_sup : ∀ π ∈ simplexCoe P, ∑ p : P, π p * w p.1 ≤ P.sup' hP w := fun π hπ ↦ by
    calc
      ∑ p : P, π p * w p.1 ≤ ∑ p : P, π p * P.sup' hP w :=
        Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (Finset.le_sup' w p.2) (hπ.1 p)
      _ = (∑ p : P, π p) * P.sup' hP w := (Finset.sum_mul Finset.univ π _).symm
      _ = P.sup' hP w := by rw [hπ.2, one_mul]
  refine le_antisymm (csSup_le (hne.image _) fun _ ⟨π, hπ, h⟩ ↦ h ▸ hle_sup π hπ) ?_
  refine Finset.sup'_le hP w fun p hp ↦ ?_
  rw [← sum_simplexVertex_mul hp (fun q : P ↦ w q.1)]
  exact le_csSup ⟨P.sup' hP w, fun _ ⟨π, hπ, h⟩ ↦ h ▸ hle_sup π hπ⟩ ⟨_, simplexVertex_mem hp, rfl⟩

private lemma isCompact_simplexCoe {E : Type*} (P : Finset E) : IsCompact (simplexCoe P) := by
  have hsub : simplexCoe P ⊆ Set.pi Set.univ (fun _ : P ↦ Set.Icc (0 : ℝ) 1) := fun π hπ p _ ↦
    ⟨hπ.1 p, by linarith [hπ.2, Finset.single_le_sum (fun q _ ↦ hπ.1 q) (Finset.mem_univ p)]⟩
  have hclosed_nonneg : IsClosed {π : P → ℝ | ∀ p : P, 0 ≤ π p} := by
    rw [show {π : P → ℝ | ∀ p : P, 0 ≤ π p} = ⋂ p : P, {π : P → ℝ | 0 ≤ π p} by ext; simp]
    exact isClosed_iInter fun p ↦ isClosed_le continuous_const (continuous_apply p)
  have hclosed_sum : IsClosed {π : P → ℝ | ∑ p : P, π p = 1} :=
    isClosed_eq (continuous_finsetSum Finset.univ fun p _ ↦ continuous_apply p) continuous_const
  exact (isCompact_univ_pi fun _ : P ↦ isCompact_Icc).of_isClosed_subset
    (hclosed_nonneg.inter hclosed_sum) hsub

private lemma convex_simplexCoe {E : Type*} (P : Finset E) : Convex ℝ (simplexCoe P) := by
  intro π₁ hπ₁ π₂ hπ₂ a b ha hb hab
  refine ⟨fun p ↦ add_nonneg (mul_nonneg ha (hπ₁.1 p)) (mul_nonneg hb (hπ₂.1 p)), ?_⟩
  change ∑ p : P, (a * π₁ p + b * π₂ p) = 1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hπ₁.2, hπ₂.2, mul_one, mul_one,
    hab]

private lemma concaveOn_simplexCoe_linear {E : Type*} (P : Finset E) (w : P → ℝ) :
    ConcaveOn ℝ (simplexCoe P) (fun π : P → ℝ ↦ ∑ p : P, π p * w p) := by
  refine ⟨convex_simplexCoe P, fun π₁ _ π₂ _ a b _ _ _ ↦ le_of_eq ?_⟩
  dsimp only [smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma rrpoDiscreteValue_eq_sSup_simplexCoe {E Θ : Type*} (P : Finset E) (U : Set Θ)
    (R : E → Θ → ℝ) (g : (P → ℝ) → ℝ)
    (hg : ∀ π ∈ simplexCoe P, g π = sInf ((fun u ↦ ∑ p : P, R p.1 u * π p) '' U)) :
    rrpoDiscreteValue P U R = sSup (g '' simplexCoe P) := by
  classical
  rw [rrpoDiscreteValue_def]
  congr 1; ext y; simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨π, hπ, rfl⟩
    let π' : P → ℝ := fun p ↦ π p.1
    have hπ' : π' ∈ simplexCoe P := ⟨fun p ↦ hπ.1 p.1 p.2, (sum_coe_eq_sum P π).trans hπ.2⟩
    refine ⟨π', hπ', (hg π' hπ').trans ?_⟩
    congr 1; ext r; simp only [Set.mem_image]
    exact exists_congr fun u ↦ and_congr_right fun _ ↦
      by rw [sum_coe_eq_sum P (fun p ↦ R p u * π p)]
  · rintro ⟨π', hπ', rfl⟩
    let π : E → ℝ := fun p ↦ if hp : p ∈ P then π' ⟨p, hp⟩ else 0
    have hπ : P.IsSimplexWeightOn π :=
      ⟨fun p hp ↦ by simp [π, hp, hπ'.1 ⟨p, hp⟩],
        (sum_coe_eq_sum P π).symm.trans
          ((Finset.sum_congr rfl fun p _ ↦ by simp [π, p.2]).trans hπ'.2)⟩
    refine ⟨π, hπ, ?_⟩
    rw [hg π' hπ']; congr 1; ext r; simp only [Set.mem_image]
    refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
    have heq : (∑ p ∈ P, R p u * π p) = ∑ p : P, R p.1 u * π' p := by
      rw [← sum_coe_eq_sum P (fun p ↦ R p u * π p)]
      exact Finset.sum_congr rfl fun p _ ↦ by simp [π, p.2]
    rw [heq]

private lemma bddBelow_simplexCoe_sum {E Θ : Type*} {P : Finset E} {U : Set Θ} {R : E → Θ → ℝ}
    (hbdd : ∀ p ∈ P, BddBelow ((fun u ↦ R p u) '' U)) {π : P → ℝ} (hπ : π ∈ simplexCoe P) :
    BddBelow ((fun u ↦ ∑ p : P, R p.1 u * π p) '' U) := by
  have hlow : ∀ p : P, ∃ m, ∀ u ∈ U, m ≤ R p.1 u := fun p ↦ by
    obtain ⟨m, hm⟩ := hbdd p.1 p.2; exact ⟨m, fun u hu ↦ hm ⟨u, hu, rfl⟩⟩
  choose m hm using hlow
  exact ⟨∑ p : P, m p * π p, fun _ ⟨u, hu, h⟩ ↦ h ▸
    Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_right (hm p u hu) (hπ.1 p)⟩

private lemma bddBelow_simplexSum {E Θ : Type*} {P : Finset E} {U : Set Θ} {R : E → Θ → ℝ}
    (hbdd : ∀ p ∈ P, BddBelow ((fun u ↦ R p u) '' U)) {π : E → ℝ} (hπ : P.IsSimplexWeightOn π) :
    BddBelow ((fun u ↦ ∑ p ∈ P, R p u * π p) '' U) := by
  have h := bddBelow_simplexCoe_sum hbdd (π := fun p : P ↦ π p.1)
    ⟨fun p ↦ hπ.1 p.1 p.2, (sum_coe_eq_sum P π).trans hπ.2⟩
  refine ⟨h.choose, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact h.choose_spec ⟨u, hu, sum_coe_eq_sum P (fun p ↦ R p u * π p)⟩

private lemma exists_simplexWeightOn_of_nonempty {E : Type*} {P : Finset E} (hP : P.Nonempty) :
    ∃ π₀ : E → ℝ, P.IsSimplexWeightOn π₀ := by
  classical
  obtain ⟨p₀, hp₀⟩ := hP
  exact ⟨fun q ↦ if q = p₀ then 1 else 0,
    fun q _ ↦ by by_cases h : q = p₀ <;> simp [h], by simp [hp₀]⟩

private lemma convex_range_toWeakDualBCF {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] :
    Convex ℝ (Set.range (ProbabilityMeasure.toWeakDualBCF (Ω := Ω))) := by
  rw [← Set.image_univ]
  refine convex_image_toWeakDualBCF_of_convex_toMeasure ?_
  rintro _ ⟨μ₁, -, rfl⟩ _ ⟨μ₂, -, rfl⟩ a b _ _ hab
  have hprob : IsProbabilityMeasure (a • (μ₁ : Measure Ω) + b • (μ₂ : Measure Ω)) := ⟨by
    simp only [add_apply, Measure.coe_nnreal_smul_apply, measure_univ, mul_one,
      ← ENNReal.coe_add, hab, ENNReal.coe_one]⟩
  exact ⟨⟨a • (μ₁ : Measure Ω) + b • (μ₂ : Measure Ω), hprob⟩, Set.mem_univ _, rfl⟩

private lemma bdd_norm_of_bddAbove_bddBelow {α : Type*} {s : Set α} {f : α → ℝ}
    (hAbove : BddAbove (f '' s)) (hBelow : BddBelow (f '' s)) :
    ∃ C : ℝ, ∀ x ∈ s, ‖f x‖ ≤ C := by
  obtain ⟨M, hM⟩ := hAbove
  obtain ⟨m, hm⟩ := hBelow
  refine ⟨max |M| |m|, fun x hx ↦ ?_⟩
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [hm ⟨x, hx, rfl⟩, neg_le_neg (le_max_right |M| |m|), neg_abs_le m],
    (hM ⟨x, hx, rfl⟩).trans ((le_abs_self M).trans (le_max_left _ _))⟩

private lemma integral_diracProb_eq_of_continuous {Θ : Type*} [TopologicalSpace Θ]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ] {U : Set Θ} {g : Θ → ℝ}
    (hg : ContinuousOn g U) (u : U) :
    ∫ v : U, g v.1 ∂(diracProb u : Measure U) = g u.1 := by
  rw [diracProb_def, ProbabilityMeasure.coe_mk]
  exact integral_dirac' (fun v : U ↦ g v.1) u hg.domRestrict.stronglyMeasurable

private lemma const_mul_measureReal_le_setIntegral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {s : Set Ω} (hs : MeasurableSet s)
    {f : Ω → ℝ} (hf : Integrable f μ) {c : ℝ} (hc : ∀ x ∈ s, c ≤ f x) :
    c * μ.real s ≤ ∫ x in s, f x ∂μ := by
  calc
    c * μ.real s = ∫ _ in s, c ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ x in s, f x ∂μ :=
          setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hf.integrableOn hs hc

private lemma sInf_pair_triple_eq {α : Type*} {a b c : α} {f : α → ℝ} {m : ℝ}
    (hm : f a = m ∨ f b = m ∨ f c = m) (ha : m ≤ f a) (hb : m ≤ f b) (hc : m ≤ f c) :
    sInf (f '' ({a, b, c} : Set α)) = m := by
  have hfin : ({a, b, c} : Set α).Finite := (Set.finite_singleton c).insert b |>.insert a
  have hmem : ∃ x ∈ ({a, b, c} : Set α), f x = m := by
    rcases hm with h | h | h
    · exact ⟨a, by simp, h⟩
    · exact ⟨b, by simp, h⟩
    · exact ⟨c, by simp, h⟩
  obtain ⟨x₀, hx₀, hfx₀⟩ := hmem
  refine le_antisymm (csInf_le (hfin.image f).bddBelow ⟨x₀, hx₀, hfx₀⟩)
    (le_csInf ⟨f a, a, by simp, rfl⟩ ?_)
  rintro _ ⟨x, hx, rfl⟩; rcases hx with rfl | rfl | rfl <;> assumption

private lemma sup'_triple_eq {α : Type*} [DecidableEq α] {a b c : α} {P : Finset α}
    (hP : P.Nonempty) (hP_eq : P = {a, b, c}) {f : α → ℝ} {M : ℝ}
    (hM : f a = M ∨ f b = M ∨ f c = M) (ha : f a ≤ M) (hb : f b ≤ M) (hc : f c ≤ M) :
    P.sup' hP f = M := by
  have hmem : ∃ x ∈ P, f x = M := by
    subst hP_eq; rcases hM with h | h | h
    · exact ⟨a, by simp, h⟩
    · exact ⟨b, by simp, h⟩
    · exact ⟨c, by simp, h⟩
  obtain ⟨x₀, hx₀, hfx₀⟩ := hmem
  refine le_antisymm (Finset.sup'_le hP f fun x hx ↦ ?_) (hfx₀ ▸ Finset.le_sup' f hx₀)
  subst hP_eq; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> assumption

private lemma sSup_image_finset_eq_sup' {E : Type*} {P : Finset E} (hP : P.Nonempty)
    (f : E → ℝ) :
    sSup (f '' (P : Set E)) = P.sup' hP f :=
  le_antisymm
    (csSup_le ((Finset.coe_nonempty.mpr hP).image f) fun _ ⟨_, hp, h⟩ ↦ h ▸ Finset.le_sup' f hp)
    (Finset.sup'_le hP f fun p hp ↦ le_csSup (P.finite_toSet.image f).bddAbove ⟨p, hp, rfl⟩)

private lemma sSup_triple_finset_eq {α : Type*} [DecidableEq α] {a b c : α} {P : Finset α}
    (hP : P.Nonempty) (hP_eq : P = {a, b, c}) {f : α → ℝ} {M : ℝ}
    (hM : f a = M ∨ f b = M ∨ f c = M) (ha : f a ≤ M) (hb : f b ≤ M) (hc : f c ≤ M) :
    sSup (f '' (P : Set α)) = M :=
  (sSup_image_finset_eq_sup' hP f).trans (sup'_triple_eq hP hP_eq hM ha hb hc)

private lemma sum_triple {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : α → ℝ) :
    (∑ x ∈ ({a, b, c} : Finset α), f x) = f a + f b + f c := by
  have ha_nmem : a ∉ ({b, c} : Finset α) := by simp [hab, hac]
  have hb_nmem : b ∉ ({c} : Finset α) := by simp [hbc]
  rw [Finset.sum_insert ha_nmem, Finset.sum_insert hb_nmem, Finset.sum_singleton, add_assoc]

end Helpers

/-! ### Minimax parametric value and weak duality bounds -/

section MinimaxParamValue

/-- The minimax upper value $\inf_{u \in U} \sup_{p \in P} R(p, u)$ for a finite price set `P` and
parameter uncertainty set `U`. -/
noncomputable def minimaxParamValue {E Θ : Type*} (P : Finset E) (U : Set Θ)
    (R : E → Θ → ℝ) : ℝ :=
  sInf ((fun u ↦ sSup ((fun p ↦ R p u) '' (P : Set E))) '' U)

/-- Definitional expansion of `minimaxParamValue`. -/
lemma minimaxParamValue_def {E Θ : Type*} (P : Finset E) (U : Set Θ) (R : E → Θ → ℝ) :
    minimaxParamValue P U R = sInf ((fun u ↦ sSup ((fun p ↦ R p u) '' (P : Set E))) '' U) :=
  rfl

/-- On a nonempty finite price set `P`, `minimaxParamValue P U R` equals
$\inf_{u \in U} \max_{p \in P} R(p, u)$ written with `Finset.sup'`. -/
theorem minimaxParamValue_eq_sInf_sup' {E Θ : Type*} {P : Finset E} (hP : P.Nonempty)
    (U : Set Θ) (R : E → Θ → ℝ) :
    minimaxParamValue P U R = sInf ((fun u ↦ P.sup' hP (fun p ↦ R p u)) '' U) := by
  rw [minimaxParamValue_def]
  congr 1; ext y; simp only [Set.mem_image, sSup_image_finset_eq_sup' hP]

/-- Weak duality inequality: for any nonempty finite price set `P` and nonempty uncertainty set `U`
with every slice `R p` bounded below on `U`, the discrete randomized robust optimal value never
exceeds `minimaxParamValue P U R`. -/
theorem rrpoDiscreteValue_le_minimaxParamValue {E Θ : Type*} {P : Finset E} {U : Set Θ}
    {R : E → Θ → ℝ} (hP : P.Nonempty) (hU : U.Nonempty)
    (hbdd : ∀ p ∈ P, BddBelow ((fun u ↦ R p u) '' U)) :
    rrpoDiscreteValue P U R ≤ minimaxParamValue P U R := by
  rw [rrpoDiscreteValue_def, minimaxParamValue_eq_sInf_sup' hP]
  obtain ⟨π₀, hπ₀⟩ := exists_simplexWeightOn_of_nonempty hP
  refine csSup_le ⟨_, π₀, hπ₀, rfl⟩ fun _ ⟨π, hπ, h⟩ ↦ h ▸ le_csInf (hU.image _) ?_
  rintro _ ⟨u, hu, rfl⟩
  refine (csInf_le (bddBelow_simplexSum hbdd hπ) ⟨u, hu, rfl⟩).trans ?_
  calc
    ∑ p ∈ P, R p u * π p
      ≤ ∑ p ∈ P, P.sup' hP (fun q ↦ R q u) * π p :=
        Finset.sum_le_sum fun p hp ↦
          mul_le_mul_of_nonneg_right (Finset.le_sup' (fun q ↦ R q u) hp) (hπ.1 p hp)
    _ = P.sup' hP (fun q ↦ R q u) * ∑ p ∈ P, π p := (Finset.mul_sum P π _).symm
    _ = P.sup' hP (fun q ↦ R q u) := by rw [hπ.2, mul_one]

/-- Weak duality inequality: $Z^*_{\mathrm{DR}} \le \inf_{u \in U} \max_{p \in P} R(p, u)$ on any
nonempty finite price set `P` and nonempty uncertainty set `U` with slices bounded below on `U`. -/
theorem drpoParamValue_le_minimaxParamValue {E Θ : Type*} {P : Finset E} {U : Set Θ}
    {R : E → Θ → ℝ} (hP : P.Nonempty) (hU : U.Nonempty)
    (hbdd : ∀ p ∈ P, BddBelow ((fun u ↦ R p u) '' U)) :
    drpoParamValue (P : Set E) U R ≤ minimaxParamValue P U R :=
  (drpoParamValue_le_rrpoDiscreteValue hP U R).trans
    (rrpoDiscreteValue_le_minimaxParamValue hP hU hbdd)

end MinimaxParamValue

/-! ### Sion minimax duality for finite price sets -/

section MinimaxDuality

/-- **Sion minimax representation of discrete RRPO (bounded continuous slices)**: let `P` be a
nonempty finite price set, `U` a nonempty parameter uncertainty set, and `R : E → Θ → ℝ` a revenue
function whose slices `R p` are continuous and bounded on `U` for every `p ∈ P`. Then
$$Z^*_{\mathrm{RR}} = \inf_{Q \in \mathcal{P}(U)} \max_{p \in P} \int_U R(p, u)\,dQ(u).$$ -/
theorem rrpoDiscreteValue_eq_iInf_sup_integral_of_bdd {E Θ : Type*}
    [TopologicalSpace Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    {P : Finset E} {U : Set Θ} {R : E → Θ → ℝ}
    (hP : P.Nonempty) (hU : U.Nonempty)
    (hcont : ∀ p ∈ P, ContinuousOn (R p) U)
    (hbddAbove : ∀ p ∈ P, BddAbove ((fun u ↦ R p u) '' U))
    (hbddBelow : ∀ p ∈ P, BddBelow ((fun u ↦ R p u) '' U)) :
    rrpoDiscreteValue P U R =
      sInf ((fun Q : ProbabilityMeasure U ↦
        P.sup' hP (fun p ↦ ∫ u : U, R p u.1 ∂(Q : Measure U))) '' Set.univ) := by
  classical
  have hbcf_ex : ∀ p : P, ∃ f : U →ᵇ ℝ, ∀ u : U, f u = R p.1 u.1 := fun p ↦ by
    obtain ⟨C, hC⟩ := bdd_norm_of_bddAbove_bddBelow (hbddAbove p.1 p.2) (hbddBelow p.1 p.2)
    exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun u : U ↦ R p.1 u.1)
      (hcont p.1 p.2).domRestrict C (fun u ↦ hC u.1 u.2), fun _ ↦ rfl⟩
  choose g hg using hbcf_ex
  let X : Set (WeakDual ℝ (U →ᵇ ℝ)) := Set.range (ProbabilityMeasure.toWeakDualBCF (Ω := U))
  let Y : Set (P → ℝ) := simplexCoe P
  let L : WeakDual ℝ (U →ᵇ ℝ) → (P → ℝ) → ℝ := fun φ π ↦ ∑ p : P, π p * φ (g p)
  have hX_ne : X.Nonempty := ⟨(diracProb ⟨hU.choose, hU.choose_spec⟩).toWeakDualBCF, _, rfl⟩
  have hY_ne : Y.Nonempty := ⟨_, simplexVertex_mem hP.choose_spec⟩
  have hInt_term : ∀ (Q : ProbabilityMeasure U) (π : P → ℝ) (p : P),
      Integrable (fun u : U ↦ R p.1 u.1 * π p) (Q : Measure U) := fun Q π p ↦ by
    have heq : (fun u : U ↦ R p.1 u.1 * π p) = fun u : U ↦ g p u * π p := by ext u; rw [hg p u]
    exact heq ▸ (BoundedContinuousFunction.integrable (Q : Measure U) (g p)).mul_const (π p)
  have hL_eval : ∀ (Q : ProbabilityMeasure U) (π : P → ℝ),
      L Q.toWeakDualBCF π = ∫ u : U, (∑ p : P, R p.1 u.1 * π p) ∂(Q : Measure U) := fun Q π ↦ by
    rw [integral_finsetSum Finset.univ fun p _ ↦ hInt_term Q π p]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [ProbabilityMeasure.toWeakDualBCF_apply, integral_mul_const, mul_comm]
    exact congrArg (· * π p) (integral_congr_ae (Filter.Eventually.of_forall fun u ↦ hg p u))
  have hQ_ge : ∀ π ∈ Y, ∀ Q : ProbabilityMeasure U,
      sInf ((fun u ↦ ∑ p : P, R p.1 u * π p) '' U) ≤ L Q.toWeakDualBCF π := fun π hπ Q ↦ by
    rw [hL_eval Q π]
    have hInt := integrable_finsetSum Finset.univ fun p _ ↦ hInt_term Q π p
    calc
      sInf ((fun v ↦ ∑ p : P, R p.1 v * π p) '' U)
        = ∫ _ : U, sInf ((fun v ↦ ∑ p : P, R p.1 v * π p) '' U) ∂(Q : Measure U) := by
            rw [integral_const, probReal_univ, one_smul]
      _ ≤ ∫ u : U, (∑ p : P, R p.1 u.1 * π p) ∂(Q : Measure U) :=
            integral_mono (integrable_const _) hInt fun u ↦
              csInf_le (bddBelow_simplexCoe_sum hbddBelow hπ) ⟨u.1, u.2, rfl⟩
  have hbdd_below_L : ∀ π ∈ Y, BddBelow ((fun φ ↦ L φ π) '' X) := fun π hπ ↦
    ⟨sInf ((fun u ↦ ∑ p : P, R p.1 u * π p) '' U),
      by rintro _ ⟨_, ⟨Q, rfl⟩, rfl⟩; exact hQ_ge π hπ Q⟩
  have hL_inf_eq : ∀ π ∈ Y,
      sInf ((fun φ ↦ L φ π) '' X) = sInf ((fun u ↦ ∑ p : P, R p.1 u * π p) '' U) := fun π hπ ↦ by
    refine le_antisymm ?_ (le_csInf (hX_ne.image _) fun _ ⟨_, ⟨Q, rfl⟩, h⟩ ↦ h ▸ hQ_ge π hπ Q)
    refine le_csInf (hU.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hcont_sum : ContinuousOn (fun v ↦ ∑ p : P, R p.1 v * π p) U :=
      continuousOn_finsetSum Finset.univ fun p _ ↦ (hcont p.1 p.2).mul continuousOn_const
    have hdirac : L (diracProb ⟨u, hu⟩).toWeakDualBCF π = ∑ p : P, R p.1 u * π p := by
      rw [hL_eval (diracProb ⟨u, hu⟩) π, integral_diracProb_eq_of_continuous hcont_sum ⟨u, hu⟩]
    exact (csInf_le (hbdd_below_L π hπ) ⟨_, ⟨diracProb ⟨u, hu⟩, rfl⟩, rfl⟩).trans_eq hdirac
  have hconv_x : ∀ π ∈ Y, ConvexOn ℝ X (fun φ ↦ L φ π) := fun π _ ↦ by
    refine ⟨convex_range_toWeakDualBCF, fun φ₁ _ φ₂ _ a b _ _ _ ↦ le_of_eq ?_⟩
    dsimp only [L, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    change π p * (a * φ₁ (g p) + b * φ₂ (g p)) = a * (π p * φ₁ (g p)) + b * (π p * φ₂ (g p))
    ring
  have hsion := Optimization.maximinValue_eq_minimaxValue_of_convexOn_concaveOn
    hX_ne hY_ne (isCompact_simplexCoe P) hbdd_below_L
    (fun π _ ↦ (continuous_finsetSum Finset.univ fun p _ ↦
      continuous_const.mul (WeakDual.eval_continuous (g p))).continuousOn)
    hconv_x
    (fun φ _ ↦ (continuous_finsetSum Finset.univ fun p _ ↦
      (continuous_apply p).mul continuous_const).continuousOn)
    (fun φ _ ↦ concaveOn_simplexCoe_linear P fun p ↦ φ (g p))
  have hrhs : GameTheory.minimaxValue X Y L =
      sInf ((fun Q : ProbabilityMeasure U ↦
        P.sup' hP (fun p ↦ ∫ u : U, R p u.1 ∂(Q : Measure U))) '' Set.univ) := by
    rw [GameTheory.minimaxValue_def]
    have hsup_Q : ∀ Q : ProbabilityMeasure U,
        sSup ((fun π ↦ L Q.toWeakDualBCF π) '' Y) =
          P.sup' hP (fun p ↦ ∫ u : U, R p u.1 ∂(Q : Measure U)) := fun Q ↦ by
      have hfn : (fun π : P → ℝ ↦ L Q.toWeakDualBCF π) =
          fun π : P → ℝ ↦ ∑ p : P, π p * ∫ u : U, R p.1 u.1 ∂(Q : Measure U) := by
        ext π
        exact Finset.sum_congr rfl fun p _ ↦ congrArg (π p * ·)
          (integral_congr_ae (Filter.Eventually.of_forall fun u ↦ hg p u))
      rw [hfn]
      exact sSup_simplexCoe_linear_eq_sup' hP (fun p ↦ ∫ u : U, R p u.1 ∂(Q : Measure U))
    congr 1; ext y; simp only [Set.mem_image, Set.mem_univ, true_and]
    exact ⟨fun ⟨_, ⟨Q, hQ⟩, hy⟩ ↦ ⟨Q, (hsup_Q Q).symm.trans (hQ ▸ hy)⟩,
      fun ⟨Q, hy⟩ ↦ ⟨Q.toWeakDualBCF, ⟨Q, rfl⟩, (hsup_Q Q).trans hy⟩⟩
  exact (rrpoDiscreteValue_eq_sSup_simplexCoe P U R _ hL_inf_eq).trans (hsion.trans hrhs)

/-- **Sion minimax representation of discrete RRPO (compact uncertainty set)**: on a nonempty
finite price set `P` and nonempty compact uncertainty set `U`, if `R p` is continuous on `U` for
every `p ∈ P`, then
$$Z^*_{\mathrm{RR}} = \inf_{Q \in \mathcal{P}(U)} \max_{p \in P} \int_U R(p, u)\,dQ(u).$$ -/
theorem rrpoDiscreteValue_eq_iInf_sup_integral {E Θ : Type*}
    [TopologicalSpace Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    {P : Finset E} {U : Set Θ} {R : E → Θ → ℝ}
    (hP : P.Nonempty) (hU : U.Nonempty) (hU_comp : IsCompact U)
    (hcont : ∀ p ∈ P, ContinuousOn (R p) U) :
    rrpoDiscreteValue P U R =
      sInf ((fun Q : ProbabilityMeasure U ↦
        P.sup' hP (fun p ↦ ∫ u : U, R p u.1 ∂(Q : Measure U))) '' Set.univ) :=
  rrpoDiscreteValue_eq_iInf_sup_integral_of_bdd hP hU hcont
    (fun p hp ↦ (hU_comp.image_of_continuousOn (hcont p hp)).bddAbove)
    (fun p hp ↦ (hU_comp.image_of_continuousOn (hcont p hp)).bddBelow)

end MinimaxDuality

/-! ### Finite-price randomization-proofness and noncompact counterexample -/

section FinitePcalCharacterization

/-- **Sufficient measure-theoretic condition for randomization-proofness**: on a nonempty finite
price set `P` and uncertainty set `U`, if there exists a probability measure `Q` on `U` with every
slice `R p` bounded below on `U`, integrable under `Q`, and satisfying
$\int_U R(p, u)\,dQ(u) \le Z^*_{\mathrm{DR}}$ for all `p ∈ P`, then the problem is
randomization-proof. -/
theorem randomizationProof_finite_Pcal_of_measure_le {E Θ : Type*} [MeasurableSpace Θ]
    {P : Finset E} {U : Set Θ} {R : E → Θ → ℝ}
    (hP : P.Nonempty)
    (hbdd : ∀ p ∈ P, BddBelow ((fun u ↦ R p u) '' U))
    {Q : ProbabilityMeasure U}
    (hInt : ∀ p ∈ P, Integrable (fun u : U ↦ R p u.1) (Q : Measure U))
    (hQ : ∀ p ∈ P, (∫ u : U, R p u.1 ∂(Q : Measure U)) ≤ drpoParamValue (P : Set E) U R) :
    IsRandomizationProof (drpoParamValue (P : Set E) U R) (rrpoDiscreteValue P U R) := by
  rw [isRandomizationProof_iff]
  refine le_antisymm ?_ (drpoParamValue_le_rrpoDiscreteValue hP U R)
  rw [rrpoDiscreteValue_def]
  obtain ⟨π₀, hπ₀⟩ := exists_simplexWeightOn_of_nonempty hP
  refine csSup_le ⟨_, π₀, hπ₀, rfl⟩ ?_
  rintro _ ⟨π, hπ, rfl⟩
  have hInt_sum : Integrable (fun u : U ↦ ∑ p ∈ P, R p u.1 * π p) (Q : Measure U) :=
    integrable_finsetSum P fun p hp ↦ (hInt p hp).mul_const (π p)
  have hle_int : sInf ((fun u ↦ ∑ p ∈ P, R p u * π p) '' U) ≤
      ∫ u : U, (∑ p ∈ P, R p u.1 * π p) ∂(Q : Measure U) := by
    calc
      sInf ((fun u ↦ ∑ p ∈ P, R p u * π p) '' U)
        = ∫ _ : U, sInf ((fun u ↦ ∑ p ∈ P, R p u * π p) '' U) ∂(Q : Measure U) := by
            rw [integral_const, probReal_univ, one_smul]
      _ ≤ ∫ u : U, (∑ p ∈ P, R p u.1 * π p) ∂(Q : Measure U) :=
            integral_mono (integrable_const _) hInt_sum fun u ↦
              csInf_le (bddBelow_simplexSum hbdd hπ) ⟨u.1, u.2, rfl⟩
  have hint_eq : ∫ u : U, (∑ p ∈ P, R p u.1 * π p) ∂(Q : Measure U) =
      ∑ p ∈ P, (∫ u : U, R p u.1 ∂(Q : Measure U)) * π p := by
    rw [integral_finsetSum P fun p hp ↦ (hInt p hp).mul_const (π p)]
    exact Finset.sum_congr rfl fun p _ ↦ integral_mul_const _ _
  calc
    sInf ((fun u ↦ ∑ p ∈ P, R p u * π p) '' U)
      ≤ ∑ p ∈ P, (∫ u : U, R p u.1 ∂(Q : Measure U)) * π p := hle_int.trans_eq hint_eq
    _ ≤ ∑ p ∈ P, drpoParamValue (P : Set E) U R * π p :=
          Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_right (hQ p hp) (hπ.1 p hp)
    _ = drpoParamValue (P : Set E) U R * ∑ p ∈ P, π p := (Finset.mul_sum P π _).symm
    _ = drpoParamValue (P : Set E) U R := by rw [hπ.2, mul_one]

/-- **Characterization of randomization-proofness for finite price sets on compact Hausdorff
uncertainty sets (repaired)**: let `P` be a nonempty finite price set, `U` a nonempty compact
subset of a Hausdorff Borel space `Θ`, and `R p` continuous on `U` for every `p ∈ P`. Then the
problem is randomization-proof if and only if there exists a Borel probability measure `Q` on `U`
such that $\int_U R(p, u)\,dQ(u) \le Z^*_{\mathrm{DR}}$ for all `p ∈ P`. -/
theorem randomizationProof_finite_Pcal_iff_of_compact {E Θ : Type*}
    [TopologicalSpace Θ] [T2Space Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {P : Finset E} {U : Set Θ} {R : E → Θ → ℝ}
    (hP : P.Nonempty) (hU : U.Nonempty) (hU_comp : IsCompact U)
    (hcont : ∀ p ∈ P, ContinuousOn (R p) U) :
    IsRandomizationProof (drpoParamValue (P : Set E) U R) (rrpoDiscreteValue P U R) ↔
      ∃ Q : ProbabilityMeasure U,
        ∀ p ∈ P, (∫ u : U, R p u.1 ∂(Q : Measure U)) ≤ drpoParamValue (P : Set E) U R := by
  have : CompactSpace U := isCompact_iff_compactSpace.mp hU_comp
  constructor
  · intro hproof
    have hcont_obj : Continuous (fun Q : ProbabilityMeasure U ↦
        P.sup' hP (fun p ↦ ∫ u : U, R p u.1 ∂(Q : Measure U))) :=
      Continuous.finset_sup'_apply hP fun p hp ↦
        ProbabilityMeasure.continuous_integral_boundedContinuousFunction
          (BoundedContinuousFunction.mkOfCompact ⟨fun u : U ↦ R p u.1, (hcont p hp).domRestrict⟩)
    obtain ⟨u₀, hu₀⟩ := hU
    have hne : (Set.univ : Set (ProbabilityMeasure U)).Nonempty :=
      ⟨diracProb ⟨u₀, hu₀⟩, Set.mem_univ _⟩
    obtain ⟨QStar, -, hQStar_min⟩ := isCompact_univ.exists_isMinOn hne hcont_obj.continuousOn
    have hinf_eq :
        sInf ((fun Q : ProbabilityMeasure U ↦
          P.sup' hP (fun p ↦ ∫ u : U, R p u.1 ∂(Q : Measure U))) '' Set.univ) =
        P.sup' hP (fun p ↦ ∫ u : U, R p u.1 ∂(QStar : Measure U)) :=
      le_antisymm
        (csInf_le ⟨P.sup' hP (fun p ↦ ∫ u : U, R p u.1 ∂(QStar : Measure U)),
          fun _ ⟨Q, _, h⟩ ↦ h ▸ hQStar_min (Set.mem_univ Q)⟩ ⟨QStar, Set.mem_univ _, rfl⟩)
        (le_csInf (hne.image _) fun _ ⟨Q, _, h⟩ ↦ h ▸ hQStar_min (Set.mem_univ Q))
    have hval : P.sup' hP (fun p ↦ ∫ u : U, R p u.1 ∂(QStar : Measure U)) =
        drpoParamValue (P : Set E) U R := by
      rw [← hinf_eq, ← rrpoDiscreteValue_eq_iInf_sup_integral hP ⟨u₀, hu₀⟩ hU_comp hcont]
      exact hproof
    exact ⟨QStar, fun p hp ↦ hval ▸ Finset.le_sup'
      (fun q ↦ ∫ u : U, R q u.1 ∂(QStar : Measure U)) hp⟩
  · rintro ⟨Q, hQ⟩
    exact randomizationProof_finite_Pcal_of_measure_le hP
      (fun p hp ↦ (hU_comp.image_of_continuousOn (hcont p hp)).bddBelow)
      (fun p hp ↦ ((hcont p hp).domRestrict).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      hQ

/-- **Counterexample to unguarded measure-existence characterization on noncompact `U`**: for the
single-product semi-log revenue model $R(p, u) = p e^{-\beta p}$ on the finite price set
$P = \{1, 2\}$ and the closed convex noncompact uncertainty set
$U = \{\mathrm{single}(0, \beta) \mid \beta \ge 1\} \subseteq \mathrm{DemandParams}\ 1$, every
revenue slice is continuous, $Z^*_{\mathrm{DR}} = Z^*_{\mathrm{RR}} = 0$ (so the problem is
randomization-proof), yet every Borel probability measure $Q$ on $U$ satisfies
$0 < \int_U R(1, u)\,dQ(u)$, so no $Q$ satisfies $\int_U R(p, u)\,dQ(u) \le Z^*_{\mathrm{DR}}$ for
all $p \in P$. -/
theorem theorem_finite_Pcal_noncompact_counterexample :
    let P : Finset (Fin 1 → ℝ) := {fun _ ↦ 1, fun _ ↦ 2}
    let U : Set (DemandParams 1) :=
      {u | u = DemandParams.single 0 (u.beta 0) ∧ 1 ≤ u.beta 0}
    let R : (Fin 1 → ℝ) → DemandParams 1 → ℝ := fun p u ↦ semiLogRevenue u p
    P.Nonempty ∧ U.Nonempty ∧ Convex ℝ U ∧ IsClosed U ∧ ¬ IsCompact U ∧
      (∀ p ∈ P, ContinuousOn (R p) U) ∧
      drpoParamValue (P : Set (Fin 1 → ℝ)) U R = 0 ∧
      rrpoDiscreteValue P U R = 0 ∧
      IsRandomizationProof (drpoParamValue (P : Set (Fin 1 → ℝ)) U R) (rrpoDiscreteValue P U R) ∧
      ¬ ∃ Q : ProbabilityMeasure U,
        ∀ p ∈ P, (∫ u : U, R p u.1 ∂(Q : Measure U)) ≤
          drpoParamValue (P : Set (Fin 1 → ℝ)) U R := by
  intro P U R
  have hP_ne : P.Nonempty := ⟨fun _ ↦ 1, by simp [P]⟩
  have hU_mem : ∀ b : ℝ, 1 ≤ b → DemandParams.single 0 b ∈ U := fun _ hb ↦ ⟨rfl, hb⟩
  have hU_ne : U.Nonempty := ⟨DemandParams.single 0 1, hU_mem 1 le_rfl⟩
  have hU_conv : Convex ℝ U := by
    rintro u ⟨hu_eq, hu_b⟩ v ⟨hv_eq, hv_b⟩ a b ha hb hab
    refine ⟨?_, by change 1 ≤ a * u.beta 0 + b * v.beta 0; nlinarith⟩
    ext i
    · fin_cases i; change a * u.alpha 0 + b * v.alpha 0 = 0; rw [hu_eq, hv_eq]; simp
    · fin_cases i; rfl
    · fin_cases i; rename_i j; fin_cases j
      change a * u.gamma 0 0 + b * v.gamma 0 0 = 0; rw [hu_eq, hv_eq]; simp
  have hU_closed : IsClosed U := by
    have hβ : Continuous (fun u : DemandParams 1 ↦ u.beta 0) :=
      (continuous_apply (0 : Fin 1)).comp DemandParams.continuous_beta
    have hcont_s : Continuous (fun u : DemandParams 1 ↦ DemandParams.single 0 (u.beta 0)) :=
      DemandParams.toProdHomeomorph.isEmbedding.continuous_iff.mpr
        (Continuous.prodMk continuous_const
          (Continuous.prodMk (continuous_pi fun _ ↦ hβ) continuous_const))
    exact (isClosed_eq continuous_id hcont_s).inter (isClosed_le continuous_const hβ)
  have hU_not_comp : ¬ IsCompact U := by
    intro hcomp
    have hβ_cont : ContinuousOn (fun u : DemandParams 1 ↦ u.beta 0) U :=
      ((continuous_apply (0 : Fin 1)).comp DemandParams.continuous_beta).continuousOn
    obtain ⟨M, hM⟩ := (hcomp.image_of_continuousOn hβ_cont).bddAbove
    have hle : max M 1 + 1 ≤ M :=
      hM ⟨DemandParams.single 0 (max M 1 + 1), hU_mem _ (by linarith [le_max_right M 1]), rfl⟩
    linarith [le_max_left M 1]
  have hcont : ∀ p ∈ P, ContinuousOn (R p) U := fun p _ ↦
    (continuous_semiLogRevenue.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hR_nonneg : ∀ p ∈ P, ∀ u ∈ U, 0 ≤ R p u := fun p hp u _ ↦
    semiLogRevenue_nonneg u fun _ ↦ by
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> norm_num
  have hR_eval : ∀ (p : Fin 1 → ℝ) (b : ℝ),
      R p (DemandParams.single 0 b) = p 0 * Real.exp (-(b * p 0)) := fun p b ↦ by
    dsimp [R]; rw [semiLogRevenue_single, zero_sub]
  have hInf_zero : ∀ p ∈ P, sInf ((fun u ↦ R p u) '' U) = 0 := fun p hp ↦ by
    have hp0 : 0 < p 0 := by
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> norm_num
    refine le_antisymm ?_ (le_csInf (hU_ne.image _) fun _ ⟨u, hu, h⟩ ↦ h ▸ hR_nonneg p hp u hu)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    let b : ℝ := max 1 (-(Real.log (ε / p 0)) / p 0 + 1)
    have hle_b : sInf ((fun u ↦ R p u) '' U) ≤ R p (DemandParams.single 0 b) :=
      csInf_le ⟨0, fun _ ⟨u, hu, h⟩ ↦ h ▸ hR_nonneg p hp u hu⟩
        ⟨DemandParams.single 0 b, hU_mem b (le_max_left _ _), rfl⟩
    have hlt_exp : -(b * p 0) ≤ Real.log (ε / p 0) := by
      have hb_ge : -(Real.log (ε / p 0)) / p 0 ≤ b :=
        (le_add_of_nonneg_right zero_le_one).trans (le_max_right 1 _)
      have hmul := mul_le_mul_of_nonneg_right hb_ge hp0.le
      rw [div_mul_cancel₀ _ hp0.ne'] at hmul; linarith
    have hexp_le : p 0 * Real.exp (-(b * p 0)) ≤ ε := by
      have h1 := mul_le_mul_of_nonneg_left
        ((Real.exp_le_exp.mpr hlt_exp).trans_eq (Real.exp_log (div_pos hε hp0))) hp0.le
      rwa [mul_div_cancel₀ _ hp0.ne'] at h1
    rw [hR_eval p b] at hle_b
    exact hle_b.trans hexp_le
  have hDR : drpoParamValue (P : Set (Fin 1 → ℝ)) U R = 0 := by
    rw [drpoParamValue_def]
    have hset : ((fun p ↦ sInf ((fun u ↦ R p u) '' U)) '' (P : Set (Fin 1 → ℝ))) = {0} := by
      ext y; simp only [Set.mem_image, Finset.mem_coe, Set.mem_singleton_iff]
      exact ⟨fun ⟨p, hp, hy⟩ ↦ hy.symm.trans (hInf_zero p hp),
        fun hy ↦ ⟨fun _ ↦ 1, by simp [P], (hInf_zero _ (by simp [P])).trans hy.symm⟩⟩
    rw [hset, csSup_singleton]
  have hRR : rrpoDiscreteValue P U R = 0 := by
    refine le_antisymm ?_ (hDR ▸ drpoParamValue_le_rrpoDiscreteValue hP_ne U R)
    rw [rrpoDiscreteValue_def]
    obtain ⟨π₀, hπ₀⟩ := exists_simplexWeightOn_of_nonempty hP_ne
    refine csSup_le ⟨_, π₀, hπ₀, rfl⟩ fun _ ⟨π, hπ, h⟩ ↦ h ▸ le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    let b : ℝ := max 1 (-(Real.log (ε / 2)) + 1)
    have hle_b : sInf ((fun u ↦ ∑ p ∈ P, R p u * π p) '' U) ≤
        ∑ p ∈ P, R p (DemandParams.single 0 b) * π p :=
      csInf_le ⟨0, fun _ ⟨u, hu, h⟩ ↦ h ▸ Finset.sum_nonneg fun p hp ↦
        mul_nonneg (hR_nonneg p hp u hu) (hπ.1 p hp)⟩
        ⟨DemandParams.single 0 b, hU_mem b (le_max_left _ _), rfl⟩
    have hRp_le : ∀ p ∈ P, R p (DemandParams.single 0 b) ≤ ε := fun p hp ↦ by
      have hb_ge : -(Real.log (ε / 2)) ≤ b :=
        (le_add_of_nonneg_right zero_le_one).trans (le_max_right 1 _)
      have h1 : Real.exp (-b) ≤ ε / 2 :=
        (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log (half_pos hε))
      rw [hR_eval p b]
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · simp only [mul_one, one_mul]; linarith
      · have hb1 : 1 ≤ b := le_max_left _ _
        linarith [Real.exp_le_exp.mpr (show -(b * 2) ≤ -b by linarith)]
    calc
      sInf ((fun u ↦ ∑ p ∈ P, R p u * π p) '' U)
        ≤ ∑ p ∈ P, R p (DemandParams.single 0 b) * π p := hle_b
      _ ≤ ∑ p ∈ P, ε * π p :=
          Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_right (hRp_le p hp) (hπ.1 p hp)
      _ = ε * ∑ p ∈ P, π p := (Finset.mul_sum P π ε).symm
      _ = ε := by rw [hπ.2, mul_one]
  have hnoQ : ¬ ∃ Q : ProbabilityMeasure U,
      ∀ p ∈ P, (∫ u : U, R p u.1 ∂(Q : Measure U)) ≤ drpoParamValue (P : Set (Fin 1 → ℝ)) U R := by
    rintro ⟨Q, hQ⟩
    let p₁ : Fin 1 → ℝ := fun _ ↦ 1
    have hp₁_mem : p₁ ∈ P := by simp [P, p₁]
    have hle0 : (∫ u : U, R p₁ u.1 ∂(Q : Measure U)) ≤ 0 := hDR ▸ hQ p₁ hp₁_mem
    have hpos_pt : ∀ u : U, 0 < R p₁ u.1 :=
      fun u ↦ semiLogRevenue_pos Nat.zero_lt_one u.1 (fun _ ↦ zero_lt_one)
    have hbound1 : ∀ u : U, ‖R p₁ u.1‖ ≤ 1 := fun u ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (hpos_pt u), u.2.1, hR_eval p₁]
      simp only [p₁, mul_one, one_mul]
      exact (Real.exp_le_exp.mpr (by linarith [u.2.2])).trans_eq Real.exp_zero
    have hInt1 : Integrable (fun u : U ↦ R p₁ u.1) (Q : Measure U) :=
      BoundedContinuousFunction.integrable (Q : Measure U)
        (BoundedContinuousFunction.ofNormedAddCommGroup _ (hcont p₁ hp₁_mem).domRestrict 1 hbound1)
    have hsupp : Function.support (fun u : U ↦ R p₁ u.1) = Set.univ :=
      Set.eq_univ_of_forall fun u ↦ (hpos_pt u).ne'
    have hpos_int : 0 < ∫ u : U, R p₁ u.1 ∂(Q : Measure U) := by
      rw [integral_pos_iff_support_of_nonneg (fun u ↦ (hpos_pt u).le) hInt1, hsupp, measure_univ]
      exact zero_lt_one
    linarith
  exact ⟨hP_ne, hU_ne, hU_conv, hU_closed, hU_not_comp, hcont, hDR, hRR,
    by rw [isRandomizationProof_iff, hDR, hRR], hnoQ⟩

/-- **Negated universal refutation of measure-existence characterization on noncompact `U`**:
there exist a nonempty finite price set `P`, a nonempty closed convex (noncompact) uncertainty
set `U`, and continuous revenue slices `R p` on `U` such that the problem is randomization-proof,
yet no Borel probability measure `Q` on `U` satisfies
$\int_U R(p, u)\,dQ(u) \le Z^*_{\mathrm{DR}}$ for all `p ∈ P`. -/
theorem not_finite_Pcal_iff_of_noncompact :
    ¬ (∀ (E Θ : Type) [TopologicalSpace Θ] [AddCommGroup Θ] [Module ℝ Θ]
        [MeasurableSpace Θ] [BorelSpace Θ]
        (P : Finset E) (U : Set Θ) (R : E → Θ → ℝ),
        P.Nonempty → U.Nonempty → Convex ℝ U → IsClosed U →
        (∀ p ∈ P, ContinuousOn (R p) U) →
        IsRandomizationProof (drpoParamValue (P : Set E) U R) (rrpoDiscreteValue P U R) →
        ∃ Q : ProbabilityMeasure U,
          ∀ p ∈ P, (∫ u : U, R p u.1 ∂(Q : Measure U)) ≤ drpoParamValue (P : Set E) U R) := by
  intro hall
  obtain ⟨hP, hU, hU_conv, hU_closed, -, hcont, -, -, hproof, hnoQ⟩ :=
    theorem_finite_Pcal_noncompact_counterexample
  exact hnoQ (hall _ _ _ _ _ hP hU hU_conv hU_closed hcont hproof)

end FinitePcalCharacterization

/-! ### Strong duality: sufficiency, quasiconvex equivalence, and counterexamples -/

section StrongDuality

/-- **Strong duality implies randomization-proofness**: on a nonempty finite price set `P` and
nonempty uncertainty set `U` with revenue slices bounded below on `U`, if
$Z^*_{\mathrm{DR}} = \inf_{u \in U} \max_{p \in P} R(p, u)$, then the problem is
randomization-proof. -/
theorem randomizationProof_of_strongDuality {E Θ : Type*} {P : Finset E} {U : Set Θ}
    {R : E → Θ → ℝ} (hP : P.Nonempty) (hU : U.Nonempty)
    (hbdd : ∀ p ∈ P, BddBelow ((fun u ↦ R p u) '' U))
    (hstrong : drpoParamValue (P : Set E) U R = minimaxParamValue P U R) :
    IsRandomizationProof (drpoParamValue (P : Set E) U R) (rrpoDiscreteValue P U R) := by
  rw [isRandomizationProof_iff]
  exact le_antisymm
    ((rrpoDiscreteValue_le_minimaxParamValue hP hU hbdd).trans hstrong.symm.le)
    (drpoParamValue_le_rrpoDiscreteValue hP U R)

/-- **Strong duality equivalence under quasiconvexity on a convex uncertainty set**:
let `P` be a nonempty finite price set and `U` a nonempty convex subset of a real topological
vector space `Θ`. Suppose `R p` is continuous and bounded below on `U` for every `p ∈ P`, and
every simplex combination `u ↦ ∑ p ∈ P, R p u * π p` is quasiconvex on `U`. Then
$Z^*_{\mathrm{RR}} = \inf_{u \in U} \max_{p \in P} R(p, u)$, and hence the problem is
randomization-proof if and only if strong duality holds. -/
theorem randomizationProof_iff_strongDuality_of_quasiconvexOn {E Θ : Type*}
    [TopologicalSpace Θ] [AddCommGroup Θ] [Module ℝ Θ] [IsTopologicalAddGroup Θ]
    [ContinuousSMul ℝ Θ]
    {P : Finset E} {U : Set Θ} {R : E → Θ → ℝ}
    (hP : P.Nonempty) (hU : U.Nonempty)
    (hcont : ∀ p ∈ P, ContinuousOn (R p) U)
    (hbdd : ∀ p ∈ P, BddBelow ((fun u ↦ R p u) '' U))
    (hqconv : ∀ π : E → ℝ, P.IsSimplexWeightOn π →
      QuasiconvexOn ℝ U (fun u ↦ ∑ p ∈ P, R p u * π p)) :
    IsRandomizationProof (drpoParamValue (P : Set E) U R) (rrpoDiscreteValue P U R) ↔
      drpoParamValue (P : Set E) U R = minimaxParamValue P U R := by
  classical
  refine ⟨fun hproof ↦ ?_, randomizationProof_of_strongDuality hP hU hbdd⟩
  let Y : Set (P → ℝ) := simplexCoe P
  let L : Θ → (P → ℝ) → ℝ := fun u π ↦ ∑ p : P, π p * R p.1 u
  have hbdd_below_L : ∀ π ∈ Y, BddBelow ((fun u ↦ L u π) '' U) := fun π hπ ↦ by
    have h := bddBelow_simplexCoe_sum hbdd hπ
    refine ⟨h.choose, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact (h.choose_spec ⟨u, hu, rfl⟩).trans_eq
      (Finset.sum_congr rfl fun p _ ↦ mul_comm (R p.1 u) (π p))
  have hqconv_L : ∀ π ∈ Y, QuasiconvexOn ℝ U (fun u ↦ L u π) := fun π hπ ↦ by
    let π' : E → ℝ := fun p ↦ if hp : p ∈ P then π ⟨p, hp⟩ else 0
    have hπ' : P.IsSimplexWeightOn π' :=
      ⟨fun p hp ↦ by simp [π', hp, hπ.1 ⟨p, hp⟩],
        (sum_coe_eq_sum P π').symm.trans
          ((Finset.sum_congr rfl fun p _ ↦ by simp [π', p.2]).trans hπ.2)⟩
    have hfn : (fun u ↦ L u π) = fun u ↦ ∑ p ∈ P, R p u * π' p := by
      ext u; dsimp only [L]; rw [← sum_coe_eq_sum P (fun p ↦ R p u * π' p)]
      exact Finset.sum_congr rfl fun p _ ↦ by simp [π', p.2, mul_comm]
    exact hfn ▸ hqconv π' hπ'
  have hsion := Optimization.maximinValue_eq_minimaxValue_of_quasiconvexOn
    hU ⟨_, simplexVertex_mem hP.choose_spec⟩ (isCompact_simplexCoe P) hbdd_below_L
    (fun π _ ↦ (continuousOn_finsetSum Finset.univ fun p _ ↦
      continuousOn_const.mul (hcont p.1 p.2)).lowerSemicontinuousOn)
    hqconv_L
    (fun _ _ ↦ (continuous_finsetSum Finset.univ fun p _ ↦
      (continuous_apply p).mul continuous_const).continuousOn.upperSemicontinuousOn)
    (fun u _ ↦ (concaveOn_simplexCoe_linear P fun p ↦ R p.1 u).quasiconcaveOn)
  have hmaximin : rrpoDiscreteValue P U R = GameTheory.maximinValue U Y L := by
    refine rrpoDiscreteValue_eq_sSup_simplexCoe P U R _ fun π _ ↦ ?_
    congr 1; ext r; simp only [Set.mem_image]
    refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
    dsimp only [L]; rw [Finset.sum_congr rfl fun p _ ↦ mul_comm (π p) (R p.1 u)]
  have hminimax : GameTheory.minimaxValue U Y L = minimaxParamValue P U R := by
    rw [GameTheory.minimaxValue_def, minimaxParamValue_eq_sInf_sup' hP]
    congr 1; ext y; simp only [Set.mem_image]
    refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
    rw [sSup_simplexCoe_linear_eq_sup' hP (fun p ↦ R p u)]
  rw [isRandomizationProof_iff] at hproof
  rw [← hproof, hmaximin, hsion, hminimax]

/-- **Strong duality equivalence under convexity of each revenue slice**: specialization of
`randomizationProof_iff_strongDuality_of_quasiconvexOn` when each `u ↦ R p u` is convex on `U`
(as holds for linear, semi-log, and log-log revenue models at nonnegative prices). -/
theorem randomizationProof_iff_strongDuality_of_convexOn {E Θ : Type*}
    [TopologicalSpace Θ] [AddCommGroup Θ] [Module ℝ Θ] [IsTopologicalAddGroup Θ]
    [ContinuousSMul ℝ Θ]
    {P : Finset E} {U : Set Θ} {R : E → Θ → ℝ}
    (hP : P.Nonempty) (hU : U.Nonempty) (hU_conv : Convex ℝ U)
    (hcont : ∀ p ∈ P, ContinuousOn (R p) U)
    (hbdd : ∀ p ∈ P, BddBelow ((fun u ↦ R p u) '' U))
    (hconv : ∀ p ∈ P, ConvexOn ℝ U (fun u ↦ R p u)) :
    IsRandomizationProof (drpoParamValue (P : Set E) U R) (rrpoDiscreteValue P U R) ↔
      drpoParamValue (P : Set E) U R = minimaxParamValue P U R := by
  refine randomizationProof_iff_strongDuality_of_quasiconvexOn hP hU hcont hbdd fun π hπ ↦ ?_
  refine ConvexOn.quasiconvexOn ⟨hU_conv, fun u hu v hv a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hle := (hconv p hp).2 hu hv ha hb hab
  simp only [smul_eq_mul] at hle
  linarith [mul_le_mul_of_nonneg_right hle (hπ.1 p hp)]

/-- **Witness to non-necessity of strong duality (compact convex uncertainty set)**:
illustrating `arXiv:2306.09659v2` (Section 4.3), on `P = {1, 2, 3} ⊆ (0, ∞)^1` and `U = [0, 1]`,
the jointly continuous positive demand family `d` interpolating `3 - 2 u²`, `(1 + 4 u - 2 u²) / 2`,
and `2 / 3` yields revenues `3 - 2 u²`, `1 + 4 u - 2 u²`, and `2` via `revenue`, giving
$Z^*_{\mathrm{DR}} = Z^*_{\mathrm{RR}} = 2 < 5/2 = \inf_{u \in U} \max_{p \in P} R(p, u)$. -/
theorem strongDuality_counterexample_compact_convex :
    let p₁ : Fin 1 → ℝ := fun _ ↦ 1
    let p₂ : Fin 1 → ℝ := fun _ ↦ 2
    let p₃ : Fin 1 → ℝ := fun _ ↦ 3
    let P : Finset (Fin 1 → ℝ) := {p₁, p₂, p₃}
    let U : Set ℝ := Set.Icc 0 1
    let d : ℝ → (Fin 1 → ℝ) → Fin 1 → ℝ := fun u p _ ↦
      (2 / 3 : ℝ) + ((3 - 2 * u ^ 2 - 2 / 3) * (p 0 - 2) * (p 0 - 3) -
        (1 + 4 * u - 2 * u ^ 2 - 4 / 3) * (p 0 - 1) * (p 0 - 3)) / 2
    let R : (Fin 1 → ℝ) → ℝ → ℝ := fun p u ↦ revenue (d u) p
    P.Nonempty ∧ (∀ p ∈ P, ∀ i, 0 < p i) ∧
      U.Nonempty ∧ IsCompact U ∧ Convex ℝ U ∧
      Continuous (fun x : ℝ × (Fin 1 → ℝ) ↦ d x.1 x.2) ∧
      (∀ p ∈ P, ContinuousOn (R p) U) ∧
      (∀ p ∈ P, ∀ u ∈ U, ∀ i, 0 < d u p i) ∧
      (∀ p ∈ P, ∀ u ∈ U, 0 < R p u) ∧
      drpoParamValue (P : Set (Fin 1 → ℝ)) U R = 2 ∧
      rrpoDiscreteValue P U R = 2 ∧
      IsRandomizationProof (drpoParamValue (P : Set (Fin 1 → ℝ)) U R) (rrpoDiscreteValue P U R) ∧
      minimaxParamValue P U R = 5 / 2 ∧
      drpoParamValue (P : Set (Fin 1 → ℝ)) U R < minimaxParamValue P U R := by
  classical
  intro p₁ p₂ p₃ P U d R
  have hp12 : p₁ ≠ p₂ := fun h ↦ by have := congrFun h 0; norm_num [p₁, p₂] at this
  have hp13 : p₁ ≠ p₃ := fun h ↦ by have := congrFun h 0; norm_num [p₁, p₃] at this
  have hp23 : p₂ ≠ p₃ := fun h ↦ by have := congrFun h 0; norm_num [p₂, p₃] at this
  have hP_ne : P.Nonempty := ⟨p₁, by simp [P]⟩
  have hU_ne : U.Nonempty := ⟨0, by norm_num [U]⟩
  have hP_pos : ∀ p ∈ P, ∀ i, 0 < p i := fun p hp i ↦ by
    fin_cases i; simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num [p₁, p₂, p₃]
  have hd_cont : Continuous (fun x : ℝ × (Fin 1 → ℝ) ↦ d x.1 x.2) := by
    refine continuous_pi fun _ ↦ ?_
    have hu : Continuous (fun x : ℝ × (Fin 1 → ℝ) ↦ x.1) := continuous_fst
    have hp0 : Continuous (fun x : ℝ × (Fin 1 → ℝ) ↦ x.2 0) :=
      (continuous_apply 0).comp continuous_snd
    exact continuous_const.add (((((continuous_const.sub (continuous_const.mul (hu.pow 2))).sub
      continuous_const).mul (hp0.sub continuous_const)).mul (hp0.sub continuous_const) |>.sub
      ((((continuous_const.add (continuous_const.mul hu)).sub
        (continuous_const.mul (hu.pow 2))).sub continuous_const).mul
        (hp0.sub continuous_const) |>.mul (hp0.sub continuous_const))).div_const 2)
  have hR1 : ∀ u, R p₁ u = 3 - 2 * u ^ 2 := fun u ↦ by
    simp only [R, revenue_def, Fin.sum_univ_one, Fin.isValue, p₁, d]; ring
  have hR2 : ∀ u, R p₂ u = 1 + 4 * u - 2 * u ^ 2 := fun u ↦ by
    simp only [R, revenue_def, Fin.sum_univ_one, Fin.isValue, p₂, d]; ring
  have hR3 : ∀ u, R p₃ u = 2 := fun u ↦ by
    simp only [R, revenue_def, Fin.sum_univ_one, Fin.isValue, p₃, d]; ring
  have hcont : ∀ p ∈ P, ContinuousOn (R p) U := fun p _ ↦ by
    have hc : Continuous (fun u ↦ p 0 * d u p 0) :=
      continuous_const.mul ((continuous_apply 0).comp (hd_cont.comp
        (continuous_id.prodMk continuous_const)))
    exact (hc.congr fun u ↦ by simp [R, revenue_def]).continuousOn
  have hd_pos : ∀ p ∈ P, ∀ u ∈ U, ∀ i, 0 < d u p i := fun p hp u hu i ↦ by
    fin_cases i; simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> dsimp [d, p₁, p₂, p₃]
    · nlinarith [hu.1, hu.2]
    · nlinarith [hu.1, hu.2]
    · norm_num
  have hR_pos : ∀ p ∈ P, ∀ u ∈ U, 0 < R p u := fun p hp u hu ↦ by
    simp only [R, revenue_def, Fin.sum_univ_one]
    exact mul_pos (hP_pos p hp 0) (hd_pos p hp u hu 0)
  have hInf1 : sInf (R p₁ '' U) = 1 :=
    le_antisymm (csInf_le ⟨1, fun _ ⟨u, hu, h⟩ ↦ by rw [← h, hR1]; nlinarith [hu.1, hu.2]⟩
      ⟨1, ⟨by norm_num, le_rfl⟩, by rw [hR1]; norm_num⟩)
      (le_csInf (hU_ne.image _) fun _ ⟨u, hu, h⟩ ↦ by rw [← h, hR1]; nlinarith [hu.1, hu.2])
  have hInf2 : sInf (R p₂ '' U) = 1 :=
    le_antisymm (csInf_le ⟨1, fun _ ⟨u, hu, h⟩ ↦ by rw [← h, hR2]; nlinarith [hu.1, hu.2]⟩
      ⟨0, ⟨le_rfl, by norm_num⟩, by rw [hR2]; norm_num⟩)
      (le_csInf (hU_ne.image _) fun _ ⟨u, hu, h⟩ ↦ by rw [← h, hR2]; nlinarith [hu.1, hu.2])
  have hInf3 : sInf (R p₃ '' U) = 2 := by
    have hset : (R p₃ '' U) = {2} := by
      ext y; simp only [Set.mem_image, Set.mem_singleton_iff, hR3]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨0, ⟨le_rfl, by norm_num⟩, h.symm⟩⟩
    rw [hset, csInf_singleton]
  have hDR : drpoParamValue (P : Set (Fin 1 → ℝ)) U R = 2 :=
    sSup_triple_finset_eq hP_ne rfl (Or.inr (Or.inr hInf3))
      (by linarith) (by linarith) (by linarith)
  have hRR : rrpoDiscreteValue P U R = 2 := by
    refine le_antisymm ?_ (hDR ▸ drpoParamValue_le_rrpoDiscreteValue hP_ne U R)
    rw [rrpoDiscreteValue_def]
    obtain ⟨π₀, hπ₀⟩ := exists_simplexWeightOn_of_nonempty hP_ne
    refine csSup_le ⟨_, π₀, hπ₀, rfl⟩ ?_
    rintro _ ⟨π, hπ, rfl⟩
    have hbddπ : BddBelow ((fun u ↦ ∑ p ∈ P, R p u * π p) '' U) :=
      ⟨0, fun _ ⟨u, hu, h⟩ ↦ h ▸ Finset.sum_nonneg fun p hp ↦
        mul_nonneg (hR_pos p hp u hu).le (hπ.1 p hp)⟩
    have hle0 := csInf_le hbddπ ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩
    have hle1 := csInf_le hbddπ ⟨1, ⟨by norm_num, le_rfl⟩, rfl⟩
    have hsum0 : ∑ p ∈ P, R p 0 * π p = 3 * π p₁ + π p₂ + 2 * π p₃ := by
      rw [sum_triple hp12 hp13 hp23, hR1, hR2, hR3]; ring
    have hsum1 : ∑ p ∈ P, R p 1 * π p = π p₁ + 3 * π p₂ + 2 * π p₃ := by
      rw [sum_triple hp12 hp13 hp23, hR1, hR2, hR3]; ring
    have hsumπ : π p₁ + π p₂ + π p₃ = 1 :=
      (sum_triple hp12 hp13 hp23 π).symm.trans hπ.2
    dsimp only at hle0 hle1; linarith
  have hMinimax : minimaxParamValue P U R = 5 / 2 := by
    rw [minimaxParamValue_eq_sInf_sup' hP_ne]
    have hsup_ge : ∀ u ∈ U, (5 : ℝ) / 2 ≤ P.sup' hP_ne (fun p ↦ R p u) := fun u hu ↦ by
      have h1 := Finset.le_sup' (fun p ↦ R p u) (show p₁ ∈ P by simp [P])
      have h2 := Finset.le_sup' (fun p ↦ R p u) (show p₂ ∈ P by simp [P])
      rw [hR1] at h1; rw [hR2] at h2
      by_cases h : u ≤ 1 / 2
      · nlinarith [hu.1]
      · push Not at h; nlinarith [hu.2]
    have hsup_half : P.sup' hP_ne (fun p ↦ R p (1 / 2)) = 5 / 2 :=
      sup'_triple_eq hP_ne rfl (Or.inl (by rw [hR1]; norm_num))
        (by rw [hR1]; norm_num) (by rw [hR2]; norm_num) (by rw [hR3]; norm_num)
    exact le_antisymm
      (csInf_le ⟨5 / 2, fun _ ⟨u, hu, h⟩ ↦ h ▸ hsup_ge u hu⟩
        ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hsup_half⟩)
      (le_csInf (hU_ne.image _) fun _ ⟨u, hu, h⟩ ↦ h ▸ hsup_ge u hu)
  refine ⟨hP_ne, hP_pos, hU_ne, isCompact_Icc, convex_Icc 0 1, hd_cont, hcont, hd_pos, hR_pos,
    hDR, hRR, by rw [isRandomizationProof_iff, hDR, hRR], hMinimax, ?_⟩
  rw [hDR, hMinimax]; norm_num

/-- **Non-necessity of strong duality on compact convex `U`**: randomization-proofness does not
imply strong duality $Z^*_{\mathrm{DR}} = Z_{\mathrm{minimax}}$ even on nonempty finite price sets
`P`, nonempty compact convex uncertainty sets `U`, and continuous revenue slices `R p` on `U`
(confirming that the converse of `corollary:finite_Pcal_strong_duality` fails in general). -/
theorem not_strongDuality_of_randomizationProof_compact_convex :
    ¬ (∀ (E Θ : Type) [TopologicalSpace Θ] [AddCommGroup Θ] [Module ℝ Θ]
        (P : Finset E) (U : Set Θ) (R : E → Θ → ℝ),
        P.Nonempty → U.Nonempty → IsCompact U → Convex ℝ U →
        (∀ p ∈ P, ContinuousOn (R p) U) →
        IsRandomizationProof (drpoParamValue (P : Set E) U R) (rrpoDiscreteValue P U R) →
        drpoParamValue (P : Set E) U R = minimaxParamValue P U R) := by
  intro hall
  obtain ⟨hP, -, hU, hUc, hU_conv, -, hcont, -, -, -, -, hproof, -, hlt⟩ :=
    strongDuality_counterexample_compact_convex
  exact hlt.ne (hall _ _ _ _ _ hP hU hUc hU_conv hcont hproof)

end StrongDuality

/-! ### Saddle-point sufficiency (`Corollary 2(a)`) and unique worst-case minimizer -/

section UniqueMinimizer

/-- **Corollary 2(a) (`corollary:finite_Pcal_pDR`)**: on a finite price set `P` and uncertainty
set `U` (without compactness of `U` or continuity of `R`, requiring only lower boundedness of each
slice on `U`), if `pDR ∈ P` and `uStar ∈ U` form a saddle point (`uStar` minimizes `R pDR` on `U`
and `pDR` maximizes `R · uStar` on `P`), then the problem is randomization-proof. -/
theorem randomizationProof_of_pDR_mem_argmax {E Θ : Type*} {P : Finset E} {U : Set Θ}
    {R : E → Θ → ℝ} {pDR : E} {uStar : Θ}
    (hbdd : ∀ p ∈ P, BddBelow ((fun u ↦ R p u) '' U))
    (hpDR : pDR ∈ P) (huStar : uStar ∈ U)
    (hu_min : ∀ u ∈ U, R pDR uStar ≤ R pDR u)
    (hp_max : ∀ p ∈ P, R p uStar ≤ R pDR uStar) :
    IsRandomizationProof (drpoParamValue (P : Set E) U R) (rrpoDiscreteValue P U R) := by
  have hP : P.Nonempty := ⟨pDR, hpDR⟩
  have hU : U.Nonempty := ⟨uStar, huStar⟩
  have hle_DR : R pDR uStar ≤ drpoParamValue (P : Set E) U R :=
    (le_csInf (hU.image _) fun _ ⟨u, hu, h⟩ ↦ h ▸ hu_min u hu).trans
      (le_csSup (P.finite_toSet.image _).bddAbove ⟨pDR, hpDR, rfl⟩)
  have hMM_le : minimaxParamValue P U R ≤ R pDR uStar := by
    rw [minimaxParamValue_eq_sInf_sup' hP]
    have hbdd_sup : BddBelow ((fun u ↦ P.sup' hP (fun p ↦ R p u)) '' U) :=
      ⟨R pDR uStar, fun _ ⟨u, hu, h⟩ ↦
        h ▸ (hu_min u hu).trans (Finset.le_sup' (fun p ↦ R p u) hpDR)⟩
    exact (csInf_le hbdd_sup ⟨uStar, huStar, rfl⟩).trans
      (Finset.sup'_le hP (fun p ↦ R p uStar) hp_max)
  exact randomizationProof_of_strongDuality hP hU hbdd
    (le_antisymm (drpoParamValue_le_minimaxParamValue hP hU hbdd) (hMM_le.trans hle_DR))

/-- **Corollary 2(b) (`corollary:finite_Pcal_pDR`): unique worst-case minimizer**: let `P` be a
nonempty finite price set, `U` a nonempty compact subset of a Hausdorff Borel space `Θ`, and `R p`
continuous on `U` for all `p ∈ P`. Suppose `pDR ∈ P` attains $Z^*_{\mathrm{DR}}$ and $u^* \in U$
is the unique minimizer of `R pDR` on `U`. Then the problem is randomization-receptive if and only
if `pDR` does not maximize `R · u*` over `P`. -/
theorem randomizationReceptive_iff_not_mem_argmax_of_unique {E Θ : Type*}
    [TopologicalSpace Θ] [T2Space Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {P : Finset E} {U : Set Θ} {R : E → Θ → ℝ} {pDR : E} {uStar : Θ}
    (hP : P.Nonempty) (hU : U.Nonempty) (hU_comp : IsCompact U)
    (hcont : ∀ p ∈ P, ContinuousOn (R p) U)
    (hpDR : pDR ∈ P)
    (hDR_opt : sInf ((fun u ↦ R pDR u) '' U) = drpoParamValue (P : Set E) U R)
    (huStar : uStar ∈ U)
    (hu_min : R pDR uStar = sInf ((fun u ↦ R pDR u) '' U))
    (hu_uniq : ∀ u ∈ U, R pDR u = sInf ((fun v ↦ R pDR v) '' U) → u = uStar) :
    IsRandomizationReceptive (drpoParamValue (P : Set E) U R) (rrpoDiscreteValue P U R) ↔
      ¬ (∀ p ∈ P, R p uStar ≤ R pDR uStar) := by
  have hle_RR : drpoParamValue (P : Set E) U R ≤ rrpoDiscreteValue P U R :=
    drpoParamValue_le_rrpoDiscreteValue hP U R
  have hreceptive_iff_not_proof :
      IsRandomizationReceptive (drpoParamValue (P : Set E) U R) (rrpoDiscreteValue P U R) ↔
        ¬ IsRandomizationProof (drpoParamValue (P : Set E) U R) (rrpoDiscreteValue P U R) := by
    rw [isRandomizationReceptive_iff, isRandomizationProof_iff]
    exact ⟨fun hlt heq ↦ by linarith, fun hne ↦ lt_of_le_of_ne hle_RR (Ne.symm hne)⟩
  rw [hreceptive_iff_not_proof,
    randomizationProof_finite_Pcal_iff_of_compact hP hU hU_comp hcont]
  push Not
  have hval_uStar : R pDR uStar = drpoParamValue (P : Set E) U R := hu_min.trans hDR_opt
  have : CompactSpace U := isCompact_iff_compactSpace.mp hU_comp
  constructor
  · intro hall
    obtain ⟨p, hp, hgt⟩ := hall (diracProb ⟨uStar, huStar⟩)
    rw [integral_diracProb_eq_of_continuous (hcont p hp) ⟨uStar, huStar⟩] at hgt
    exact ⟨p, hp, hval_uStar.symm ▸ hgt⟩
  · rintro ⟨pTilde, hpTilde, hgt⟩ Q
    by_cases hcase :
        ∃ B : Set U, IsClosed B ∧ (⟨uStar, huStar⟩ : U) ∉ B ∧ 0 < (Q : Measure U) B
    · obtain ⟨B, hB_closed, hB_nmem, hB_pos⟩ := hcase
      have hB_ne : B.Nonempty := by
        by_contra hB_empty
        rw [Set.not_nonempty_iff_eq_empty.mp hB_empty, measure_empty] at hB_pos
        exact lt_irrefl 0 hB_pos
      obtain ⟨uTilde, huTilde_B, huTilde_min⟩ :=
        hB_closed.isCompact.exists_isMinOn hB_ne (hcont pDR hpDR).domRestrict.continuousOn
      have huTilde_ne : uTilde.1 ≠ uStar := fun heq ↦ by
        have hu_eq : uTilde = ⟨uStar, huStar⟩ := Subtype.ext heq
        exact hB_nmem (hu_eq ▸ huTilde_B)
      have hbdd_pDR : BddBelow ((fun u ↦ R pDR u) '' U) :=
        (hU_comp.image_of_continuousOn (hcont pDR hpDR)).bddBelow
      have huTilde_gt : R pDR uStar < R pDR uTilde.1 :=
        lt_of_le_of_ne (hu_min ▸ csInf_le hbdd_pDR ⟨uTilde.1, uTilde.2, rfl⟩)
          fun heq ↦ huTilde_ne (hu_uniq uTilde.1 uTilde.2 (heq.symm.trans hu_min))
      have hInt : Integrable (fun u : U ↦ R pDR u.1) (Q : Measure U) :=
        ((hcont pDR hpDR).domRestrict).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hInt_B := const_mul_measureReal_le_setIntegral hB_closed.measurableSet hInt
        (c := R pDR uTilde.1) fun u hu ↦ huTilde_min hu
      have hInt_Bc := const_mul_measureReal_le_setIntegral hB_closed.measurableSet.compl hInt
        fun u _ ↦ hu_min ▸ csInf_le hbdd_pDR ⟨u.1, u.2, rfl⟩
      have hQB_pos : 0 < (Q : Measure U).real B :=
        ENNReal.toReal_pos hB_pos.ne' (measure_ne_top _ _)
      have hcomb : R pDR uStar * (Q : Measure U).real B +
          R pDR uStar * (Q : Measure U).real Bᶜ = R pDR uStar := by
        rw [probReal_compl_eq_one_sub hB_closed.measurableSet]; ring
      refine ⟨pDR, hpDR, ?_⟩
      rw [← hval_uStar, (integral_add_compl hB_closed.measurableSet hInt).symm]
      linarith [mul_lt_mul_of_pos_right huTilde_gt hQB_pos]
    · push Not at hcase
      let ε : ℝ := (R pTilde uStar - R pDR uStar) / 2
      let C : Set U := {u : U | R pDR uStar + ε < R pTilde u.1}
      have hC_open : IsOpen C := isOpen_lt continuous_const (hcont pTilde hpTilde).domRestrict
      have huStar_C : (⟨uStar, huStar⟩ : U) ∈ C := by
        change R pDR uStar + ε < R pTilde uStar; dsimp [ε]; linarith
      have hBc_zero : (Q : Measure U) Cᶜ = 0 :=
        nonpos_iff_eq_zero.mp (hcase Cᶜ hC_open.isClosed_compl (fun h ↦ h huStar_C))
      have hQC_real : (Q : Measure U).real C = 1 := by
        have hcomp : (Q : Measure U).real Cᶜ = 0 := by
          rw [Measure.real, hBc_zero, ENNReal.toReal_zero]
        linarith [probReal_compl_eq_one_sub (μ := (Q : Measure U)) hC_open.measurableSet]
      have hInt : Integrable (fun u : U ↦ R pTilde u.1) (Q : Measure U) :=
        ((hcont pTilde hpTilde).domRestrict).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hInt_C := const_mul_measureReal_le_setIntegral hC_open.measurableSet hInt
        (c := R pDR uStar + ε) fun _ hu ↦ le_of_lt hu
      rw [hQC_real, mul_one] at hInt_C
      refine ⟨pTilde, hpTilde, ?_⟩
      rw [← hval_uStar, (integral_add_compl hC_open.measurableSet hInt).symm,
        setIntegral_measure_zero _ hBc_zero, add_zero]
      have hε : 0 < ε := by dsimp [ε]; linarith
      linarith

end UniqueMinimizer

/-! ### Section EC.2.4 counterexample: non-uniqueness and failure of strong duality -/

section NonuniqueCounterexample

/-- **Counterexample on non-uniqueness of the worst-case minimizer**: for the
single-product linear-demand instance with finite price set $P = \{5, 8, 9\}$ and finite
uncertainty set $U = \{(10, 1), (3, 1/10), (18/5, 1/5)\}$:
1. $Z^*_{\mathrm{DR}} = 16$, attained at $p^*_{\mathrm{DR}} = 8$;
2. $\min_{u \in U} R(8, u) = 16$ is attained at two distinct parameters $(10, 1)$ and
   $(18/5, 1/5)$;
3. for every $u' \in \arg\min_{u \in U} R(8, u)$, $p^*_{\mathrm{DR}} = 8$ is not a maximizer of
   $R(\cdot, u')$ over $P$;
4. nevertheless, $Z^*_{\mathrm{RR}} = 16 = Z^*_{\mathrm{DR}}$, so the problem is
   randomization-proof;
5. moreover, $\min_{u \in U} \max_{p \in P} R(p, u) = 81/5 > 16$, so strong duality fails. -/
theorem nonuniqueMinimizerCounterexample :
    let p₁ : Fin 1 → ℝ := fun _ ↦ 5
    let p₂ : Fin 1 → ℝ := fun _ ↦ 8
    let p₃ : Fin 1 → ℝ := fun _ ↦ 9
    let P : Finset (Fin 1 → ℝ) := {p₁, p₂, p₃}
    let u₁ : DemandParams 1 := DemandParams.single 10 1
    let u₂ : DemandParams 1 := DemandParams.single 3 (1 / 10)
    let u₃ : DemandParams 1 := DemandParams.single (18 / 5) (1 / 5)
    let U : Set (DemandParams 1) := {u₁, u₂, u₃}
    let R : (Fin 1 → ℝ) → DemandParams 1 → ℝ := fun p u ↦ linearRevenue u p
    P.Nonempty ∧ U.Nonempty ∧ IsCompact U ∧ (∀ p ∈ P, ContinuousOn (R p) U) ∧
      drpoParamValue (P : Set (Fin 1 → ℝ)) U R = 16 ∧
      sInf ((fun u ↦ R p₂ u) '' U) = 16 ∧
      u₁ ≠ u₃ ∧ R p₂ u₁ = 16 ∧ R p₂ u₃ = 16 ∧
      (∀ u ∈ U, R p₂ u = 16 → ∃ p ∈ P, R p₂ u < R p u) ∧
      rrpoDiscreteValue P U R = 16 ∧
      IsRandomizationProof (drpoParamValue (P : Set (Fin 1 → ℝ)) U R) (rrpoDiscreteValue P U R) ∧
      minimaxParamValue P U R = 81 / 5 ∧
      drpoParamValue (P : Set (Fin 1 → ℝ)) U R < minimaxParamValue P U R := by
  classical
  intro p₁ p₂ p₃ P u₁ u₂ u₃ U R
  have hp12 : p₁ ≠ p₂ := fun h ↦ by have := congrFun h 0; norm_num [p₁, p₂] at this
  have hp13 : p₁ ≠ p₃ := fun h ↦ by have := congrFun h 0; norm_num [p₁, p₃] at this
  have hp23 : p₂ ≠ p₃ := fun h ↦ by have := congrFun h 0; norm_num [p₂, p₃] at this
  have hu13 : u₁ ≠ u₃ := fun h ↦ by
    have := congrArg (fun u : DemandParams 1 ↦ u.alpha 0) h
    norm_num [u₁, u₃] at this
  have hP_ne : P.Nonempty := ⟨p₁, by simp [P]⟩
  have hU_ne : U.Nonempty := ⟨u₁, by simp [U]⟩
  have hU_fin : U.Finite := (Set.finite_singleton u₃).insert u₂ |>.insert u₁
  have hcont : ∀ p ∈ P, ContinuousOn (R p) U := fun p _ ↦
    (continuous_linearRevenue.comp (continuous_const.prodMk continuous_id)).continuousOn
  have h11 : R p₁ u₁ = 25 := by dsimp [R, p₁, u₁]; rw [linearRevenue_single]; norm_num
  have h12 : R p₁ u₂ = 25 / 2 := by dsimp [R, p₁, u₂]; rw [linearRevenue_single]; norm_num
  have h13 : R p₁ u₃ = 13 := by dsimp [R, p₁, u₃]; rw [linearRevenue_single]; norm_num
  have h21 : R p₂ u₁ = 16 := by dsimp [R, p₂, u₁]; rw [linearRevenue_single]; norm_num
  have h22 : R p₂ u₂ = 88 / 5 := by dsimp [R, p₂, u₂]; rw [linearRevenue_single]; norm_num
  have h23 : R p₂ u₃ = 16 := by dsimp [R, p₂, u₃]; rw [linearRevenue_single]; norm_num
  have h31 : R p₃ u₁ = 9 := by dsimp [R, p₃, u₁]; rw [linearRevenue_single]; norm_num
  have h32 : R p₃ u₂ = 189 / 10 := by dsimp [R, p₃, u₂]; rw [linearRevenue_single]; norm_num
  have h33 : R p₃ u₃ = 81 / 5 := by dsimp [R, p₃, u₃]; rw [linearRevenue_single]; norm_num
  have hInf1 : sInf ((fun u ↦ R p₁ u) '' U) = 25 / 2 :=
    sInf_pair_triple_eq (Or.inr (Or.inl h12)) (by linarith) (by linarith) (by linarith)
  have hInf2 : sInf ((fun u ↦ R p₂ u) '' U) = 16 :=
    sInf_pair_triple_eq (Or.inl h21) (by linarith) (by linarith) (by linarith)
  have hInf3 : sInf ((fun u ↦ R p₃ u) '' U) = 9 :=
    sInf_pair_triple_eq (Or.inl h31) (by linarith) (by linarith) (by linarith)
  have hDR : drpoParamValue (P : Set (Fin 1 → ℝ)) U R = 16 :=
    sSup_triple_finset_eq hP_ne rfl (Or.inr (Or.inl hInf2))
      (by linarith) (by linarith) (by linarith)
  have hnot_argmax : ∀ u ∈ U, R p₂ u = 16 → ∃ p ∈ P, R p₂ u < R p u := fun u hu hval ↦ by
    simp only [U, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl
    · exact ⟨p₁, by simp [P], by linarith [h11, h21]⟩
    · linarith [h22]
    · exact ⟨p₃, by simp [P], by linarith [h33, h23]⟩
  have hRR : rrpoDiscreteValue P U R = 16 := by
    refine le_antisymm ?_ (hDR ▸ drpoParamValue_le_rrpoDiscreteValue hP_ne U R)
    rw [rrpoDiscreteValue_def]
    obtain ⟨π₀, hπ₀⟩ := exists_simplexWeightOn_of_nonempty hP_ne
    refine csSup_le ⟨_, π₀, hπ₀, rfl⟩ ?_
    rintro _ ⟨π, hπ, rfl⟩
    have hbddπ := (hU_fin.image (fun u ↦ ∑ p ∈ P, R p u * π p)).bddBelow
    have hle_u1 := csInf_le hbddπ ⟨u₁, by simp [U], rfl⟩
    have hle_u3 := csInf_le hbddπ ⟨u₃, by simp [U], rfl⟩
    have hsum1 : ∑ p ∈ P, R p u₁ * π p = 25 * π p₁ + 16 * π p₂ + 9 * π p₃ := by
      rw [sum_triple hp12 hp13 hp23, h11, h21, h31]
    have hsum3 : ∑ p ∈ P, R p u₃ * π p = 13 * π p₁ + 16 * π p₂ + (81 / 5) * π p₃ := by
      rw [sum_triple hp12 hp13 hp23, h13, h23, h33]
    have hsumπ : π p₁ + π p₂ + π p₃ = 1 := (sum_triple hp12 hp13 hp23 π).symm.trans hπ.2
    have hπ3_nn : 0 ≤ π p₃ := hπ.1 p₃ (by simp [P])
    dsimp only at hle_u1 hle_u3; linarith
  have hMinimax : minimaxParamValue P U R = 81 / 5 := by
    rw [minimaxParamValue_eq_sInf_sup' hP_ne]
    have hsup1 : P.sup' hP_ne (fun p ↦ R p u₁) = 25 :=
      sup'_triple_eq hP_ne rfl (Or.inl h11) (by linarith) (by linarith) (by linarith)
    have hsup2 : P.sup' hP_ne (fun p ↦ R p u₂) = 189 / 10 :=
      sup'_triple_eq hP_ne rfl (Or.inr (Or.inr h32)) (by linarith) (by linarith) (by linarith)
    have hsup3 : P.sup' hP_ne (fun p ↦ R p u₃) = 81 / 5 :=
      sup'_triple_eq hP_ne rfl (Or.inr (Or.inr h33)) (by linarith) (by linarith) (by linarith)
    exact sInf_pair_triple_eq (Or.inr (Or.inr hsup3)) (by linarith) (by linarith) (by linarith)
  refine ⟨hP_ne, hU_ne, hU_fin.isCompact, hcont, hDR, hInf2, hu13, h21, h23, hnot_argmax, hRR,
    by rw [isRandomizationProof_iff, hDR, hRR], hMinimax, ?_⟩
  rw [hDR, hMinimax]; norm_num

/-- **Witness to non-necessity of strong duality (discrete uncertainty set)**: illustrating
`arXiv:2306.09659v2` (Section 4.3 & Section EC.2.4), the single-product linear-demand instance
with $P = \{5, 8, 9\}$ and $U = \{(10, 1), (3, 1/10), (18/5, 1/5)\}$ is randomization-proof
($Z^*_{\mathrm{DR}} = Z^*_{\mathrm{RR}} = 16$) without strong duality ($16 < 81/5$). -/
theorem strongDuality_counterexample_discrete :
    let P : Finset (Fin 1 → ℝ) := {fun _ ↦ 5, fun _ ↦ 8, fun _ ↦ 9}
    let U : Set (DemandParams 1) :=
      {DemandParams.single 10 1, DemandParams.single 3 (1 / 10),
        DemandParams.single (18 / 5) (1 / 5)}
    let R : (Fin 1 → ℝ) → DemandParams 1 → ℝ := fun p u ↦ linearRevenue u p
    P.Nonempty ∧ U.Nonempty ∧ IsCompact U ∧ (∀ p ∈ P, ContinuousOn (R p) U) ∧
      IsRandomizationProof (drpoParamValue (P : Set (Fin 1 → ℝ)) U R) (rrpoDiscreteValue P U R) ∧
      drpoParamValue (P : Set (Fin 1 → ℝ)) U R < minimaxParamValue P U R := by
  obtain ⟨hP, hU, hUc, hcont, -, -, -, -, -, -, -, hproof, -, hlt⟩ :=
    nonuniqueMinimizerCounterexample
  exact ⟨hP, hU, hUc, hcont, hproof, hlt⟩

/-- **Non-necessity of strong duality on finite `P` and `U`**: randomization-proofness does not
imply strong duality $Z^*_{\mathrm{DR}} = Z_{\mathrm{minimax}}$ even when both `P` and `U` are
nonempty finite sets and `R p` is continuous on `U` (`corollary:finite_Pcal_strong_duality`
converse fails in general). -/
theorem not_strongDuality_of_randomizationProof_discrete :
    ¬ (∀ (E Θ : Type) [TopologicalSpace Θ]
        (P : Finset E) (U : Set Θ) (R : E → Θ → ℝ),
        P.Nonempty → U.Nonempty → U.Finite →
        (∀ p ∈ P, ContinuousOn (R p) U) →
        IsRandomizationProof (drpoParamValue (P : Set E) U R) (rrpoDiscreteValue P U R) →
        drpoParamValue (P : Set E) U R = minimaxParamValue P U R) := by
  intro hall
  obtain ⟨hP, hU, -, hcont, hproof, hlt⟩ := strongDuality_counterexample_discrete
  have hU_fin : ({DemandParams.single 10 1, DemandParams.single 3 (1 / 10),
      DemandParams.single (18 / 5) (1 / 5)} : Set (DemandParams 1)).Finite :=
    ((Set.finite_singleton _).insert _).insert _
  exact hlt.ne (hall _ _ _ _ _ hP hU hU_fin hcont hproof)

end NonuniqueCounterexample

/-! ### Non-degenerate two-product (`I = 2`) witnesses -/

section TwoProductWitnesses

private lemma fin2_erase_zero : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
private lemma fin2_erase_one : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide

private lemma linearRevenue_fin2 (u : DemandParams 2) (p : Fin 2 → ℝ) :
    linearRevenue u p =
      p 0 * (u.alpha 0 - u.beta 0 * p 0 + u.gamma 0 1 * p 1) +
      p 1 * (u.alpha 1 - u.beta 1 * p 1 + u.gamma 1 0 * p 0) := by
  simp only [linearRevenue_def, revenue_def, Fin.sum_univ_two, linearDemand_def,
    fin2_erase_zero, fin2_erase_one, Finset.sum_singleton]

private lemma linearDemand_comb2 (u₀ u₁ : DemandParams 2) (t : ℝ) (p : Fin 2 → ℝ) (i : Fin 2) :
    linearDemand ((1 - t) • u₀ + t • u₁) p i =
      (1 - t) * linearDemand u₀ p i + t * linearDemand u₁ p i := by
  simp only [linearDemand_def, DemandParams.add_alpha, DemandParams.smul_alpha,
    DemandParams.add_beta, DemandParams.smul_beta, DemandParams.add_gamma,
    DemandParams.smul_gamma, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sub_mul,
    mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

private lemma linearRevenue_comb2 (u₀ u₁ : DemandParams 2) (t : ℝ) (p : Fin 2 → ℝ) :
    linearRevenue ((1 - t) • u₀ + t • u₁) p =
      (1 - t) * linearRevenue u₀ p + t * linearRevenue u₁ p := by
  simp only [linearRevenue_fin2, DemandParams.add_alpha, DemandParams.smul_alpha,
    DemandParams.add_beta, DemandParams.smul_beta, DemandParams.add_gamma,
    DemandParams.smul_gamma, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma seg2_nonempty (u₀ u₁ : DemandParams 2) :
    (Set.image (fun t : ℝ ↦ (1 - t) • u₀ + t • u₁) (Set.Icc 0 1)).Nonempty :=
  ⟨u₀, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩

private lemma seg2_isCompact (u₀ u₁ : DemandParams 2) :
    IsCompact (Set.image (fun t : ℝ ↦ (1 - t) • u₀ + t • u₁) (Set.Icc 0 1)) :=
  isCompact_Icc.image (((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const))

private lemma seg2_convex (u₀ u₁ : DemandParams 2) :
    Convex ℝ (Set.image (fun t : ℝ ↦ (1 - t) • u₀ + t • u₁) (Set.Icc 0 1)) := by
  rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ a b ha hb hab
  refine ⟨a * t₁ + b * t₂, ⟨by nlinarith [ht₁.1, ht₂.1], by nlinarith [ht₁.2, ht₂.2]⟩, ?_⟩
  ext i <;> simp only [DemandParams.add_alpha, DemandParams.smul_alpha, DemandParams.add_beta,
      DemandParams.smul_beta, DemandParams.add_gamma, DemandParams.smul_gamma, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
  · linear_combination -(u₀.alpha i) * hab
  · linear_combination -(u₀.beta i) * hab
  · linear_combination -(u₀.gamma i _) * hab

private lemma seg2_linearDemand_pos {P : Finset (Fin 2 → ℝ)} {u₀ u₁ : DemandParams 2}
    (hd₀ : ∀ p ∈ P, ∀ i, 0 < linearDemand u₀ p i)
    (hd₁ : ∀ p ∈ P, ∀ i, 0 < linearDemand u₁ p i) :
    ∀ p ∈ P, ∀ u ∈ Set.image (fun t : ℝ ↦ (1 - t) • u₀ + t • u₁) (Set.Icc 0 1), ∀ i,
      0 < linearDemand u p i := by
  rintro p hp _ ⟨t, ht, rfl⟩ i
  rw [linearDemand_comb2]
  by_cases ht0 : t = 0
  · subst ht0; simp [hd₀ p hp i]
  · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    nlinarith [ht.2, hd₀ p hp i, hd₁ p hp i]

private lemma sSup_pair_finset_eq {α : Type*} [DecidableEq α] {a b : α}
    (hP : ({a, b} : Finset α).Nonempty) {f : α → ℝ} {M : ℝ}
    (hM : f a = M ∨ f b = M) (ha : f a ≤ M) (hb : f b ≤ M) :
    sSup (f '' (({a, b} : Finset α) : Set α)) = M := by
  rw [sSup_image_finset_eq_sup' hP f]
  refine le_antisymm (Finset.sup'_le hP f fun x hx ↦ ?_) ?_
  · simp only [Finset.mem_insert,
    Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
  · rcases hM with h | h <;> exact h ▸ Finset.le_sup' f (by simp)

/-- **Non-degenerate two-product (`I = 2`) witness for
`randomizationProof_finite_Pcal_iff_of_compact`**:
on `P = {![1, 1], ![2, 1]}` and the compact convex segment `U` between
`u₀ = (![4, 4], ![1, 1], !![0, 1/2; 1/2, 0])` and `u₁ = (![5, 4], ![1, 1], !![0, 1/2; 1/2, 0])`,
linear demands are strictly positive throughout `P × U`, `Z^*_{DR} = Z^*_{RR} = 9`, and
`randomizationProof_finite_Pcal_iff_of_compact` yields an adversarial probability measure `Q` on `U`
with `∫ u : U, R p u.1 ∂Q ≤ Z^*_{DR}` for all `p ∈ P`. -/
theorem randomizationProof_finite_Pcal_two_product_witness :
    let p₁ : Fin 2 → ℝ := ![1, 1]
    let p₂ : Fin 2 → ℝ := ![2, 1]
    let P : Finset (Fin 2 → ℝ) := {p₁, p₂}
    let u₀ : DemandParams 2 := ⟨![4, 4], ![1, 1], !![0, 1 / 2; 1 / 2, 0]⟩
    let u₁ : DemandParams 2 := ⟨![5, 4], ![1, 1], !![0, 1 / 2; 1 / 2, 0]⟩
    let U : Set (DemandParams 2) :=
      Set.image (fun t : ℝ ↦ (1 - t) • u₀ + t • u₁) (Set.Icc 0 1)
    let R : (Fin 2 → ℝ) → DemandParams 2 → ℝ := fun p u ↦ linearRevenue u p
    p₁ ≠ p₂ ∧ u₀ ≠ u₁ ∧ P.Nonempty ∧ U.Nonempty ∧ IsCompact U ∧ Convex ℝ U ∧
      (∀ p ∈ P, ContinuousOn (R p) U) ∧
      (∀ p ∈ P, ∀ u ∈ U, ∀ i, 0 < linearDemand u p i) ∧
      drpoParamValue (P : Set (Fin 2 → ℝ)) U R = 9 ∧
      rrpoDiscreteValue P U R = 9 ∧
      IsRandomizationProof (drpoParamValue (P : Set (Fin 2 → ℝ)) U R) (rrpoDiscreteValue P U R) ∧
      ∃ Q : ProbabilityMeasure U,
        ∀ p ∈ P, (∫ u : U, R p u.1 ∂(Q : Measure U)) ≤
          drpoParamValue (P : Set (Fin 2 → ℝ)) U R := by
  intro p₁ p₂ P u₀ u₁ U R
  have hp12 : p₁ ≠ p₂ := fun h ↦ by have := congrFun h 0; norm_num [p₁, p₂] at this
  have hu01 : u₀ ≠ u₁ := fun h ↦ by
    have := congrArg (fun u : DemandParams 2 ↦ u.alpha 0) h; norm_num [u₀, u₁] at this
  have hP_ne : P.Nonempty := ⟨p₁, by simp [P]⟩
  have hU_ne : U.Nonempty := seg2_nonempty u₀ u₁
  have hU_comp : IsCompact U := seg2_isCompact u₀ u₁
  have hU_conv : Convex ℝ U := seg2_convex u₀ u₁
  have hu0_mem : u₀ ∈ U := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  have hcont : ∀ p ∈ P, ContinuousOn (R p) U := fun p _ ↦
    (continuous_linearRevenue.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hd_u0_pos : ∀ p ∈ P, ∀ i, 0 < linearDemand u₀ p i := fun p hp i ↦ by
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;>
      fin_cases i <;> simp [linearDemand_def, fin2_erase_zero, fin2_erase_one, u₀, p₁, p₂] <;>
      norm_num
  have hd_u1_pos : ∀ p ∈ P, ∀ i, 0 < linearDemand u₁ p i := fun p hp i ↦ by
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;>
      fin_cases i <;> simp [linearDemand_def, fin2_erase_zero, fin2_erase_one, u₁, p₁, p₂] <;>
      norm_num
  have hd_pos := seg2_linearDemand_pos hd_u0_pos hd_u1_pos
  have hR_u0_p1 : R p₁ u₀ = 7 := by dsimp [R]; rw [linearRevenue_fin2]; norm_num [u₀, p₁]
  have hR_u1_p1 : R p₁ u₁ = 8 := by dsimp [R]; rw [linearRevenue_fin2]; norm_num [u₁, p₁]
  have hR_u0_p2 : R p₂ u₀ = 9 := by dsimp [R]; rw [linearRevenue_fin2]; norm_num [u₀, p₂]
  have hR_u1_p2 : R p₂ u₁ = 11 := by dsimp [R]; rw [linearRevenue_fin2]; norm_num [u₁, p₂]
  have hR1_t : ∀ t : ℝ, R p₁ ((1 - t) • u₀ + t • u₁) = 7 + t := fun t ↦ by
    dsimp [R] at hR_u0_p1 hR_u1_p1 ⊢; rw [linearRevenue_comb2, hR_u0_p1, hR_u1_p1]; ring
  have hR2_t : ∀ t : ℝ, R p₂ ((1 - t) • u₀ + t • u₁) = 9 + 2 * t := fun t ↦ by
    dsimp [R] at hR_u0_p2 hR_u1_p2 ⊢; rw [linearRevenue_comb2, hR_u0_p2, hR_u1_p2]; ring
  have hInf1 : sInf ((fun u ↦ R p₁ u) '' U) = 7 := by
    refine le_antisymm (csInf_le ⟨7, ?_⟩ ⟨u₀, hu0_mem, hR_u0_p1⟩) (le_csInf (hU_ne.image _) ?_)
    · rintro _ ⟨_, ⟨t, ht, rfl⟩, h⟩; dsimp only at h; rw [← h, hR1_t]; linarith [ht.1]
    · rintro _ ⟨_, ⟨t, ht, rfl⟩, h⟩; dsimp only at h; rw [← h, hR1_t]; linarith [ht.1]
  have hInf2 : sInf ((fun u ↦ R p₂ u) '' U) = 9 := by
    refine le_antisymm (csInf_le ⟨9, ?_⟩ ⟨u₀, hu0_mem, hR_u0_p2⟩) (le_csInf (hU_ne.image _) ?_)
    · rintro _ ⟨_, ⟨t, ht, rfl⟩, h⟩; dsimp only at h; rw [← h, hR2_t]; linarith [ht.1]
    · rintro _ ⟨_, ⟨t, ht, rfl⟩, h⟩; dsimp only at h; rw [← h, hR2_t]; linarith [ht.1]
  have hDR : drpoParamValue (P : Set (Fin 2 → ℝ)) U R = 9 :=
    sSup_pair_finset_eq hP_ne (Or.inr hInf2) (by linarith) (by linarith)
  have hRR : rrpoDiscreteValue P U R = 9 := by
    refine le_antisymm ?_ (hDR ▸ drpoParamValue_le_rrpoDiscreteValue hP_ne U R)
    rw [rrpoDiscreteValue_def]
    obtain ⟨π₀, hπ₀⟩ := exists_simplexWeightOn_of_nonempty hP_ne
    refine csSup_le ⟨_, π₀, hπ₀, rfl⟩ fun _ ⟨π, hπ, h⟩ ↦ h ▸ ?_
    have hbddπ : BddBelow ((fun u ↦ ∑ p ∈ P, R p u * π p) '' U) :=
      ⟨0, fun _ ⟨u, hu, h'⟩ ↦ h' ▸ Finset.sum_nonneg fun p hp ↦ by
        have hp_nonneg : ∀ i, 0 ≤ p i := fun i ↦ by
          simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl <;> fin_cases i <;> norm_num [p₁, p₂]
        have hR_nn : 0 ≤ R p u := by
          dsimp [R]; rw [linearRevenue_def, revenue_def]
          exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp_nonneg i) (hd_pos p hp u hu i).le
        exact mul_nonneg hR_nn (hπ.1 p hp)⟩
    have hle := csInf_le hbddπ ⟨u₀, hu0_mem, rfl⟩
    have hsum : ∑ p ∈ P, R p u₀ * π p = 7 * π p₁ + 9 * π p₂ := by
      rw [Finset.sum_pair hp12, hR_u0_p1, hR_u0_p2]
    have hsumπ : π p₁ + π p₂ = 1 := by simpa [P, Finset.sum_pair hp12] using hπ.2
    have hπ1_nn : 0 ≤ π p₁ := hπ.1 p₁ (by simp [P])
    dsimp only at hle; linarith
  have hproof : IsRandomizationProof
      (drpoParamValue (P : Set (Fin 2 → ℝ)) U R) (rrpoDiscreteValue P U R) := by
    rw [isRandomizationProof_iff, hDR, hRR]
  exact ⟨hp12, hu01, hP_ne, hU_ne, hU_comp, hU_conv, hcont, hd_pos, hDR, hRR, hproof,
    (randomizationProof_finite_Pcal_iff_of_compact hP_ne hU_ne hU_comp hcont).mp hproof⟩

/-- **Non-degenerate two-product (`I = 2`) witness for
`randomizationReceptive_iff_not_mem_argmax_of_unique`**: on `P = {![1, 1], ![2, 1]}` and the
compact convex segment `U` between `u₀ = (![4, 4], ![1, 1], !![0, 1/2; 1/2, 0])` and
`u₁ = (![11/2, 4], ![19/8, 1], !![0, 1/2; 1/2, 0])`, linear demands are strictly positive throughout
`P × U`, `p₁` attains `Z^*_{DR} = 7` with unique worst-case minimizer `u₀`, `R p₁ u₀ = 7 < 9 =
R p₂ u₀`, and `randomizationReceptive_iff_not_mem_argmax_of_unique` certifies
`IsRandomizationReceptive`. -/
theorem randomizationReceptive_unique_minimizer_two_product_witness :
    let p₁ : Fin 2 → ℝ := ![1, 1]
    let p₂ : Fin 2 → ℝ := ![2, 1]
    let P : Finset (Fin 2 → ℝ) := {p₁, p₂}
    let u₀ : DemandParams 2 := ⟨![4, 4], ![1, 1], !![0, 1 / 2; 1 / 2, 0]⟩
    let u₁ : DemandParams 2 := ⟨![11 / 2, 4], ![19 / 8, 1], !![0, 1 / 2; 1 / 2, 0]⟩
    let U : Set (DemandParams 2) :=
      Set.image (fun t : ℝ ↦ (1 - t) • u₀ + t • u₁) (Set.Icc 0 1)
    let R : (Fin 2 → ℝ) → DemandParams 2 → ℝ := fun p u ↦ linearRevenue u p
    p₁ ≠ p₂ ∧ u₀ ≠ u₁ ∧ P.Nonempty ∧ U.Nonempty ∧ IsCompact U ∧ Convex ℝ U ∧
      (∀ p ∈ P, ContinuousOn (R p) U) ∧
      (∀ p ∈ P, ∀ u ∈ U, ∀ i, 0 < linearDemand u p i) ∧
      p₁ ∈ P ∧ u₀ ∈ U ∧
      sInf ((fun u ↦ R p₁ u) '' U) = drpoParamValue (P : Set (Fin 2 → ℝ)) U R ∧
      R p₁ u₀ = sInf ((fun u ↦ R p₁ u) '' U) ∧
      (∀ u ∈ U, R p₁ u = sInf ((fun v ↦ R p₁ v) '' U) → u = u₀) ∧
      R p₁ u₀ < R p₂ u₀ ∧
      IsRandomizationReceptive
        (drpoParamValue (P : Set (Fin 2 → ℝ)) U R) (rrpoDiscreteValue P U R) := by
  intro p₁ p₂ P u₀ u₁ U R
  have hp12 : p₁ ≠ p₂ := fun h ↦ by have := congrFun h 0; norm_num [p₁, p₂] at this
  have hu01 : u₀ ≠ u₁ := fun h ↦ by
    have := congrArg (fun u : DemandParams 2 ↦ u.alpha 0) h; norm_num [u₀, u₁] at this
  have hP_ne : P.Nonempty := ⟨p₁, by simp [P]⟩
  have hU_ne : U.Nonempty := seg2_nonempty u₀ u₁
  have hU_comp : IsCompact U := seg2_isCompact u₀ u₁
  have hU_conv : Convex ℝ U := seg2_convex u₀ u₁
  have hp1_mem : p₁ ∈ P := by simp [P]
  have hu0_mem : u₀ ∈ U := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  have hu1_mem : u₁ ∈ U := ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  have hcont : ∀ p ∈ P, ContinuousOn (R p) U := fun p _ ↦
    (continuous_linearRevenue.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hd_u0_pos : ∀ p ∈ P, ∀ i, 0 < linearDemand u₀ p i := fun p hp i ↦ by
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;>
      fin_cases i <;> simp [linearDemand_def, fin2_erase_zero, fin2_erase_one, u₀, p₁, p₂] <;>
      norm_num
  have hd_u1_pos : ∀ p ∈ P, ∀ i, 0 < linearDemand u₁ p i := fun p hp i ↦ by
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;>
      fin_cases i <;> simp [linearDemand_def, fin2_erase_zero, fin2_erase_one, u₁, p₁, p₂] <;>
      norm_num
  have hd_pos := seg2_linearDemand_pos hd_u0_pos hd_u1_pos
  have hR_u0_p1 : R p₁ u₀ = 7 := by dsimp [R]; rw [linearRevenue_fin2]; norm_num [u₀, p₁]
  have hR_u1_p1 : R p₁ u₁ = 57 / 8 := by dsimp [R]; rw [linearRevenue_fin2]; norm_num [u₁, p₁]
  have hR_u0_p2 : R p₂ u₀ = 9 := by dsimp [R]; rw [linearRevenue_fin2]; norm_num [u₀, p₂]
  have hR_u1_p2 : R p₂ u₁ = 13 / 2 := by dsimp [R]; rw [linearRevenue_fin2]; norm_num [u₁, p₂]
  have hR1_t : ∀ t : ℝ, R p₁ ((1 - t) • u₀ + t • u₁) = 7 + t / 8 := fun t ↦ by
    dsimp [R] at hR_u0_p1 hR_u1_p1 ⊢; rw [linearRevenue_comb2, hR_u0_p1, hR_u1_p1]; ring
  have hR2_t : ∀ t : ℝ, R p₂ ((1 - t) • u₀ + t • u₁) = 9 - 5 / 2 * t := fun t ↦ by
    dsimp [R] at hR_u0_p2 hR_u1_p2 ⊢; rw [linearRevenue_comb2, hR_u0_p2, hR_u1_p2]; ring
  have hInf1 : sInf ((fun u ↦ R p₁ u) '' U) = 7 := by
    refine le_antisymm (csInf_le ⟨7, ?_⟩ ⟨u₀, hu0_mem, hR_u0_p1⟩) (le_csInf (hU_ne.image _) ?_)
    · rintro _ ⟨_, ⟨t, ht, rfl⟩, h⟩; dsimp only at h; rw [← h, hR1_t]; linarith [ht.1]
    · rintro _ ⟨_, ⟨t, ht, rfl⟩, h⟩; dsimp only at h; rw [← h, hR1_t]; linarith [ht.1]
  have hInf2 : sInf ((fun u ↦ R p₂ u) '' U) = 13 / 2 := by
    refine le_antisymm (csInf_le ⟨13 / 2, ?_⟩ ⟨u₁, hu1_mem, hR_u1_p2⟩) (le_csInf (hU_ne.image _) ?_)
    · rintro _ ⟨_, ⟨t, ht, rfl⟩, h⟩; dsimp only at h; rw [← h, hR2_t]; linarith [ht.2]
    · rintro _ ⟨_, ⟨t, ht, rfl⟩, h⟩; dsimp only at h; rw [← h, hR2_t]; linarith [ht.2]
  have hDR : drpoParamValue (P : Set (Fin 2 → ℝ)) U R = 7 :=
    sSup_pair_finset_eq hP_ne (Or.inl hInf1) (by linarith) (by linarith)
  have hu_uniq : ∀ u ∈ U, R p₁ u = sInf ((fun v ↦ R p₁ v) '' U) → u = u₀ := by
    rintro _ ⟨t, _, rfl⟩ hval
    rw [hR1_t, hInf1] at hval
    have ht0 : t = 0 := by linarith
    subst ht0; simp
  have hnot_max : ¬ (∀ p ∈ P, R p u₀ ≤ R p₁ u₀) := fun hall ↦ by linarith [hall p₂ (by simp [P])]
  exact ⟨hp12, hu01, hP_ne, hU_ne, hU_comp, hU_conv, hcont, hd_pos, hp1_mem, hu0_mem,
    hInf1.trans hDR.symm, hR_u0_p1.trans hInf1.symm, hu_uniq, by linarith,
    (randomizationReceptive_iff_not_mem_argmax_of_unique hP_ne hU_ne hU_comp hcont hp1_mem
      (hInf1.trans hDR.symm) hu0_mem (hR_u0_p1.trans hInf1.symm) hu_uniq).mpr hnot_max⟩

end TwoProductWitnesses

end Papers.arxiv_2306_09659
