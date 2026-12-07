module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dat Thai Van, "A note on convergence in
   mean for $d$-dimensional arrays of random vectors in Hilbert spaces under the Ces\`{a}ro
   uniform integrability", arXiv:2207.11487 (v1), https://arxiv.org/abs/2207.11487. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RademacherMenshov
public import Mathlib.Topology.Bases
public import Papers.arxiv_2207_11487.Lattice

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Convergence in Mean for Maximal Partial Sums of $d$-Dimensional Arrays

This module formalizes Section 2 of Dat Thai Van (`arXiv:2207.11487`), establishing $L^p$
($0 < p < 1$) and $L^1$ ($p = 1$) convergence in mean for maximal partial sums of
$d$-dimensional arrays of Hilbert-space-valued random vectors under Cesàro uniform integrability:

1. **Maximal partial sum norm**: `Papers.arxiv_2207_11487.maxPartialNorm`, together with
   `maxPartialNorm_def`, `maxPartialNorm_nonneg`, `norm_sum_le_maxPartialNorm`,
   `maxPartialNorm_le_sum_norm`, `maxPartialNorm_add_le`, `aestronglyMeasurable_maxPartialNorm`,
   and `measurable_maxPartialNorm`.
2. **$L^p$ convergence for $0 < p < 1$**:
   `Papers.arxiv_2207_11487.theorem21_of_aestronglyMeasurable`,
   `Papers.arxiv_2207_11487.theorem21`, and `Papers.arxiv_2207_11487.theorem21_eLpNorm`,
   showing that without any dependence assumption, Cesàro uniform integrability of
   $\{\|X_{\mathbf{n}}\|^p\}$ implies
   $\bigl(\max_{\mathbf{1} \prec \mathbf{k} \prec \mathbf{n}} \|\sum_{\mathbf{i} \prec \mathbf{k}}
   X_{\mathbf{i}}\|\bigr) / |\mathbf{n}|^{1/p} \to 0$ in $L^p$ as $|\mathbf{n}| \to \infty$.
3. **Multidimensional Rademacher–Menshov $L^2$ maximal inequality on $\mathbb{Z}^d_+$**:
   `Papers.arxiv_2207_11487.lemma24` and `Papers.arxiv_2207_11487.lemma24_lintegral`.
4. **$L^1$ convergence for pairwise independent arrays**:
   `Papers.arxiv_2207_11487.theorem22_of_aestronglyMeasurable`,
   `Papers.arxiv_2207_11487.theorem22`, and `Papers.arxiv_2207_11487.theorem22_eLpNorm`,
   showing that for pairwise independent arrays with Cesàro uniformly integrable norms
   $\{\|X_{\mathbf{n}}\|\}$,
   $\bigl(\max_{\mathbf{1} \prec \mathbf{k} \prec \mathbf{n}} \|\sum_{\mathbf{i} \prec \mathbf{k}}
   (X_{\mathbf{i}} - \mathbb{E} X_{\mathbf{i}})\|\bigr) / |\mathbf{n}| \to 0$ in $L^1$ as
   $|\mathbf{n}| \to \infty$.

## Main declarations

* `Papers.arxiv_2207_11487.maxPartialNorm`, `maxPartialNorm_def`, `maxPartialNorm_nonneg`,
  `norm_sum_le_maxPartialNorm`, `maxPartialNorm_le_sum_norm`, `maxPartialNorm_add_le`,
  `aestronglyMeasurable_maxPartialNorm`, `measurable_maxPartialNorm`.
* `Papers.arxiv_2207_11487.theorem21_of_aestronglyMeasurable`,
  `Papers.arxiv_2207_11487.theorem21`, `Papers.arxiv_2207_11487.theorem21_eLpNorm`.
* `Papers.arxiv_2207_11487.lemma24`, `Papers.arxiv_2207_11487.lemma24_lintegral`.
* `Papers.arxiv_2207_11487.theorem22_of_aestronglyMeasurable`,
  `Papers.arxiv_2207_11487.theorem22`, `Papers.arxiv_2207_11487.theorem22_eLpNorm`.

## Source correspondence

Cites `Dat.tex` (`arXiv:2207.11487`, Section 2):
* Section 2 (maximal partial sum norm): `maxPartialNorm`, `maxPartialNorm_def`,
  `maxPartialNorm_nonneg`, `norm_sum_le_maxPartialNorm`, `maxPartialNorm_le_sum_norm`,
  `maxPartialNorm_add_le`, `aestronglyMeasurable_maxPartialNorm`, `measurable_maxPartialNorm`.
* Section 2, Theorem : `theorem21_of_aestronglyMeasurable`, `theorem21`,
  `theorem21_eLpNorm`.
* Section 2, Lemma : `lemma24`, `lemma24_lintegral`.
* Section 2, Theorem : `theorem22_of_aestronglyMeasurable`, `theorem22`,
  `theorem22_eLpNorm`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_11487

open Filter Finset MeasureTheory TopologicalSpace
open scoped ENNReal ProbabilityTheory RealInnerProductSpace Topology

/-! ### Maximal partial sum norm -/

/-- The maximal partial sum norm
$\max_{\mathbf{1} \prec \mathbf{k} \prec \mathbf{n}}
\bigl\|\sum_{\mathbf{i} \prec \mathbf{k}} X_{\mathbf{i}}(\omega)\bigr\|$
over prefix boxes in `Lattice d`. -/
noncomputable def maxPartialNorm {Ω H : Type*} [NormedAddCommGroup H] {d : ℕ}
    (X : Lattice d → Ω → H) (n : Lattice d) (ω : Ω) : ℝ :=
  (latticeIic n).sup' (latticeIic_nonempty n) fun k ↦ ‖∑ i ∈ latticeIic k, X i ω‖

/-- Definitional unfolding of `maxPartialNorm`. -/
theorem maxPartialNorm_def {Ω H : Type*} [NormedAddCommGroup H] {d : ℕ}
    (X : Lattice d → Ω → H) (n : Lattice d) (ω : Ω) :
    maxPartialNorm X n ω =
      (latticeIic n).sup' (latticeIic_nonempty n) fun k ↦ ‖∑ i ∈ latticeIic k, X i ω‖ :=
  rfl

/-- Nonnegativity of `maxPartialNorm`. -/
theorem maxPartialNorm_nonneg {Ω H : Type*} [NormedAddCommGroup H] {d : ℕ}
    (X : Lattice d → Ω → H) (n : Lattice d) (ω : Ω) :
    0 ≤ maxPartialNorm X n ω := by
  rw [maxPartialNorm_def]
  exact le_trans (norm_nonneg _)
    (Finset.le_sup' (fun k ↦ ‖∑ i ∈ latticeIic k, X i ω‖) (self_mem_latticeIic n))

/-- Every prefix partial sum norm `‖∑ i ∈ latticeIic k, X i ω‖` for `k ≤ n` is bounded above by
`maxPartialNorm X n ω`. -/
theorem norm_sum_le_maxPartialNorm {Ω H : Type*} [NormedAddCommGroup H] {d : ℕ}
    (X : Lattice d → Ω → H) {k n : Lattice d} (hk : k ≤ n) (ω : Ω) :
    ‖∑ i ∈ latticeIic k, X i ω‖ ≤ maxPartialNorm X n ω := by
  rw [maxPartialNorm_def]
  exact Finset.le_sup' (fun j ↦ ‖∑ i ∈ latticeIic j, X i ω‖) (mem_latticeIic.mpr hk)

/-- Pointwise bound of `maxPartialNorm X n ω` by the sum of norms `∑ i ∈ latticeIic n, ‖X i ω‖`. -/
theorem maxPartialNorm_le_sum_norm {Ω H : Type*} [NormedAddCommGroup H] {d : ℕ}
    (X : Lattice d → Ω → H) (n : Lattice d) (ω : Ω) :
    maxPartialNorm X n ω ≤ ∑ i ∈ latticeIic n, ‖X i ω‖ := by
  rw [maxPartialNorm_def]
  refine Finset.sup'_le _ _ fun k hk ↦ ?_
  refine (norm_sum_le (latticeIic k) fun i ↦ X i ω).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (latticeIic_mono (mem_latticeIic.mp hk)) fun _ _ _ ↦ norm_nonneg _

/-- Subadditivity (triangle inequality) of `maxPartialNorm`. -/
theorem maxPartialNorm_add_le {Ω H : Type*} [NormedAddCommGroup H] {d : ℕ}
    (X Y : Lattice d → Ω → H) (n : Lattice d) (ω : Ω) :
    maxPartialNorm (fun i ω' ↦ X i ω' + Y i ω') n ω ≤
      maxPartialNorm X n ω + maxPartialNorm Y n ω := by
  rw [maxPartialNorm_def]
  refine Finset.sup'_le _ _ fun k hk ↦ ?_
  rw [Finset.sum_add_distrib]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_sum_le_maxPartialNorm X (mem_latticeIic.mp hk) ω)
      (norm_sum_le_maxPartialNorm Y (mem_latticeIic.mp hk) ω))

private lemma aestronglyMeasurable_finset_sup' {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} (s : Finset ι) (hs : s.Nonempty) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) :
    AEStronglyMeasurable (fun ω ↦ s.sup' hs fun i ↦ f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a t ha ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hf a (Finset.mem_singleton_self a)
    · have hfa : AEStronglyMeasurable (f a) μ := hf a (Finset.mem_insert_self a t)
      have hft : AEStronglyMeasurable (fun ω ↦ t.sup' ht fun i ↦ f i ω) μ :=
        ih ht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have heq : (fun ω ↦ (insert a t).sup' hs fun i ↦ f i ω) =
          fun ω ↦ f a ω ⊔ t.sup' ht fun i ↦ f i ω := by
        ext ω
        exact Finset.sup'_insert (b := a) ht (fun i ↦ f i ω)
      rw [heq]
      exact hfa.sup hft

private lemma measurable_finset_sup' {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    (s : Finset ι) (hs : s.Nonempty) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun ω ↦ s.sup' hs fun i ↦ f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a t ha ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hf a (Finset.mem_singleton_self a)
    · have hfa : Measurable (f a) := hf a (Finset.mem_insert_self a t)
      have hft : Measurable (fun ω ↦ t.sup' ht fun i ↦ f i ω) :=
        ih ht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have heq : (fun ω ↦ (insert a t).sup' hs fun i ↦ f i ω) =
          fun ω ↦ f a ω ⊔ t.sup' ht fun i ↦ f i ω := by
        ext ω
        exact Finset.sup'_insert (b := a) ht (fun i ↦ f i ω)
      rw [heq]
      exact hfa.sup hft

/-- Almost-everywhere strong measurability of `maxPartialNorm X n`. -/
theorem aestronglyMeasurable_maxPartialNorm {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [NormedAddCommGroup H] {d : ℕ} {X : Lattice d → Ω → H}
    (hX : ∀ i, AEStronglyMeasurable (X i) μ) (n : Lattice d) :
    AEStronglyMeasurable (maxPartialNorm X n) μ := by
  rw [funext (maxPartialNorm_def X n)]
  exact aestronglyMeasurable_finset_sup' (latticeIic n) (latticeIic_nonempty n)
    (fun k ω ↦ ‖∑ i ∈ latticeIic k, X i ω‖)
    fun k _ ↦ continuous_norm.comp_aestronglyMeasurable
      (Finset.aestronglyMeasurable_fun_sum (latticeIic k) fun i _ ↦ hX i)

/-- Measurability of `maxPartialNorm X n` for measurable random vectors in a separable Hilbert or
Banach space. -/
theorem measurable_maxPartialNorm {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    {d : ℕ} {X : Lattice d → Ω → H} (hX : ∀ i, Measurable (X i)) (n : Lattice d) :
    Measurable (maxPartialNorm X n) := by
  have : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  rw [funext (maxPartialNorm_def X n)]
  exact measurable_finset_sup' (latticeIic n) (latticeIic_nonempty n)
    (fun k ω ↦ ‖∑ i ∈ latticeIic k, X i ω‖)
    fun k _ ↦ continuous_norm.measurable.comp
      (Finset.measurable_sum (latticeIic k) fun i _ ↦ hX i)

/-! ### Elementary analytic helpers -/

private lemma rpow_sum_le_sum_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∑ i ∈ s, f i) ^ p ≤ ∑ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hp0.ne']
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have ht0 : 0 ≤ ∑ i ∈ t, f i :=
      Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd : (f a + ∑ i ∈ t, f i) ^ p ≤ f a ^ p + (∑ i ∈ t, f i) ^ p :=
      Real.rpow_add_le_add_rpow ha0 ht0 hp0.le hp1
    exact hadd.trans (add_le_add le_rfl (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma rpow_div_rpow_inv {x N p : ℝ} (hx : 0 ≤ x) (hN : 0 < N) (hp : p ≠ 0) :
    (x / N ^ (1 / p)) ^ p = N⁻¹ * x ^ p := by
  rw [Real.div_rpow hx (Real.rpow_nonneg hN.le _), ← Real.rpow_mul hN.le,
    one_div_mul_cancel hp, Real.rpow_one, div_eq_inv_mul]

private lemma sq_integral_le_integral_sq {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf1 : Integrable f μ) (hf2 : Integrable (fun ω ↦ f ω ^ 2) μ) :
    (∫ ω, f ω ∂μ) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂μ := by
  let c : ℝ := ∫ ω, f ω ∂μ
  have hnonneg : 0 ≤ ∫ ω, (f ω - c) ^ 2 ∂μ :=
    integral_nonneg fun ω ↦ sq_nonneg (f ω - c)
  have hexpand : (fun ω ↦ (f ω - c) ^ 2) = fun ω ↦ f ω ^ 2 + ((-2 * c) * f ω + c ^ 2) := by
    ext ω
    ring
  have hint_lin : Integrable (fun ω ↦ (-2 * c) * f ω + c ^ 2) μ :=
    (hf1.const_mul (-2 * c)).add (integrable_const (c ^ 2))
  rw [hexpand, integral_add hf2 hint_lin,
    integral_add (hf1.const_mul (-2 * c)) (integrable_const (c ^ 2)),
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at hnonneg
  change 0 ≤ (∫ ω, f ω ^ 2 ∂μ) + (-2 * c * c + c ^ 2) at hnonneg
  change c ^ 2 ≤ ∫ ω, f ω ^ 2 ∂μ
  linarith

/-! ### Theorem 2.1: $L^p$ convergence for $0 < p < 1$ -/

/-- $L^p$ convergence in mean ($0 < p < 1$) for maximal partial sums of `AEStronglyMeasurable`
$d$-dimensional arrays under Cesàro uniform integrability of $\{\|X_{\mathbf{n}}\|^p\}$, without any
dependence assumption. -/
theorem theorem21_of_aestronglyMeasurable {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup H]
    {d : ℕ} (hd : 0 < d) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {X : Lattice d → Ω → H} (hX : ∀ n, AEStronglyMeasurable (X n) μ)
    (hCUI : CesaroUniformIntegrable (fun n ω ↦ ‖X n ω‖ ^ p) μ) :
    (∀ n : Lattice d,
      Integrable (fun ω ↦ (maxPartialNorm X n ω / ((latticeNorm n : ℕ) : ℝ) ^ (1 / p)) ^ p) μ) ∧
    Tendsto
      (fun n : Lattice d ↦
        ∫ ω, (maxPartialNorm X n ω / ((latticeNorm n : ℕ) : ℝ) ^ (1 / p)) ^ p ∂μ)
      (latticeAtTop d) (𝓝 0) := by
  have hW_meas : ∀ n, AEStronglyMeasurable (fun ω ↦ ‖X n ω‖ ^ p) μ := fun n ↦
    (continuous_id.rpow_const fun _ ↦ Or.inr hp0.le).comp_aestronglyMeasurable (hX n).norm
  have hW_int : ∀ n, Integrable (fun ω ↦ ‖X n ω‖ ^ p) μ := hCUI.integrable hW_meas
  have hint_all : ∀ n : Lattice d,
      Integrable
        (fun ω ↦ (maxPartialNorm X n ω / ((latticeNorm n : ℕ) : ℝ) ^ (1 / p)) ^ p) μ := by
    intro n
    let N : ℝ := (latticeNorm n : ℕ)
    have hN : 0 < N := Nat.cast_pos.mpr (latticeNorm_pos n)
    have hmeas : AEStronglyMeasurable
        (fun ω ↦ (maxPartialNorm X n ω / N ^ (1 / p)) ^ p) μ :=
      (continuous_id.rpow_const fun _ ↦ Or.inr hp0.le).comp_aestronglyMeasurable
        ((continuous_id.div_const _).comp_aestronglyMeasurable
          (aestronglyMeasurable_maxPartialNorm hX n))
    have hrhs_int : Integrable (fun ω ↦ N⁻¹ * ∑ i ∈ latticeIic n, ‖X i ω‖ ^ p) μ :=
      (integrable_finsetSum (latticeIic n) fun i _ ↦ hW_int i).const_mul N⁻¹
    refine hrhs_int.mono' hmeas (ae_of_all μ fun ω ↦ ?_)
    have hnn : 0 ≤ (maxPartialNorm X n ω / N ^ (1 / p)) ^ p :=
      Real.rpow_nonneg (div_nonneg (maxPartialNorm_nonneg X n ω) (Real.rpow_nonneg hN.le _)) p
    rw [Real.norm_of_nonneg hnn, rpow_div_rpow_inv (maxPartialNorm_nonneg X n ω) hN hp0.ne']
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hN.le)
    have h1 : maxPartialNorm X n ω ^ p ≤ (∑ i ∈ latticeIic n, ‖X i ω‖) ^ p :=
      Real.rpow_le_rpow (maxPartialNorm_nonneg X n ω) (maxPartialNorm_le_sum_norm X n ω) hp0.le
    exact h1.trans (rpow_sum_le_sum_rpow (latticeIic n) (fun i ↦ ‖X i ω‖)
      (fun _ _ ↦ norm_nonneg _) hp0 hp1.le)
  refine ⟨hint_all, ?_⟩
  rw [tendsto_latticeAtTop_nhds_zero_iff]
  intro ε hε
  obtain ⟨b, hb, hb_bound⟩ :=
    (cesaroUniformIntegrable_iff_real hW_meas hW_int).mp hCUI (ε / 2) (half_pos hε)
  let a : ℝ := b ^ (1 / p)
  have ha : 0 < a := Real.rpow_pos_of_pos hb _
  have hap : a ^ p = b := by
    rw [← Real.rpow_mul hb.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  obtain ⟨K, hK⟩ := exists_nat_gt (max (1 : ℝ) ((2 * b / ε) ^ (1 / (1 - p))))
  have hK_pow : (2 * b / ε) ^ (1 / (1 - p)) < (K : ℝ) := lt_of_le_of_lt (le_max_right _ _) hK
  refine ⟨K ^ d, fun n hn ↦ ?_⟩
  let N : ℝ := (latticeNorm n : ℕ)
  have hN : 0 < N := Nat.cast_pos.mpr (latticeNorm_pos n)
  have hKN : (K : ℝ) ≤ N := by
    have hKd : K ≤ K ^ d := Nat.le_self_pow hd.ne' K
    dsimp only [N]
    exact_mod_cast (hKd.trans hn)
  have hN_pow_gt : 2 * b / ε < N ^ (1 - p) := by
    have hlt_pow : ((2 * b / ε) ^ (1 / (1 - p))) ^ (1 - p) < N ^ (1 - p) :=
      Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) (hK_pow.trans_le hKN) h1p
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel h1p.ne', Real.rpow_one] at hlt_pow
  have hN1p_pos : 0 < N ^ (1 - p) := Real.rpow_pos_of_pos hN _
  have htail_small : b / N ^ (1 - p) < ε / 2 := by
    rw [div_lt_div_iff₀ hN1p_pos (by norm_num)]
    have hmul : 2 * b < N ^ (1 - p) * ε := (div_lt_iff₀ hε).mp hN_pow_gt
    linarith
  let Y : Lattice d → Ω → H := fun i ω ↦ if a < ‖X i ω‖ then X i ω else 0
  let Z : Lattice d → Ω → H := fun i ω ↦ if ‖X i ω‖ ≤ a then X i ω else 0
  have hXYZ : ∀ i ω, X i ω = Y i ω + Z i ω := by
    intro i ω
    by_cases hω : a < ‖X i ω‖
    · simp [Y, Z, hω, not_le.mpr hω]
    · simp [Y, Z, hω, le_of_not_gt hω]
  have hYp_eq : ∀ i ω,
      ‖Y i ω‖ ^ p = |‖X i ω‖ ^ p| * Set.indicator (Set.Ioi b) 1 |‖X i ω‖ ^ p| := by
    intro i ω
    have hxp_nn : 0 ≤ ‖X i ω‖ ^ p := Real.rpow_nonneg (norm_nonneg _) p
    rw [abs_of_nonneg hxp_nn]
    by_cases hω : a < ‖X i ω‖
    · have hb_lt : b < ‖X i ω‖ ^ p := by
        rw [← hap]
        exact Real.rpow_lt_rpow ha.le hω hp0
      have hmem : ‖X i ω‖ ^ p ∈ Set.Ioi b := hb_lt
      simp [Y, hω, hmem]
    · have hb_le : ‖X i ω‖ ^ p ≤ b := by
        rw [← hap]
        exact Real.rpow_le_rpow (norm_nonneg _) (le_of_not_gt hω) hp0.le
      have hnmem : ‖X i ω‖ ^ p ∉ Set.Ioi b := not_lt.mpr hb_le
      simp [Y, hω, hnmem, Real.zero_rpow hp0.ne']
  have hYp_int : ∀ i, Integrable (fun ω ↦ ‖Y i ω‖ ^ p) μ := by
    intro i
    have hY_meas : AEStronglyMeasurable (Y i) μ := by
      have heq : Y i = {ω | a < ‖X i ω‖}.indicator (X i) := by
        ext ω
        by_cases hω : a < ‖X i ω‖ <;> simp [Y, hω]
      rw [heq]
      exact (hX i).indicator₀ (nullMeasurableSet_lt aemeasurable_const (hX i).norm.aemeasurable)
    have hYp_meas : AEStronglyMeasurable (fun ω ↦ ‖Y i ω‖ ^ p) μ :=
      (continuous_id.rpow_const fun _ ↦ Or.inr hp0.le).comp_aestronglyMeasurable hY_meas.norm
    refine (hW_int i).mono' hYp_meas (ae_of_all μ fun ω ↦ ?_)
    have hnn : 0 ≤ ‖Y i ω‖ ^ p := Real.rpow_nonneg (norm_nonneg _) p
    rw [Real.norm_of_nonneg hnn]
    by_cases hω : a < ‖X i ω‖
    · simp only [Y, hω, ↓reduceIte, le_refl]
    · simp only [Y, hω, ↓reduceIte, norm_zero, Real.zero_rpow hp0.ne']
      exact Real.rpow_nonneg (norm_nonneg _) p
  have hZ_bound : ∀ i ω, ‖Z i ω‖ ≤ a := by
    intro i ω
    by_cases hω : ‖X i ω‖ ≤ a
    · simp [Z, hω]
    · simp [Z, hω, ha.le]
  have hpt : ∀ ω, maxPartialNorm X n ω ^ p ≤ (∑ i ∈ latticeIic n, ‖Y i ω‖ ^ p) + N ^ p * b := by
    intro ω
    have hX_eq : maxPartialNorm X n ω =
        maxPartialNorm (fun i ω' ↦ Y i ω' + Z i ω') n ω := by
      simp_rw [← hXYZ]
    have h1 : maxPartialNorm X n ω ≤ maxPartialNorm Y n ω + maxPartialNorm Z n ω :=
      hX_eq ▸ maxPartialNorm_add_le Y Z n ω
    have h2 : maxPartialNorm X n ω ^ p ≤ (maxPartialNorm Y n ω + maxPartialNorm Z n ω) ^ p :=
      Real.rpow_le_rpow (maxPartialNorm_nonneg X n ω) h1 hp0.le
    have h3 : (maxPartialNorm Y n ω + maxPartialNorm Z n ω) ^ p ≤
        maxPartialNorm Y n ω ^ p + maxPartialNorm Z n ω ^ p :=
      Real.rpow_add_le_add_rpow (maxPartialNorm_nonneg Y n ω) (maxPartialNorm_nonneg Z n ω)
        hp0.le hp1.le
    have hY_part : maxPartialNorm Y n ω ^ p ≤ ∑ i ∈ latticeIic n, ‖Y i ω‖ ^ p := by
      have hY1 : maxPartialNorm Y n ω ^ p ≤ (∑ i ∈ latticeIic n, ‖Y i ω‖) ^ p :=
        Real.rpow_le_rpow (maxPartialNorm_nonneg Y n ω) (maxPartialNorm_le_sum_norm Y n ω) hp0.le
      exact hY1.trans (rpow_sum_le_sum_rpow (latticeIic n) (fun i ↦ ‖Y i ω‖)
        (fun _ _ ↦ norm_nonneg _) hp0 hp1.le)
    have hZ_part : maxPartialNorm Z n ω ^ p ≤ N ^ p * b := by
      have hZ_sum : maxPartialNorm Z n ω ≤ N * a := by
        calc
          maxPartialNorm Z n ω ≤ ∑ i ∈ latticeIic n, ‖Z i ω‖ := maxPartialNorm_le_sum_norm Z n ω
          _ ≤ ∑ _i ∈ latticeIic n, a := Finset.sum_le_sum fun i _ ↦ hZ_bound i ω
          _ = ((latticeIic n).card : ℝ) * a := by simp
          _ = N * a := by rw [card_latticeIic]
      have hZ1 : maxPartialNorm Z n ω ^ p ≤ (N * a) ^ p :=
        Real.rpow_le_rpow (maxPartialNorm_nonneg Z n ω) hZ_sum hp0.le
      rwa [Real.mul_rpow hN.le ha.le, hap] at hZ1
    exact (h2.trans h3).trans (add_le_add hY_part hZ_part)
  have hsumY_int : Integrable (fun ω ↦ ∑ i ∈ latticeIic n, ‖Y i ω‖ ^ p) μ :=
    integrable_finsetSum (latticeIic n) fun i _ ↦ hYp_int i
  have hmaxX_int : Integrable (fun ω ↦ maxPartialNorm X n ω ^ p) μ := by
    have heq : (fun ω ↦ maxPartialNorm X n ω ^ p) =
        fun ω ↦ N * (maxPartialNorm X n ω / N ^ (1 / p)) ^ p := by
      ext ω
      rw [rpow_div_rpow_inv (maxPartialNorm_nonneg X n ω) hN hp0.ne',
        ← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul]
    rw [heq]
    exact (hint_all n).const_mul N
  have hint_le : ∫ ω, maxPartialNorm X n ω ^ p ∂μ ≤
      (∑ i ∈ latticeIic n, ∫ ω, ‖Y i ω‖ ^ p ∂μ) + N ^ p * b := by
    have hrhs_int : Integrable (fun ω ↦ (∑ i ∈ latticeIic n, ‖Y i ω‖ ^ p) + N ^ p * b) μ :=
      hsumY_int.add (integrable_const _)
    have hmono := integral_mono hmaxX_int hrhs_int hpt
    rw [integral_add hsumY_int (integrable_const _),
      integral_finsetSum (latticeIic n) fun i _ ↦ hYp_int i,
      integral_const, probReal_univ, smul_eq_mul, one_mul] at hmono
    exact hmono
  have hval_nonneg : 0 ≤ ∫ ω, (maxPartialNorm X n ω / N ^ (1 / p)) ^ p ∂μ :=
    integral_nonneg fun ω ↦
      Real.rpow_nonneg (div_nonneg (maxPartialNorm_nonneg X n ω) (Real.rpow_nonneg hN.le _)) p
  rw [Real.norm_of_nonneg hval_nonneg]
  have heq_int : ∫ ω, (maxPartialNorm X n ω / N ^ (1 / p)) ^ p ∂μ =
      N⁻¹ * ∫ ω, maxPartialNorm X n ω ^ p ∂μ := by
    have heq_fn : (fun ω ↦ (maxPartialNorm X n ω / N ^ (1 / p)) ^ p) =
        fun ω ↦ N⁻¹ * maxPartialNorm X n ω ^ p := by
      ext ω
      exact rpow_div_rpow_inv (maxPartialNorm_nonneg X n ω) hN hp0.ne'
    rw [heq_fn, integral_const_mul]
  rw [heq_int]
  have hfirst_term : N⁻¹ * ∑ i ∈ latticeIic n, ∫ ω, ‖Y i ω‖ ^ p ∂μ < ε / 2 := by
    simp_rw [hYp_eq]
    exact hb_bound n
  have hsecond_eq : N⁻¹ * (N ^ p * b) = b / N ^ (1 - p) := by
    have hpow : N⁻¹ * N ^ p = (N ^ (1 - p))⁻¹ := by
      rw [← Real.rpow_neg_one N, ← Real.rpow_add hN, ← Real.rpow_neg hN.le]
      congr 1
      ring
    rw [← mul_assoc, hpow, div_eq_inv_mul, mul_comm]
  calc
    N⁻¹ * ∫ ω, maxPartialNorm X n ω ^ p ∂μ
        ≤ N⁻¹ * ((∑ i ∈ latticeIic n, ∫ ω, ‖Y i ω‖ ^ p ∂μ) + N ^ p * b) :=
      mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hN.le)
    _ = (N⁻¹ * ∑ i ∈ latticeIic n, ∫ ω, ‖Y i ω‖ ^ p ∂μ) + N⁻¹ * (N ^ p * b) := by ring
    _ = (N⁻¹ * ∑ i ∈ latticeIic n, ∫ ω, ‖Y i ω‖ ^ p ∂μ) + b / N ^ (1 - p) := by rw [hsecond_eq]
    _ < ε / 2 + ε / 2 := add_lt_add hfirst_term htail_small
    _ = ε := add_halves ε

/-- **Theorem 2.1 (`arXiv:2207.11487`)**: Let $0 < p < 1$ and let
$\{X_{\mathbf{n}}, \mathbf{n} \in \mathbb{Z}^d_+\}$ be a $d$-dimensional array of
$\mathcal{H}$-valued random vectors. If $\{\|X_{\mathbf{n}}\|^p, \mathbf{n} \in \mathbb{Z}^d_+\}$
is uniformly integrable in the Cesàro sense, then
$\bigl(\max_{\mathbf{1} \prec \mathbf{k} \prec \mathbf{n}}
\bigl\|\sum_{\mathbf{i} \prec \mathbf{k}} X_{\mathbf{i}}\bigr\|\bigr) / |\mathbf{n}|^{1/p} \to 0$
in $L^p$ as $|\mathbf{n}| \to \infty$. -/
theorem theorem21 {Ω H : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup H]
    [CompleteSpace H] [SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    {d : ℕ} (hd : 0 < d) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {X : Lattice d → Ω → H} (hX : ∀ n, Measurable (X n))
    (hCUI : CesaroUniformIntegrable (fun n ω ↦ ‖X n ω‖ ^ p) μ) :
    (∀ n : Lattice d,
      Integrable (fun ω ↦ (maxPartialNorm X n ω / ((latticeNorm n : ℕ) : ℝ) ^ (1 / p)) ^ p) μ) ∧
    Tendsto
      (fun n : Lattice d ↦
        ∫ ω, (maxPartialNorm X n ω / ((latticeNorm n : ℕ) : ℝ) ^ (1 / p)) ^ p ∂μ)
      (latticeAtTop d) (𝓝 0) :=
  theorem21_of_aestronglyMeasurable hd hp0 hp1 (fun n ↦ (hX n).aestronglyMeasurable) hCUI

/-- `eLpNorm` formulation of Theorem 2.1 (`arXiv:2207.11487`). -/
theorem theorem21_eLpNorm {Ω H : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup H]
    [CompleteSpace H] [SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    {d : ℕ} (hd : 0 < d) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {X : Lattice d → Ω → H} (hX : ∀ n, Measurable (X n))
    (hCUI : CesaroUniformIntegrable (fun n ω ↦ ‖X n ω‖ ^ p) μ) :
    Tendsto
      (fun n : Lattice d ↦
        eLpNorm (fun ω ↦ maxPartialNorm X n ω / ((latticeNorm n : ℕ) : ℝ) ^ (1 / p))
          (ENNReal.ofReal p) μ)
      (latticeAtTop d) (𝓝 0) := by
  obtain ⟨hint, htend⟩ := theorem21 hd hp0 hp1 hX hCUI
  have hq0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp0
  have hqt : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hnorm_eq : ∀ n : Lattice d,
      eLpNorm (fun ω ↦ maxPartialNorm X n ω / ((latticeNorm n : ℕ) : ℝ) ^ (1 / p))
        (ENNReal.ofReal p) μ =
      (ENNReal.ofReal
        (∫ ω, (maxPartialNorm X n ω / ((latticeNorm n : ℕ) : ℝ) ^ (1 / p)) ^ p ∂μ)) ^
          (1 / p) := by
    intro n
    let f : Ω → ℝ := fun ω ↦ maxPartialNorm X n ω / ((latticeNorm n : ℕ) : ℝ) ^ (1 / p)
    have hf_meas : AEStronglyMeasurable f μ :=
      (continuous_id.div_const _).comp_aestronglyMeasurable
        (aestronglyMeasurable_maxPartialNorm (fun m ↦ (hX m).aestronglyMeasurable) n)
    have hf_nn : ∀ ω, 0 ≤ f ω := fun ω ↦
      div_nonneg (maxPartialNorm_nonneg X n ω) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqt hf_meas, ENNReal.toReal_ofReal hp0.le]
    have hfun_eq : (fun ω ↦ ‖f ω‖ₑ ^ p) = fun ω ↦ ENNReal.ofReal (f ω ^ p) := by
      ext ω
      rw [← ofReal_norm (f ω), Real.norm_of_nonneg (hf_nn ω),
        ← ENNReal.ofReal_rpow_of_nonneg (hf_nn ω) hp0.le]
    rw [hfun_eq, ← ofReal_integral_eq_lintegral_ofReal (hint n)
      (ae_of_all μ fun ω ↦ Real.rpow_nonneg (hf_nn ω) p)]
  simp_rw [hnorm_eq]
  have hcont : ContinuousAt (fun x : ℝ≥0∞ ↦ x ^ (1 / p)) 0 :=
    ENNReal.continuous_rpow_const.continuousAt
  have hzero : (0 : ℝ≥0∞) ^ (1 / p) = 0 :=
    ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp0)
  have htend' : Tendsto
      (fun n : Lattice d ↦ ENNReal.ofReal
        (∫ ω, (maxPartialNorm X n ω / ((latticeNorm n : ℕ) : ℝ) ^ (1 / p)) ^ p ∂μ))
      (latticeAtTop d) (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal htend
  have hcomp := hcont.tendsto.comp htend'
  rw [hzero] at hcomp
  exact hcomp

/-! ### Lemma 2.4: Multidimensional Rademacher–Menshov $L^2$ maximal inequality -/

private def latticeOfNat {d : ℕ} (u : Fin d → ℕ) : Lattice d :=
  fun r ↦ if h : 0 < u r then ⟨u r, h⟩ else 1

private lemma latticeOfNat_latticeToNat {d : ℕ} (i : Lattice d) :
    latticeOfNat (latticeToNat i) = i := by
  ext r
  have hir : 0 < (i r : ℕ) := (i r).pos
  simp only [latticeOfNat, latticeToNat_apply, hir, ↓reduceDIte]
  exact Subtype.ext rfl

private lemma latticeToNat_latticeOfNat {d : ℕ} {u : Fin d → ℕ} (hu : ∀ r, 1 ≤ u r) :
    latticeToNat (latticeOfNat u) = u := by
  ext r
  have hur : 0 < u r := hu r
  simp only [latticeOfNat, latticeToNat_apply, hur, ↓reduceDIte]
  rfl

private lemma boxIcc_one_latticeToNat_eq {d : ℕ} (k : Lattice d) :
    ProbabilityTheory.boxIcc (fun _ : Fin d ↦ 1) (latticeToNat k) =
      (latticeIic k).image latticeToNat := by
  ext u
  simp only [ProbabilityTheory.mem_boxIcc, Finset.mem_image, mem_latticeIic, latticeToNat_apply]
  constructor
  · intro hu
    refine ⟨latticeOfNat u, fun r ↦ ?_, latticeToNat_latticeOfNat fun r ↦ (hu r).1⟩
    have hur : 0 < u r := (hu r).1
    simp only [latticeOfNat, hur, ↓reduceDIte]
    exact Subtype.mk_le_mk.mpr (hu r).2
  · rintro ⟨i, hi, rfl⟩ r
    exact ⟨(i r).pos, hi r⟩

private lemma maxPartialNorm_eq_sup'_boxIcc {Ω H : Type*} [NormedAddCommGroup H] {d : ℕ}
    (X : Lattice d → Ω → H) (n : Lattice d) (ω : Ω) :
    maxPartialNorm X n ω =
      (ProbabilityTheory.boxIcc (fun _ : Fin d ↦ 1) (latticeToNat n)).sup'
        (ProbabilityTheory.boxIcc_nonempty.mpr (one_le_latticeToNat n))
        fun v ↦ ‖∑ u ∈ ProbabilityTheory.boxIcc (fun _ : Fin d ↦ 1) v, X (latticeOfNat u) ω‖ := by
  have hsum_k : ∀ k : Lattice d,
      ∑ u ∈ ProbabilityTheory.boxIcc (fun _ : Fin d ↦ 1) (latticeToNat k), X (latticeOfNat u) ω =
        ∑ i ∈ latticeIic k, X i ω := by
    intro k
    rw [boxIcc_one_latticeToNat_eq k,
      Finset.sum_image (fun x _ y _ h ↦ latticeToNat_injective h)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [latticeOfNat_latticeToNat]
  rw [maxPartialNorm_def]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun k hk ↦ ?_
    rw [← hsum_k k]
    refine Finset.le_sup'
      (fun v ↦ ‖∑ u ∈ ProbabilityTheory.boxIcc (fun _ : Fin d ↦ 1) v, X (latticeOfNat u) ω‖) ?_
    rw [boxIcc_one_latticeToNat_eq n]
    exact Finset.mem_image_of_mem latticeToNat hk
  · refine Finset.sup'_le _ _ fun v hv ↦ ?_
    rw [boxIcc_one_latticeToNat_eq n, Finset.mem_image] at hv
    rcases hv with ⟨k, hk, rfl⟩
    rw [hsum_k k]
    exact Finset.le_sup' (fun j ↦ ‖∑ i ∈ latticeIic j, X i ω‖) hk

/-- **Lemma 2.4 (`arXiv:2207.11487`)**: For a $d$-dimensional array
$\{X_{\mathbf{n}}, \mathbf{n} \in \mathbb{Z}^d_+\}$ of pairwise independent, mean-zero,
square-integrable Hilbert-space random vectors, there exists a constant $C > 0$ (depending only on
$d$) such that for every $\mathbf{n} \in \mathbb{Z}^d_+$,
$$\mathbb{E}\Bigl(\max_{\mathbf{1} \prec \mathbf{k} \prec \mathbf{n}}
  \Bigl\|\sum_{\mathbf{i} \prec \mathbf{k}} X_{\mathbf{i}}\Bigr\|^2\Bigr) \le
  C \Bigl(\prod_{r=1}^d \log^2(2 n_r)\Bigr)
  \sum_{\mathbf{i} \prec \mathbf{n}} \mathbb{E}\|X_{\mathbf{i}}\|^2.$$ -/
theorem lemma24 {Ω H : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] {d : ℕ}
    {X : Lattice d → Ω → H} (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j)
    (hX : ∀ i, MemLp (X i) 2 μ) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : Lattice d,
      Integrable (fun ω ↦ maxPartialNorm X n ω ^ 2) μ ∧
      ∫ ω, maxPartialNorm X n ω ^ 2 ∂μ ≤
        C * (∏ r : Fin d, Real.log (2 * ((n r : ℕ) : ℝ)) ^ 2) *
          ∑ i ∈ latticeIic n, ∫ ω, ‖X i ω‖ ^ 2 ∂μ := by
  refine ⟨ProbabilityTheory.rademacherMenshovConst d,
    ProbabilityTheory.rademacherMenshovConst_pos d, fun n ↦ ?_⟩
  let a : Fin d → ℕ := fun _ ↦ 1
  let b : Fin d → ℕ := latticeToNat n
  have hab : ∀ r, a r ≤ b r := one_le_latticeToNat n
  let X' : (Fin d → ℕ) → Ω → H := fun u ω ↦ X (latticeOfNat u) ω
  have hX' : ∀ u ∈ ProbabilityTheory.boxIcc a b, MemLp (X' u) 2 μ :=
    fun u _ ↦ hX (latticeOfNat u)
  have horth' : Set.Pairwise (ProbabilityTheory.boxIcc a b : Set (Fin d → ℕ))
      fun u v ↦ ∫ ω, ⟪X' u ω, X' v ω⟫ ∂μ = 0 := by
    intro u hu v hv huv
    rw [Finset.mem_coe, ProbabilityTheory.mem_boxIcc] at hu hv
    have hne : latticeOfNat u ≠ latticeOfNat v := by
      intro h
      apply huv
      have hu_eq : latticeToNat (latticeOfNat u) = u :=
        latticeToNat_latticeOfNat fun r ↦ (hu r).1
      have hv_eq : latticeToNat (latticeOfNat v) = v :=
        latticeToNat_latticeOfNat fun r ↦ (hv r).1
      rw [← hu_eq, ← hv_eq, h]
    exact ((hindep hne).integral_inner_eq_zero
      (hX (latticeOfNat u)) (hX (latticeOfNat v)) (hmean (latticeOfNat u))).2
  have hrm := ProbabilityTheory.integral_sup_norm_boxIcc_sq_le_rademacherMenshov_of_orthogonal
    hab hX' horth'
  have hsup_eq : (fun ω ↦
      ((ProbabilityTheory.boxIcc a b).sup' (ProbabilityTheory.boxIcc_nonempty.mpr hab)
        fun v ↦ ‖∑ u ∈ ProbabilityTheory.boxIcc a v, X' u ω‖) ^ 2) =
      fun ω ↦ maxPartialNorm X n ω ^ 2 := by
    ext ω
    rw [maxPartialNorm_eq_sup'_boxIcc]
  have hprod_eq : (∏ r : Fin d, Real.log (2 * ((b r - a r + 1 : ℕ) : ℝ)) ^ 2) =
      ∏ r : Fin d, Real.log (2 * ((n r : ℕ) : ℝ)) ^ 2 := by
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    simp only [a, b, latticeToNat_apply, Nat.sub_add_cancel (n r).pos]
  have hsum_eq : (∑ u ∈ ProbabilityTheory.boxIcc a b, ∫ ω, ‖X' u ω‖ ^ 2 ∂μ) =
      ∑ i ∈ latticeIic n, ∫ ω, ‖X i ω‖ ^ 2 ∂μ := by
    simp only [a, b, boxIcc_one_latticeToNat_eq]
    rw [Finset.sum_image (fun x _ y _ h ↦ latticeToNat_injective h)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [X', latticeOfNat_latticeToNat]
  rw [hsup_eq, hprod_eq, hsum_eq] at hrm
  exact hrm

/-- Extended-nonnegative (`ENNReal`) formulation of Lemma 2.4 (`arXiv:2207.11487`) without a priori
$L^2$ integrability assumptions. -/
theorem lemma24_lintegral {Ω H : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] {d : ℕ}
    {X : Lattice d → Ω → H} (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j)
    (hX : ∀ i, Integrable (X i) μ) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : Lattice d,
      ∫⁻ ω, ENNReal.ofReal (maxPartialNorm X n ω ^ 2) ∂μ ≤
        ENNReal.ofReal (C * ∏ r : Fin d, Real.log (2 * ((n r : ℕ) : ℝ)) ^ 2) *
          ∑ i ∈ latticeIic n, ∫⁻ ω, ENNReal.ofReal (‖X i ω‖ ^ 2) ∂μ := by
  classical
  refine ⟨ProbabilityTheory.rademacherMenshovConst d,
    ProbabilityTheory.rademacherMenshovConst_pos d, fun n ↦ ?_⟩
  let a : Fin d → ℕ := fun _ ↦ 1
  let b : Fin d → ℕ := latticeToNat n
  have hab : ∀ r, a r ≤ b r := one_le_latticeToNat n
  let X' : (Fin d → ℕ) → Ω → H := fun u ω ↦
    if u ∈ ProbabilityTheory.boxIcc a b then X (latticeOfNat u) ω else 0
  have hindep' : Pairwise fun u v ↦ X' u ⟂ᵢ[μ] X' v := by
    intro u v huv
    by_cases hu : u ∈ ProbabilityTheory.boxIcc a b <;>
      by_cases hv : v ∈ ProbabilityTheory.boxIcc a b
    · simp only [X', hu, hv, ↓reduceIte]
      have hu' := ProbabilityTheory.mem_boxIcc.mp hu
      have hv' := ProbabilityTheory.mem_boxIcc.mp hv
      have hne : latticeOfNat u ≠ latticeOfNat v := by
        intro h
        apply huv
        rw [← latticeToNat_latticeOfNat (fun r ↦ (hu' r).1),
          ← latticeToNat_latticeOfNat (fun r ↦ (hv' r).1), h]
      exact hindep hne
    · simp only [X', hu, hv, ↓reduceIte]
      exact ProbabilityTheory.indepFun_const_right _ 0
    · simp only [X', hu, hv, ↓reduceIte]
      exact ProbabilityTheory.indepFun_const_left 0 _
    · simp only [X', hu, hv, ↓reduceIte]
      exact ProbabilityTheory.indepFun_const_left 0 _
  have hX' : ∀ u ∈ ProbabilityTheory.boxIcc a b, Integrable (X' u) μ := by
    intro u hu
    simp only [X', hu, ↓reduceIte]
    exact hX (latticeOfNat u)
  have hmean' : ∀ u ∈ ProbabilityTheory.boxIcc a b, ∫ ω, X' u ω ∂μ = 0 := by
    intro u hu
    simp only [X', hu, ↓reduceIte]
    exact hmean (latticeOfNat u)
  have hrm := ProbabilityTheory.lintegral_sup_norm_boxIcc_sq_le_rademacherMenshov
    hab hindep' hX' hmean'
  have hsup_eq : (fun ω ↦ ENNReal.ofReal
      (((ProbabilityTheory.boxIcc a b).sup' (ProbabilityTheory.boxIcc_nonempty.mpr hab)
        fun v ↦ ‖∑ u ∈ ProbabilityTheory.boxIcc a v, X' u ω‖) ^ 2)) =
      fun ω ↦ ENNReal.ofReal (maxPartialNorm X n ω ^ 2) := by
    ext ω
    congr 2
    rw [maxPartialNorm_eq_sup'_boxIcc]
    refine Finset.sup'_congr _ rfl fun v hv ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hub : u ∈ ProbabilityTheory.boxIcc a b :=
      ProbabilityTheory.boxIcc_mono (fun _ ↦ le_rfl)
        (fun r ↦ (ProbabilityTheory.mem_boxIcc.mp hv r).2) hu
    simp only [X', hub, ↓reduceIte]
  have hprod_eq : (∏ r : Fin d, Real.log (2 * ((b r - a r + 1 : ℕ) : ℝ)) ^ 2) =
      ∏ r : Fin d, Real.log (2 * ((n r : ℕ) : ℝ)) ^ 2 := by
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    simp only [a, b, latticeToNat_apply, Nat.sub_add_cancel (n r).pos]
  have hsum_eq : (∑ u ∈ ProbabilityTheory.boxIcc a b, ∫⁻ ω, ENNReal.ofReal (‖X' u ω‖ ^ 2) ∂μ) =
      ∑ i ∈ latticeIic n, ∫⁻ ω, ENNReal.ofReal (‖X i ω‖ ^ 2) ∂μ := by
    have h1 : (∑ u ∈ ProbabilityTheory.boxIcc a b, ∫⁻ ω, ENNReal.ofReal (‖X' u ω‖ ^ 2) ∂μ) =
        ∑ u ∈ ProbabilityTheory.boxIcc a b,
          ∫⁻ ω, ENNReal.ofReal (‖X (latticeOfNat u) ω‖ ^ 2) ∂μ := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      simp only [X', hu, ↓reduceIte]
    rw [h1]
    simp only [a, b, boxIcc_one_latticeToNat_eq]
    rw [Finset.sum_image (fun x _ y _ h ↦ latticeToNat_injective h)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [latticeOfNat_latticeToNat]
  rw [hsup_eq, hprod_eq, hsum_eq] at hrm
  exact hrm

/-! ### Theorem 2.2: $L^1$ convergence for pairwise independent arrays -/

/-- $L^1$ convergence in mean for centered maximal partial sums of pairwise independent
`AEStronglyMeasurable` $d$-dimensional arrays under Cesàro uniform integrability of
$\{\|X_{\mathbf{n}}\|\}$. -/
theorem theorem22_of_aestronglyMeasurable {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
    {d : ℕ} (hd : 0 < d) {X : Lattice d → Ω → H}
    (hX : ∀ n, AEStronglyMeasurable (X n) μ)
    (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j)
    (hCUI : CesaroUniformIntegrable (fun n ω ↦ ‖X n ω‖) μ) :
    (∀ n : Lattice d,
      Integrable (fun ω ↦ maxPartialNorm (fun i ω' ↦ X i ω' - ∫ z, X i z ∂μ) n ω /
        (latticeNorm n : ℝ)) μ) ∧
    Tendsto
      (fun n : Lattice d ↦
        ∫ ω, maxPartialNorm (fun i ω' ↦ X i ω' - ∫ z, X i z ∂μ) n ω /
          (latticeNorm n : ℝ) ∂μ)
      (latticeAtTop d) (𝓝 0) := by
  have hnorm_meas : ∀ n, AEStronglyMeasurable (fun ω ↦ ‖X n ω‖) μ := fun n ↦ (hX n).norm
  have hnorm_int : ∀ n, Integrable (fun ω ↦ ‖X n ω‖) μ := hCUI.integrable hnorm_meas
  have hX_int : ∀ n, Integrable (X n) μ := fun n ↦ (integrable_norm_iff (hX n)).mp (hnorm_int n)
  let X₀ : Lattice d → Ω → H := fun i ω ↦ X i ω - ∫ z, X i z ∂μ
  have hX₀_int : ∀ i, Integrable (X₀ i) μ := fun i ↦ (hX_int i).sub (integrable_const _)
  have hmax_int_of : ∀ W : Lattice d → Ω → H, (∀ i, Integrable (W i) μ) →
      ∀ n : Lattice d, Integrable (fun ω ↦ maxPartialNorm W n ω / (latticeNorm n : ℝ)) μ := by
    intro W hW n
    let N : ℝ := (latticeNorm n : ℝ)
    have hN : 0 < N := Nat.cast_pos.mpr (latticeNorm_pos n)
    have hmeas : AEStronglyMeasurable (fun ω ↦ maxPartialNorm W n ω / N) μ :=
      (continuous_id.div_const N).comp_aestronglyMeasurable
        (aestronglyMeasurable_maxPartialNorm (fun i ↦ (hW i).aestronglyMeasurable) n)
    have hrhs_int : Integrable (fun ω ↦ N⁻¹ * ∑ i ∈ latticeIic n, ‖W i ω‖) μ :=
      (integrable_finsetSum (latticeIic n) fun i _ ↦ (hW i).norm).const_mul N⁻¹
    refine hrhs_int.mono' hmeas (ae_of_all μ fun ω ↦ ?_)
    have hnn : 0 ≤ maxPartialNorm W n ω / N := div_nonneg (maxPartialNorm_nonneg W n ω) hN.le
    rw [Real.norm_of_nonneg hnn, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (maxPartialNorm_le_sum_norm W n ω) (inv_nonneg.mpr hN.le)
  refine ⟨hmax_int_of X₀ hX₀_int, ?_⟩
  rw [tendsto_latticeAtTop_nhds_zero_iff]
  intro ε hε
  obtain ⟨a, ha, ha_bound⟩ :=
    (cesaroUniformIntegrable_iff_real hnorm_meas hnorm_int).mp hCUI (ε / 4) (by linarith)
  let Y : Lattice d → Ω → H := fun i ω ↦ if a < ‖X i ω‖ then X i ω else 0
  let Z : Lattice d → Ω → H := fun i ω ↦ if ‖X i ω‖ ≤ a then X i ω else 0
  have hXYZ : ∀ i ω, X i ω = Y i ω + Z i ω := by
    intro i ω
    by_cases hω : a < ‖X i ω‖
    · simp [Y, Z, hω, not_le.mpr hω]
    · simp [Y, Z, hω, le_of_not_gt hω]
  have hY_meas : ∀ i, AEStronglyMeasurable (Y i) μ := by
    intro i
    have heq : Y i = {ω | a < ‖X i ω‖}.indicator (X i) := by
      ext ω
      by_cases hω : a < ‖X i ω‖ <;> simp [Y, hω]
    rw [heq]
    exact (hX i).indicator₀ (nullMeasurableSet_lt aemeasurable_const (hX i).norm.aemeasurable)
  have hY_norm_eq : ∀ i ω,
      ‖Y i ω‖ = |‖X i ω‖| * Set.indicator (Set.Ioi a) 1 |‖X i ω‖| := by
    intro i ω
    rw [abs_of_nonneg (norm_nonneg _)]
    by_cases hω : a < ‖X i ω‖
    · have hmem : ‖X i ω‖ ∈ Set.Ioi a := hω
      simp [Y, hω, hmem]
    · have hnmem : ‖X i ω‖ ∉ Set.Ioi a := hω
      simp [Y, hω, hnmem]
  have hY_int : ∀ i, Integrable (Y i) μ := by
    intro i
    refine (hX_int i).mono (hY_meas i) (ae_of_all μ fun ω ↦ ?_)
    by_cases hω : a < ‖X i ω‖
    · simp [Y, hω]
    · simp [Y, hω]
  have hZ_meas : ∀ i, AEStronglyMeasurable (Z i) μ := by
    intro i
    have heq : Z i = {ω | ‖X i ω‖ ≤ a}.indicator (X i) := by
      ext ω
      by_cases hω : ‖X i ω‖ ≤ a <;> simp [Z, hω]
    rw [heq]
    exact (hX i).indicator₀ (nullMeasurableSet_le (hX i).norm.aemeasurable aemeasurable_const)
  have hZ_bound : ∀ i ω, ‖Z i ω‖ ≤ a := by
    intro i ω
    by_cases hω : ‖X i ω‖ ≤ a
    · simp [Z, hω]
    · simp [Z, hω, ha.le]
  have hZ_mem2 : ∀ i, MemLp (Z i) 2 μ := fun i ↦
    MemLp.of_bound (hZ_meas i) a (ae_of_all μ (hZ_bound i))
  have hZ_int : ∀ i, Integrable (Z i) μ := fun i ↦ (hZ_mem2 i).integrable one_le_two
  let Y₀ : Lattice d → Ω → H := fun i ω ↦ Y i ω - ∫ z, Y i z ∂μ
  let Z₀ : Lattice d → Ω → H := fun i ω ↦ Z i ω - ∫ z, Z i z ∂μ
  have hY₀_int : ∀ i, Integrable (Y₀ i) μ := fun i ↦ (hY_int i).sub (integrable_const _)
  have hZ₀_mem2 : ∀ i, MemLp (Z₀ i) 2 μ := fun i ↦ (hZ_mem2 i).sub (memLp_const _)
  have hZ₀_int : ∀ i, Integrable (Z₀ i) μ := fun i ↦ (hZ₀_mem2 i).integrable one_le_two
  have hZ₀_mean : ∀ i, ∫ ω, Z₀ i ω ∂μ = 0 := by
    intro i
    dsimp only [Z₀]
    rw [integral_sub (hZ_int i) (integrable_const _), integral_const, probReal_univ,
      one_smul, sub_self]
  have hZ₀_indep : Pairwise fun i j ↦ Z₀ i ⟂ᵢ[μ] Z₀ j := by
    intro i j hij
    let g : H → H := Set.indicator {x : H | ‖x‖ ≤ a} id
    have hg_meas : Measurable g :=
      measurable_id.indicator (isClosed_Iic.preimage continuous_norm).measurableSet
    have hφi : Measurable (fun x : H ↦ g x - ∫ z, Z i z ∂μ) :=
      (continuous_id.sub continuous_const).measurable.comp hg_meas
    have hφj : Measurable (fun x : H ↦ g x - ∫ z, Z j z ∂μ) :=
      (continuous_id.sub continuous_const).measurable.comp hg_meas
    have hcomp : (fun ω ↦ g (X i ω) - ∫ z, Z i z ∂μ) ⟂ᵢ[μ]
        (fun ω ↦ g (X j ω) - ∫ z, Z j z ∂μ) :=
      (hindep hij).comp hφi hφj
    have heq_i : (fun ω ↦ g (X i ω) - ∫ z, Z i z ∂μ) = Z₀ i := by
      ext ω
      by_cases hω : ‖X i ω‖ ≤ a
      · have hmem : X i ω ∈ {x : H | ‖x‖ ≤ a} := hω
        simp [Z₀, Z, g, hω, hmem]
      · have hnmem : X i ω ∉ {x : H | ‖x‖ ≤ a} := hω
        simp [Z₀, Z, g, hω, hnmem]
    have heq_j : (fun ω ↦ g (X j ω) - ∫ z, Z j z ∂μ) = Z₀ j := by
      ext ω
      by_cases hω : ‖X j ω‖ ≤ a
      · have hmem : X j ω ∈ {x : H | ‖x‖ ≤ a} := hω
        simp [Z₀, Z, g, hω, hmem]
      · have hnmem : X j ω ∉ {x : H | ‖x‖ ≤ a} := hω
        simp [Z₀, Z, g, hω, hnmem]
    rwa [heq_i, heq_j] at hcomp
  obtain ⟨C, hC, hrm⟩ := lemma24 hZ₀_indep hZ₀_mem2 hZ₀_mean
  have hZ₀_sq_bound : ∀ i, ∫ ω, ‖Z₀ i ω‖ ^ 2 ∂μ ≤ 4 * a ^ 2 := by
    intro i
    have hmean_norm : ‖∫ z, Z i z ∂μ‖ ≤ a := by
      refine (norm_integral_le_integral_norm _).trans ?_
      have hmono := integral_mono (hZ_int i).norm (integrable_const a) (hZ_bound i)
      simpa using hmono
    have hpt_sq : ∀ ω, ‖Z₀ i ω‖ ^ 2 ≤ 4 * a ^ 2 := by
      intro ω
      have h1 : ‖Z₀ i ω‖ ≤ 2 * a := by
        calc
          ‖Z i ω - ∫ z, Z i z ∂μ‖ ≤ ‖Z i ω‖ + ‖∫ z, Z i z ∂μ‖ := norm_sub_le _ _
          _ ≤ a + a := add_le_add (hZ_bound i ω) hmean_norm
          _ = 2 * a := by ring
      have h2 : ‖Z₀ i ω‖ ^ 2 ≤ (2 * a) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      linarith
    have hmono := integral_mono ((hZ₀_mem2 i).norm.integrable_mul (hZ₀_mem2 i).norm |>.congr
      (ae_of_all μ fun ω ↦ (sq ‖Z₀ i ω‖).symm)) (integrable_const (4 * a ^ 2)) hpt_sq
    simpa using hmono
  let K_const : ℝ := 2 * a * Real.sqrt C
  have hK_pos : 0 < K_const := by positivity
  obtain ⟨M, hM⟩ := tendsto_latticeAtTop_nhds_zero_iff.mp
    (tendsto_prod_log_div_sqrt_latticeAtTop hd) ((ε / 2) / K_const) (div_pos (half_pos hε) hK_pos)
  refine ⟨M, fun n hn ↦ ?_⟩
  let N : ℝ := (latticeNorm n : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr (latticeNorm_pos n)
  have hX₀_split : ∀ i ω, X₀ i ω = Y₀ i ω + Z₀ i ω := by
    intro i ω
    have hint_eq : ∫ z, X i z ∂μ = (∫ z, Y i z ∂μ) + (∫ z, Z i z ∂μ) := by
      have hfn : X i = fun z ↦ Y i z + Z i z := funext (hXYZ i)
      rw [hfn, integral_add (hY_int i) (hZ_int i)]
    dsimp only [X₀, Y₀, Z₀]
    rw [hXYZ i ω, hint_eq]
    abel
  have hpt_div : ∀ ω,
      maxPartialNorm X₀ n ω / N ≤ maxPartialNorm Y₀ n ω / N + maxPartialNorm Z₀ n ω / N := by
    intro ω
    have hsplit : maxPartialNorm X₀ n ω =
        maxPartialNorm (fun i ω' ↦ Y₀ i ω' + Z₀ i ω') n ω := by
      simp_rw [← hX₀_split]
    rw [← add_div]
    exact div_le_div_of_nonneg_right (hsplit ▸ maxPartialNorm_add_le Y₀ Z₀ n ω) hN.le
  have hint_X₀_le : ∫ ω, maxPartialNorm X₀ n ω / N ∂μ ≤
      (∫ ω, maxPartialNorm Y₀ n ω / N ∂μ) + (∫ ω, maxPartialNorm Z₀ n ω / N ∂μ) := by
    have hint_Y_div := hmax_int_of Y₀ hY₀_int n
    have hint_Z_div := hmax_int_of Z₀ hZ₀_int n
    exact (integral_mono (hmax_int_of X₀ hX₀_int n) (hint_Y_div.add hint_Z_div) hpt_div).trans_eq
      (integral_add hint_Y_div hint_Z_div)
  have hfirst_lt : ∫ ω, maxPartialNorm Y₀ n ω / N ∂μ < ε / 2 := by
    have hpt_Y : ∀ ω, maxPartialNorm Y₀ n ω / N ≤ N⁻¹ * ∑ i ∈ latticeIic n, ‖Y₀ i ω‖ := by
      intro ω
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (maxPartialNorm_le_sum_norm Y₀ n ω) (inv_nonneg.mpr hN.le)
    have hrhs_int : Integrable (fun ω ↦ N⁻¹ * ∑ i ∈ latticeIic n, ‖Y₀ i ω‖) μ :=
      (integrable_finsetSum (latticeIic n) fun i _ ↦ (hY₀_int i).norm).const_mul N⁻¹
    have hmono := integral_mono (hmax_int_of Y₀ hY₀_int n) hrhs_int hpt_Y
    rw [integral_const_mul, integral_finsetSum (latticeIic n) fun i _ ↦ (hY₀_int i).norm] at hmono
    have hterm_le : ∀ i, ∫ ω, ‖Y₀ i ω‖ ∂μ ≤ 2 * ∫ ω, ‖Y i ω‖ ∂μ := by
      intro i
      have hpt_i : ∀ ω, ‖Y₀ i ω‖ ≤ ‖Y i ω‖ + ‖∫ z, Y i z ∂μ‖ := fun ω ↦ norm_sub_le _ _
      have hint_i : Integrable (fun ω ↦ ‖Y i ω‖ + ‖∫ z, Y i z ∂μ‖) μ :=
        (hY_int i).norm.add (integrable_const _)
      have hi_mono := integral_mono (hY₀_int i).norm hint_i hpt_i
      rw [integral_add (hY_int i).norm (integrable_const _),
        integral_const, probReal_univ, smul_eq_mul, one_mul] at hi_mono
      have hni : ‖∫ z, Y i z ∂μ‖ ≤ ∫ z, ‖Y i z‖ ∂μ := norm_integral_le_integral_norm (Y i)
      linarith
    have hsum_le : N⁻¹ * ∑ i ∈ latticeIic n, ∫ ω, ‖Y₀ i ω‖ ∂μ ≤
        2 * (N⁻¹ * ∑ i ∈ latticeIic n, ∫ ω, ‖Y i ω‖ ∂μ) := by
      have h1 : ∑ i ∈ latticeIic n, ∫ ω, ‖Y₀ i ω‖ ∂μ ≤
          ∑ i ∈ latticeIic n, 2 * ∫ ω, ‖Y i ω‖ ∂μ :=
        Finset.sum_le_sum fun i _ ↦ hterm_le i
      rw [← Finset.mul_sum] at h1
      calc
        N⁻¹ * ∑ i ∈ latticeIic n, ∫ ω, ‖Y₀ i ω‖ ∂μ
            ≤ N⁻¹ * (2 * ∑ i ∈ latticeIic n, ∫ ω, ‖Y i ω‖ ∂μ) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hN.le)
        _ = 2 * (N⁻¹ * ∑ i ∈ latticeIic n, ∫ ω, ‖Y i ω‖ ∂μ) := by ring
    have ha_lt : N⁻¹ * ∑ i ∈ latticeIic n, ∫ ω, ‖Y i ω‖ ∂μ < ε / 4 := by
      simp_rw [hY_norm_eq]
      exact ha_bound n
    linarith
  have hsecond_lt : ∫ ω, maxPartialNorm Z₀ n ω / N ∂μ < ε / 2 := by
    obtain ⟨hZ₀_max_sq_int, hZ₀_max_sq_le⟩ := hrm n
    have hZ₀_max_int : Integrable (fun ω ↦ maxPartialNorm Z₀ n ω) μ := by
      have heq : (fun ω ↦ maxPartialNorm Z₀ n ω) = fun ω ↦ N * (maxPartialNorm Z₀ n ω / N) := by
        ext ω
        rw [mul_div_cancel₀ _ hN.ne']
      rw [heq]
      exact (hmax_int_of Z₀ hZ₀_int n).const_mul N
    have hcs : (∫ ω, maxPartialNorm Z₀ n ω ∂μ) ^ 2 ≤ ∫ ω, maxPartialNorm Z₀ n ω ^ 2 ∂μ :=
      sq_integral_le_integral_sq hZ₀_max_int hZ₀_max_sq_int
    let L : ℝ := ∏ r : Fin d, Real.log (2 * ((n r : ℕ) : ℝ))
    have hL_nn : 0 ≤ L := Finset.prod_nonneg fun r _ ↦ by
      refine Real.log_nonneg ?_
      have h1 : (1 : ℝ) ≤ ((n r : ℕ) : ℝ) := by exact_mod_cast (n r).pos
      linarith
    have hL_sq : (∏ r : Fin d, Real.log (2 * ((n r : ℕ) : ℝ)) ^ 2) = L ^ 2 := by
      dsimp only [L]
      rw [Finset.prod_pow]
    have hsumZ_le : ∑ i ∈ latticeIic n, ∫ ω, ‖Z₀ i ω‖ ^ 2 ∂μ ≤ N * (4 * a ^ 2) := by
      calc
        ∑ i ∈ latticeIic n, ∫ ω, ‖Z₀ i ω‖ ^ 2 ∂μ
            ≤ ∑ _i ∈ latticeIic n, 4 * a ^ 2 := Finset.sum_le_sum fun i _ ↦ hZ₀_sq_bound i
        _ = ((latticeIic n).card : ℝ) * (4 * a ^ 2) := by simp
        _ = N * (4 * a ^ 2) := by rw [card_latticeIic]
    have hprod_nn : 0 ≤ C * L ^ 2 := mul_nonneg hC.le (sq_nonneg L)
    have hsq_le : (∫ ω, maxPartialNorm Z₀ n ω ∂μ) ^ 2 ≤ (K_const * L * Real.sqrt N) ^ 2 := by
      calc
        (∫ ω, maxPartialNorm Z₀ n ω ∂μ) ^ 2
            ≤ ∫ ω, maxPartialNorm Z₀ n ω ^ 2 ∂μ := hcs
        _ ≤ C * (∏ r : Fin d, Real.log (2 * ((n r : ℕ) : ℝ)) ^ 2) *
              ∑ i ∈ latticeIic n, ∫ ω, ‖Z₀ i ω‖ ^ 2 ∂μ := hZ₀_max_sq_le
        _ = C * L ^ 2 * ∑ i ∈ latticeIic n, ∫ ω, ‖Z₀ i ω‖ ^ 2 ∂μ := by rw [hL_sq]
        _ ≤ C * L ^ 2 * (N * (4 * a ^ 2)) := mul_le_mul_of_nonneg_left hsumZ_le hprod_nn
        _ = (K_const * L * Real.sqrt N) ^ 2 := by
          dsimp only [K_const]
          rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hC.le, Real.sq_sqrt hN.le]
          ring
    have hlin_le : ∫ ω, maxPartialNorm Z₀ n ω ∂μ ≤ K_const * L * Real.sqrt N := by
      have hrhs_nn : 0 ≤ K_const * L * Real.sqrt N := by positivity
      exact le_of_sq_le_sq hsq_le hrhs_nn
    have hdiv_eq : ∫ ω, maxPartialNorm Z₀ n ω / N ∂μ = (∫ ω, maxPartialNorm Z₀ n ω ∂μ) / N :=
      integral_div N _
    have hratio_eq : (K_const * L * Real.sqrt N) / N = K_const * (L / Real.sqrt N) := by
      have hsqrt_ne : Real.sqrt N ≠ 0 := Real.sqrt_ne_zero'.mpr hN
      rw [mul_div_assoc', div_eq_div_iff hN.ne' hsqrt_ne]
      have hN_sq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN.le
      calc
        K_const * L * Real.sqrt N * Real.sqrt N
            = K_const * L * (Real.sqrt N * Real.sqrt N) := by ring
        _ = K_const * L * N := by rw [hN_sq]
    have hM_lt : L / Real.sqrt N < (ε / 2) / K_const := by
      have hraw := hM n hn
      have hln_nn : 0 ≤ L / Real.sqrt N := div_nonneg hL_nn (Real.sqrt_nonneg N)
      simpa only [L, N, Real.norm_of_nonneg hln_nn] using hraw
    calc
      ∫ ω, maxPartialNorm Z₀ n ω / N ∂μ
          = (∫ ω, maxPartialNorm Z₀ n ω ∂μ) / N := hdiv_eq
      _ ≤ (K_const * L * Real.sqrt N) / N := div_le_div_of_nonneg_right hlin_le hN.le
      _ = K_const * (L / Real.sqrt N) := hratio_eq
      _ < K_const * ((ε / 2) / K_const) := mul_lt_mul_of_pos_left hM_lt hK_pos
      _ = ε / 2 := mul_div_cancel₀ _ hK_pos.ne'
  have hval_nn : 0 ≤ ∫ ω, maxPartialNorm X₀ n ω / N ∂μ :=
    integral_nonneg fun ω ↦ div_nonneg (maxPartialNorm_nonneg X₀ n ω) hN.le
  rw [Real.norm_of_nonneg hval_nn]
  linarith

/-- **Theorem 2.2 (`arXiv:2207.11487`)**: Let
$\{X_{\mathbf{n}}, \mathbf{n} \in \mathbb{Z}^d_+\}$ be a $d$-dimensional array of pairwise
independent $\mathcal{H}$-valued random vectors. If
$\{\|X_{\mathbf{n}}\|, \mathbf{n} \in \mathbb{Z}^d_+\}$ is uniformly integrable in the Cesàro
sense, then
$\bigl(\max_{\mathbf{1} \prec \mathbf{k} \prec \mathbf{n}}
\bigl\|\sum_{\mathbf{i} \prec \mathbf{k}} (X_{\mathbf{i}} - \mathbb{E} X_{\mathbf{i}})\bigr\|\bigr)
/ |\mathbf{n}| \to 0$
in $L^1$ as $|\mathbf{n}| \to \infty$. -/
theorem theorem22 {Ω H : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    {d : ℕ} (hd : 0 < d) {X : Lattice d → Ω → H}
    (hX : ∀ n, Measurable (X n))
    (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j)
    (hCUI : CesaroUniformIntegrable (fun n ω ↦ ‖X n ω‖) μ) :
    (∀ n : Lattice d,
      Integrable (fun ω ↦ maxPartialNorm (fun i ω' ↦ X i ω' - ∫ z, X i z ∂μ) n ω /
        (latticeNorm n : ℝ)) μ) ∧
    Tendsto
      (fun n : Lattice d ↦
        ∫ ω, maxPartialNorm (fun i ω' ↦ X i ω' - ∫ z, X i z ∂μ) n ω /
          (latticeNorm n : ℝ) ∂μ)
      (latticeAtTop d) (𝓝 0) :=
  theorem22_of_aestronglyMeasurable hd (fun n ↦ (hX n).aestronglyMeasurable) hindep hCUI

/-- `eLpNorm` ($L^1$ seminorm) formulation of Theorem 2.2 (`arXiv:2207.11487`). -/
theorem theorem22_eLpNorm {Ω H : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    {d : ℕ} (hd : 0 < d) {X : Lattice d → Ω → H}
    (hX : ∀ n, Measurable (X n))
    (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j)
    (hCUI : CesaroUniformIntegrable (fun n ω ↦ ‖X n ω‖) μ) :
    Tendsto
      (fun n : Lattice d ↦
        eLpNorm (fun ω ↦ maxPartialNorm (fun i ω' ↦ X i ω' - ∫ z, X i z ∂μ) n ω /
          (latticeNorm n : ℝ)) 1 μ)
      (latticeAtTop d) (𝓝 0) := by
  obtain ⟨hint, htend⟩ := theorem22 hd hX hindep hCUI
  have hnorm_eq : ∀ n : Lattice d,
      eLpNorm (fun ω ↦ maxPartialNorm (fun i ω' ↦ X i ω' - ∫ z, X i z ∂μ) n ω /
        (latticeNorm n : ℝ)) 1 μ =
      ENNReal.ofReal
        (∫ ω, maxPartialNorm (fun i ω' ↦ X i ω' - ∫ z, X i z ∂μ) n ω /
          (latticeNorm n : ℝ) ∂μ) := by
    intro n
    let f : Ω → ℝ := fun ω ↦
      maxPartialNorm (fun i ω' ↦ X i ω' - ∫ z, X i z ∂μ) n ω / (latticeNorm n : ℝ)
    have hf_nn : ∀ ω, 0 ≤ f ω := fun ω ↦
      div_nonneg (maxPartialNorm_nonneg _ n ω) (Nat.cast_nonneg _)
    rw [eLpNorm_one_eq_lintegral_eNorm (hint n).aestronglyMeasurable]
    have hfun_eq : (fun ω ↦ ‖f ω‖ₑ) = fun ω ↦ ENNReal.ofReal (f ω) := by
      ext ω
      rw [← ofReal_norm (f ω), Real.norm_of_nonneg (hf_nn ω)]
    rw [hfun_eq, ← ofReal_integral_eq_lintegral_ofReal (hint n) (ae_of_all μ hf_nn)]
  simp_rw [hnorm_eq]
  rw [← ENNReal.ofReal_zero]
  exact ENNReal.tendsto_ofReal htend

end Papers.arxiv_2207_11487
