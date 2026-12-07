module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Helder Rojas and Artem Logachov,
"Central Limit Theorem on Symmetric Kullback-Leibler (KL) Divergence",
arXiv:2401.16524 (v1), https://arxiv.org/abs/2401.16524v1.
Original paper copyright (c) 2024 Helder Rojas and Artem Logachov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import Mathlib.Probability.CentralLimitTheorem
public import Papers.arxiv_2401_16524.Concentration

/-!
# Linear Approximation and Asymptotic Normality of Linearized Empirical Divergence

This module formalizes the influence-function linearization of the centered empirical conditional
probabilities $\sqrt{n}(\hat{p}_{a, n} - p_a)$ and $\sqrt{n}(\hat{q}_{a, n} - q_a)$, their
quarter-power sub-exponential approximation error bounds (`arXiv:2401.16524v1`, equations
`26.11.8`–`26.11.19`), and the central limit theorem for weighted linear combinations
(`arXiv:2401.16524v1`, Lemma 3 ).

## Main declarations

- **Influence scores and linearized sums**:
  `Papers.arxiv_2401_16524.linScoreOne`, `Papers.arxiv_2401_16524.linScoreOne_def`,
  `Papers.arxiv_2401_16524.linScoreZero`, `Papers.arxiv_2401_16524.linScoreZero_def`,
  `Papers.arxiv_2401_16524.linSumOne`, `Papers.arxiv_2401_16524.linSumOne_def`,
  `Papers.arxiv_2401_16524.linSumZero`, `Papers.arxiv_2401_16524.linSumZero_def`,
  `Papers.arxiv_2401_16524.linWeightedScore`,
  `Papers.arxiv_2401_16524.linWeightedScore_def`,
  `Papers.arxiv_2401_16524.linWeightedSum`, `Papers.arxiv_2401_16524.linWeightedSum_def`,
  `Papers.arxiv_2401_16524.linAsympVar`, `Papers.arxiv_2401_16524.linAsympVar_def`,
  `Papers.arxiv_2401_16524.linAsympVar_nonneg`.
- **Measurability, i.i.d. structure, and moments**:
  `Papers.arxiv_2401_16524.measurable_linWeightedScore`,
  `Papers.arxiv_2401_16524.measurable_linWeightedSum`,
  `Papers.arxiv_2401_16524.iIndepFun_linWeightedScore`,
  `Papers.arxiv_2401_16524.identDistrib_linWeightedScore`,
  `Papers.arxiv_2401_16524.integral_linWeightedScore_eq_zero`,
  `Papers.arxiv_2401_16524.memLp_two_linWeightedScore`,
  `Papers.arxiv_2401_16524.variance_linWeightedScore_eq_linAsympVar`.
- **Sub-exponential linearization error bounds (`26.11.18`, `26.11.19`) and Lemma 3**:
  `Papers.arxiv_2401_16524.exists_sqrt_decay_linSumOne_sub`,
  `Papers.arxiv_2401_16524.exists_sqrt_decay_linSumZero_sub`,
  `Papers.arxiv_2401_16524.exists_sqrt_decay_linWeightedSum_sub`,
  `Papers.arxiv_2401_16524.lemma_three_clt`.

## Source correspondence

- Equations (`26.11.8`), (`26.11.18`), and (`26.11.19`) of `arXiv:2401.16524v1`:
  `Papers.arxiv_2401_16524.linSumOne`, `Papers.arxiv_2401_16524.linSumZero`,
  `Papers.arxiv_2401_16524.exists_sqrt_decay_linSumOne_sub`,
  `Papers.arxiv_2401_16524.exists_sqrt_decay_linSumZero_sub`.
- Lemma 3 of `arXiv:2401.16524v1`:
  `Papers.arxiv_2401_16524.linAsympVar`,
  `Papers.arxiv_2401_16524.exists_sqrt_decay_linWeightedSum_sub`,
  `Papers.arxiv_2401_16524.lemma_three_clt`.

## Formalization Notes

- In Lemma 3, the asymptotic variance formula printed in the source omits the
  factors $1/p$ and $1/q$ on the group-centering terms and retains an unnormalized sum
  $\sum_{i=1}^n$ inside the expectation; `Papers.arxiv_2401_16524.linAsympVar` and
  `Papers.arxiv_2401_16524.lemma_three_clt` use the true asymptotic variance
  $\mathbf{E}[W_0^2]$.
-/

public section

namespace Papers.arxiv_2401_16524

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

/-! ### 1. Linearized influence scores and asymptotic variance -/

section Defs

variable {Ω α : Type*} [MeasurableSpace Ω]

/-- Single-observation group-`1` influence term
$p^{-1}((\mathbf{1}_{\{X_i = a, Y_i = 1\}} - p p_a) - p_a(\mathbf{1}_{\{Y_i = 1\}} - p))$. -/
noncomputable def linScoreOne (X : ℕ → Ω → α) (Y : ℕ → Ω → Fin 2)
    (P : Measure Ω) (a : α) (i : ℕ) (ω : Ω) : ℝ :=
  (1 / probOne Y P) *
    ((({ω' | X i ω' = a ∧ Y i ω' = 1} : Set Ω).indicator 1 ω -
        probOne Y P * condProbOne X Y P a) -
      condProbOne X Y P a *
        (({ω' | Y i ω' = 1} : Set Ω).indicator 1 ω - probOne Y P))

/-- Definitional unfolding of `linScoreOne`. -/
theorem linScoreOne_def (X : ℕ → Ω → α) (Y : ℕ → Ω → Fin 2)
    (P : Measure Ω) (a : α) (i : ℕ) (ω : Ω) :
    linScoreOne X Y P a i ω =
      (1 / probOne Y P) *
        ((({ω' | X i ω' = a ∧ Y i ω' = 1} : Set Ω).indicator 1 ω -
            probOne Y P * condProbOne X Y P a) -
          condProbOne X Y P a *
            (({ω' | Y i ω' = 1} : Set Ω).indicator 1 ω - probOne Y P)) := by
  rfl

/-- Single-observation group-`0` influence term
$q^{-1}((\mathbf{1}_{\{X_i = a, Y_i = 0\}} - q q_a) - q_a(\mathbf{1}_{\{Y_i = 0\}} - q))$. -/
noncomputable def linScoreZero (X : ℕ → Ω → α) (Y : ℕ → Ω → Fin 2)
    (P : Measure Ω) (a : α) (i : ℕ) (ω : Ω) : ℝ :=
  (1 / probZero Y P) *
    ((({ω' | X i ω' = a ∧ Y i ω' = 0} : Set Ω).indicator 1 ω -
        probZero Y P * condProbZero X Y P a) -
      condProbZero X Y P a *
        (({ω' | Y i ω' = 0} : Set Ω).indicator 1 ω - probZero Y P))

/-- Definitional unfolding of `linScoreZero`. -/
theorem linScoreZero_def (X : ℕ → Ω → α) (Y : ℕ → Ω → Fin 2)
    (P : Measure Ω) (a : α) (i : ℕ) (ω : Ω) :
    linScoreZero X Y P a i ω =
      (1 / probZero Y P) *
        ((({ω' | X i ω' = a ∧ Y i ω' = 0} : Set Ω).indicator 1 ω -
            probZero Y P * condProbZero X Y P a) -
          condProbZero X Y P a *
            (({ω' | Y i ω' = 0} : Set Ω).indicator 1 ω - probZero Y P)) := by
  rfl

/-- Normalized linearized group-`1` fluctuation
$y_{a, n} = n^{-1/2} \sum_{i < n} \text{linScoreOne}$. -/
noncomputable def linSumOne (X : ℕ → Ω → α) (Y : ℕ → Ω → Fin 2)
    (P : Measure Ω) (a : α) (n : ℕ) (ω : Ω) : ℝ :=
  (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, linScoreOne X Y P a i ω

/-- Definitional unfolding of `linSumOne`. -/
theorem linSumOne_def (X : ℕ → Ω → α) (Y : ℕ → Ω → Fin 2)
    (P : Measure Ω) (a : α) (n : ℕ) (ω : Ω) :
    linSumOne X Y P a n ω =
      (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, linScoreOne X Y P a i ω := by
  rfl

/-- Normalized linearized group-`0` fluctuation
$y'_{a, n} = n^{-1/2} \sum_{i < n} \text{linScoreZero}$. -/
noncomputable def linSumZero (X : ℕ → Ω → α) (Y : ℕ → Ω → Fin 2)
    (P : Measure Ω) (a : α) (n : ℕ) (ω : Ω) : ℝ :=
  (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, linScoreZero X Y P a i ω

/-- Definitional unfolding of `linSumZero`. -/
theorem linSumZero_def (X : ℕ → Ω → α) (Y : ℕ → Ω → Fin 2)
    (P : Measure Ω) (a : α) (n : ℕ) (ω : Ω) :
    linSumZero X Y P a n ω =
      (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, linScoreZero X Y P a i ω := by
  rfl

variable [Fintype α]

/-- Weighted single-observation influence score
$W_i(\omega) = \sum_a (b_a \text{linScoreOne}_a(i, \omega) + c_a \text{linScoreZero}_a(i, \omega))$.
-/
noncomputable def linWeightedScore (X : ℕ → Ω → α) (Y : ℕ → Ω → Fin 2)
    (P : Measure Ω) (b c : α → ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  ∑ a : α, (linScoreOne X Y P a i ω * b a + linScoreZero X Y P a i ω * c a)

/-- Definitional unfolding of `linWeightedScore`. -/
theorem linWeightedScore_def (X : ℕ → Ω → α) (Y : ℕ → Ω → Fin 2)
    (P : Measure Ω) (b c : α → ℝ) (i : ℕ) (ω : Ω) :
    linWeightedScore X Y P b c i ω =
      ∑ a : α, (linScoreOne X Y P a i ω * b a + linScoreZero X Y P a i ω * c a) := by
  rfl

/-- Normalized linearized weighted statistic $\xi_n = n^{-1/2} \sum_{i < n} W_i$. -/
noncomputable def linWeightedSum (X : ℕ → Ω → α) (Y : ℕ → Ω → Fin 2)
    (P : Measure Ω) (b c : α → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, linWeightedScore X Y P b c i ω

/-- Definitional unfolding of `linWeightedSum`. -/
theorem linWeightedSum_def (X : ℕ → Ω → α) (Y : ℕ → Ω → Fin 2)
    (P : Measure Ω) (b c : α → ℝ) (n : ℕ) (ω : Ω) :
    linWeightedSum X Y P b c n ω =
      (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, linWeightedScore X Y P b c i ω := by
  rfl

/-- Asymptotic variance $\sigma^2(b, c) = \mathbf{E}[W_0^2]$ of the linearized weighted
statistic. -/
noncomputable def linAsympVar (X : ℕ → Ω → α) (Y : ℕ → Ω → Fin 2)
    (P : Measure Ω) (b c : α → ℝ) : ℝ :=
  ∫ ω, (linWeightedScore X Y P b c 0 ω) ^ 2 ∂P

/-- Definitional unfolding of `linAsympVar`. -/
theorem linAsympVar_def (X : ℕ → Ω → α) (Y : ℕ → Ω → Fin 2)
    (P : Measure Ω) (b c : α → ℝ) :
    linAsympVar X Y P b c = ∫ ω, (linWeightedScore X Y P b c 0 ω) ^ 2 ∂P := by
  rfl

/-- `linAsympVar X Y P b c` is nonnegative. -/
theorem linAsympVar_nonneg (X : ℕ → Ω → α) (Y : ℕ → Ω → Fin 2)
    (P : Measure Ω) (b c : α → ℝ) :
    0 ≤ linAsympVar X Y P b c :=
  integral_nonneg fun _ ↦ sq_nonneg _

end Defs

/-! ### 2. Measurability, i.i.d. structure, and moments of `linWeightedScore` -/

section Moments

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSingletonClass α]

private noncomputable def singleScoreFun [Fintype α] [DecidableEq α]
    (p q : ℝ) (pVec qVec b c : α → ℝ) (z : α × Fin 2) : ℝ :=
  ∑ a : α,
    ((1 / p) * (((if z.1 = a ∧ z.2 = 1 then (1 : ℝ) else 0) - p * pVec a) -
        pVec a * ((if z.2 = 1 then (1 : ℝ) else 0) - p)) * b a +
      (1 / q) * (((if z.1 = a ∧ z.2 = 0 then (1 : ℝ) else 0) - q * qVec a) -
        qVec a * ((if z.2 = 0 then (1 : ℝ) else 0) - q)) * c a)

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
private lemma linWeightedScore_eq_comp [Fintype α] [DecidableEq α] (X : ℕ → Ω → α)
    (Y : ℕ → Ω → Fin 2) (P : Measure Ω) (b c : α → ℝ) (i : ℕ) :
    linWeightedScore X Y P b c i =
      fun ω ↦ singleScoreFun (probOne Y P) (probZero Y P)
        (condProbOne X Y P) (condProbZero X Y P) b c (X i ω, Y i ω) := by
  ext ω
  simp only [linWeightedScore_def, linScoreOne_def, linScoreZero_def, singleScoreFun]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  generalize hYi : Y i ω = y
  by_cases hXa : X i ω = a <;> fin_cases y <;> simp [hXa, hYi]

/-- Measurability of `linScoreOne X Y P a i`. -/
theorem measurable_linScoreOne {X : ℕ → Ω → α} {Y : ℕ → Ω → Fin 2}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (P : Measure Ω) (a : α) (i : ℕ) :
    Measurable (linScoreOne X Y P a i) := by
  unfold linScoreOne
  have hm1 : MeasurableSet {ω' | X i ω' = a ∧ Y i ω' = 1} :=
    (hX i (measurableSet_singleton a)).inter (hY i (measurableSet_singleton 1))
  have hm2 : MeasurableSet {ω' | Y i ω' = 1} := hY i (measurableSet_singleton 1)
  exact measurable_const.mul
    (((measurable_const.indicator hm1).sub measurable_const).sub
      (measurable_const.mul ((measurable_const.indicator hm2).sub measurable_const)))

/-- Measurability of `linScoreZero X Y P a i`. -/
theorem measurable_linScoreZero {X : ℕ → Ω → α} {Y : ℕ → Ω → Fin 2}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (P : Measure Ω) (a : α) (i : ℕ) :
    Measurable (linScoreZero X Y P a i) := by
  unfold linScoreZero
  have hm1 : MeasurableSet {ω' | X i ω' = a ∧ Y i ω' = 0} :=
    (hX i (measurableSet_singleton a)).inter (hY i (measurableSet_singleton 0))
  have hm2 : MeasurableSet {ω' | Y i ω' = 0} := hY i (measurableSet_singleton 0)
  exact measurable_const.mul
    (((measurable_const.indicator hm1).sub measurable_const).sub
      (measurable_const.mul ((measurable_const.indicator hm2).sub measurable_const)))

/-- Measurability of `linSumOne X Y P a n`. -/
theorem measurable_linSumOne {X : ℕ → Ω → α} {Y : ℕ → Ω → Fin 2}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (P : Measure Ω) (a : α) (n : ℕ) :
    Measurable (linSumOne X Y P a n) :=
  measurable_const.mul (Finset.measurable_sum (Finset.range n) fun i _ ↦
    measurable_linScoreOne hX hY P a i)

/-- Measurability of `linSumZero X Y P a n`. -/
theorem measurable_linSumZero {X : ℕ → Ω → α} {Y : ℕ → Ω → Fin 2}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (P : Measure Ω) (a : α) (n : ℕ) :
    Measurable (linSumZero X Y P a n) :=
  measurable_const.mul (Finset.measurable_sum (Finset.range n) fun i _ ↦
    measurable_linScoreZero hX hY P a i)

/-- Measurability of `linWeightedScore X Y P b c i`. -/
theorem measurable_linWeightedScore [Fintype α] {X : ℕ → Ω → α} {Y : ℕ → Ω → Fin 2}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (P : Measure Ω) (b c : α → ℝ) (i : ℕ) :
    Measurable (linWeightedScore X Y P b c i) := by
  unfold linWeightedScore
  exact Finset.measurable_sum Finset.univ fun a _ ↦
    ((measurable_linScoreOne hX hY P a i).mul measurable_const).add
      ((measurable_linScoreZero hX hY P a i).mul measurable_const)

/-- Measurability of `linWeightedSum X Y P b c n`. -/
theorem measurable_linWeightedSum [Fintype α] {X : ℕ → Ω → α} {Y : ℕ → Ω → Fin 2}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (P : Measure Ω) (b c : α → ℝ) (n : ℕ) :
    Measurable (linWeightedSum X Y P b c n) :=
  measurable_const.mul (Finset.measurable_sum (Finset.range n) fun i _ ↦
    measurable_linWeightedScore hX hY P b c i)

/-- Mutual independence of the sequence `linWeightedScore X Y P b c` under `P`. -/
theorem iIndepFun_linWeightedScore [Fintype α] {X : ℕ → Ω → α} {Y : ℕ → Ω → Fin 2}
    {P : Measure Ω} (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (b c : α → ℝ) :
    iIndepFun (linWeightedScore X Y P b c) P := by
  classical
  rw [funext (linWeightedScore_eq_comp X Y P b c)]
  exact hindep.comp
    (fun _ ↦ singleScoreFun (probOne Y P) (probZero Y P)
      (condProbOne X Y P) (condProbZero X Y P) b c)
    (fun _ ↦ measurable_of_finite
      (f := singleScoreFun (probOne Y P) (probZero Y P)
        (condProbOne X Y P) (condProbZero X Y P) b c))

/-- Identical distribution of `linWeightedScore X Y P b c i` and
`linWeightedScore X Y P b c 0` under `P`. -/
theorem identDistrib_linWeightedScore [Fintype α] {X : ℕ → Ω → α} {Y : ℕ → Ω → Fin 2}
    {P : Measure Ω}
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (b c : α → ℝ) (i : ℕ) :
    IdentDistrib (linWeightedScore X Y P b c i) (linWeightedScore X Y P b c 0) P P := by
  classical
  rw [linWeightedScore_eq_comp X Y P b c i, linWeightedScore_eq_comp X Y P b c 0]
  exact (hident i).comp
    (measurable_of_finite
      (f := singleScoreFun (probOne Y P) (probZero Y P)
        (condProbOne X Y P) (condProbZero X Y P) b c))

private lemma measurable_linScoreOne_zero {X : ℕ → Ω → α} {Y : ℕ → Ω → Fin 2}
    (hX0 : Measurable (X 0)) (hY0 : Measurable (Y 0)) (P : Measure Ω) (a : α) :
    Measurable (linScoreOne X Y P a 0) := by
  have hm1 : MeasurableSet {ω' | X 0 ω' = a ∧ Y 0 ω' = 1} :=
    (hX0 (measurableSet_singleton a)).inter (hY0 (measurableSet_singleton 1))
  have hm2 : MeasurableSet {ω' | Y 0 ω' = 1} := hY0 (measurableSet_singleton 1)
  unfold linScoreOne
  exact measurable_const.mul
    (((measurable_one.indicator hm1).sub measurable_const).sub
      (measurable_const.mul ((measurable_one.indicator hm2).sub measurable_const)))

private lemma measurable_linScoreZero_zero {X : ℕ → Ω → α} {Y : ℕ → Ω → Fin 2}
    (hX0 : Measurable (X 0)) (hY0 : Measurable (Y 0)) (P : Measure Ω) (a : α) :
    Measurable (linScoreZero X Y P a 0) := by
  have hm1 : MeasurableSet {ω' | X 0 ω' = a ∧ Y 0 ω' = 0} :=
    (hX0 (measurableSet_singleton a)).inter (hY0 (measurableSet_singleton 0))
  have hm2 : MeasurableSet {ω' | Y 0 ω' = 0} := hY0 (measurableSet_singleton 0)
  unfold linScoreZero
  exact measurable_const.mul
    (((measurable_one.indicator hm1).sub measurable_const).sub
      (measurable_const.mul ((measurable_one.indicator hm2).sub measurable_const)))

omit [MeasurableSpace Ω] in
private lemma abs_indicator_one_le (s : Set Ω) (ω : Ω) :
    |s.indicator (1 : Ω → ℝ) ω| ≤ 1 := by
  by_cases h : ω ∈ s <;> simp [h]

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
private lemma abs_linScoreOne_zero_le (X : ℕ → Ω → α) (Y : ℕ → Ω → Fin 2)
    (P : Measure Ω) (a : α) (ω : Ω) :
    |linScoreOne X Y P a 0 ω| ≤
      |1 / probOne Y P| *
        ((1 + |probOne Y P * condProbOne X Y P a|) +
          |condProbOne X Y P a| * (1 + |probOne Y P|)) := by
  rw [linScoreOne_def, abs_mul]
  have hi1 := abs_indicator_one_le {ω' | X 0 ω' = a ∧ Y 0 ω' = 1} ω
  have hi2 := abs_indicator_one_le {ω' | Y 0 ω' = 1} ω
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc
    |( ({ω' | X 0 ω' = a ∧ Y 0 ω' = 1} : Set Ω).indicator (1 : Ω → ℝ) ω -
          probOne Y P * condProbOne X Y P a) -
        condProbOne X Y P a *
          (({ω' | Y 0 ω' = 1} : Set Ω).indicator (1 : Ω → ℝ) ω - probOne Y P)|
      ≤ |({ω' | X 0 ω' = a ∧ Y 0 ω' = 1} : Set Ω).indicator (1 : Ω → ℝ) ω -
          probOne Y P * condProbOne X Y P a| +
        |condProbOne X Y P a *
          (({ω' | Y 0 ω' = 1} : Set Ω).indicator (1 : Ω → ℝ) ω - probOne Y P)| := abs_sub _ _
    _ ≤ (1 + |probOne Y P * condProbOne X Y P a|) +
          |condProbOne X Y P a| * (1 + |probOne Y P|) := by
      rw [abs_mul]
      gcongr
      · exact (abs_sub _ _).trans (add_le_add hi1 le_rfl)
      · exact (abs_sub _ _).trans (add_le_add hi2 le_rfl)

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
private lemma abs_linScoreZero_zero_le (X : ℕ → Ω → α) (Y : ℕ → Ω → Fin 2)
    (P : Measure Ω) (a : α) (ω : Ω) :
    |linScoreZero X Y P a 0 ω| ≤
      |1 / probZero Y P| *
        ((1 + |probZero Y P * condProbZero X Y P a|) +
          |condProbZero X Y P a| * (1 + |probZero Y P|)) := by
  rw [linScoreZero_def, abs_mul]
  have hi1 := abs_indicator_one_le {ω' | X 0 ω' = a ∧ Y 0 ω' = 0} ω
  have hi2 := abs_indicator_one_le {ω' | Y 0 ω' = 0} ω
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc
    |( ({ω' | X 0 ω' = a ∧ Y 0 ω' = 0} : Set Ω).indicator (1 : Ω → ℝ) ω -
          probZero Y P * condProbZero X Y P a) -
        condProbZero X Y P a *
          (({ω' | Y 0 ω' = 0} : Set Ω).indicator (1 : Ω → ℝ) ω - probZero Y P)|
      ≤ |({ω' | X 0 ω' = a ∧ Y 0 ω' = 0} : Set Ω).indicator (1 : Ω → ℝ) ω -
          probZero Y P * condProbZero X Y P a| +
        |condProbZero X Y P a *
          (({ω' | Y 0 ω' = 0} : Set Ω).indicator (1 : Ω → ℝ) ω - probZero Y P)| := abs_sub _ _
    _ ≤ (1 + |probZero Y P * condProbZero X Y P a|) +
          |condProbZero X Y P a| * (1 + |probZero Y P|) := by
      rw [abs_mul]
      gcongr
      · exact (abs_sub _ _).trans (add_le_add hi1 le_rfl)
      · exact (abs_sub _ _).trans (add_le_add hi2 le_rfl)

/-- Each single-observation score `linWeightedScore X Y P b c 0` is square-integrable under any
finite measure `P`. -/
theorem memLp_two_linWeightedScore [Fintype α] {X : ℕ → Ω → α} {Y : ℕ → Ω → Fin 2}
    {P : Measure Ω} [IsFiniteMeasure P]
    (hX0 : Measurable (X 0)) (hY0 : Measurable (Y 0)) (b c : α → ℝ) :
    MemLp (linWeightedScore X Y P b c 0) 2 P := by
  classical
  have hm : Measurable (linWeightedScore X Y P b c 0) := by
    rw [linWeightedScore_eq_comp]
    exact (measurable_of_finite
      (f := singleScoreFun (probOne Y P) (probZero Y P)
        (condProbOne X Y P) (condProbZero X Y P) b c)).comp (hX0.prodMk hY0)
  let M : ℝ := ∑ a : α,
    ((|1 / probOne Y P| *
        ((1 + |probOne Y P * condProbOne X Y P a|) +
          |condProbOne X Y P a| * (1 + |probOne Y P|))) * |b a| +
      (|1 / probZero Y P| *
        ((1 + |probZero Y P * condProbZero X Y P a|) +
          |condProbZero X Y P a| * (1 + |probZero Y P|))) * |c a|)
  refine MemLp.of_bound hm.aestronglyMeasurable M (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, linWeightedScore_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  have h1 := abs_linScoreOne_zero_le X Y P a ω
  have h0 := abs_linScoreZero_zero_le X Y P a ω
  calc
    |linScoreOne X Y P a 0 ω * b a + linScoreZero X Y P a 0 ω * c a|
      ≤ |linScoreOne X Y P a 0 ω * b a| + |linScoreZero X Y P a 0 ω * c a| := abs_add_le _ _
    _ = |linScoreOne X Y P a 0 ω| * |b a| + |linScoreZero X Y P a 0 ω| * |c a| := by
      rw [abs_mul, abs_mul]
    _ ≤ _ := by gcongr

/-- Under a probability measure `P` with `0 < probOne Y P` and `0 < probZero Y P`, the single-
observation influence score `linWeightedScore X Y P b c 0` has mean zero. -/
theorem integral_linWeightedScore_eq_zero [Fintype α] {X : ℕ → Ω → α} {Y : ℕ → Ω → Fin 2}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hX0 : Measurable (X 0)) (hY0 : Measurable (Y 0))
    (hp0 : 0 < probOne Y P) (hq0 : 0 < probZero Y P) (b c : α → ℝ) :
    ∫ ω, linWeightedScore X Y P b c 0 ω ∂P = 0 := by
  have hint_ind {s : Set Ω} (hs : MeasurableSet s) :
      ∫ ω, s.indicator (1 : Ω → ℝ) ω ∂P = P.real s := by
    rw [integral_indicator_one hs]
  have h1 (a : α) : ∫ ω, linScoreOne X Y P a 0 ω ∂P = 0 := by
    have hm_j : MeasurableSet {ω' | X 0 ω' = a ∧ Y 0 ω' = 1} :=
      (hX0 (measurableSet_singleton a)).inter (hY0 (measurableSet_singleton 1))
    have hm_g : MeasurableSet {ω' | Y 0 ω' = 1} := hY0 (measurableSet_singleton 1)
    have hi_j1 : Integrable ({ω' | X 0 ω' = a ∧ Y 0 ω' = 1}.indicator 1) P :=
      (integrable_const (μ := P) (1 : ℝ)).indicator hm_j
    have hi_g1 : Integrable ({ω' | Y 0 ω' = 1}.indicator 1) P :=
      (integrable_const (μ := P) (1 : ℝ)).indicator hm_g
    have hi_j : Integrable
        (fun ω ↦ ({ω' | X 0 ω' = a ∧ Y 0 ω' = 1} : Set Ω).indicator 1 ω -
          probOne Y P * condProbOne X Y P a) P :=
      hi_j1.sub (integrable_const (probOne Y P * condProbOne X Y P a))
    have hi_g : Integrable
        (fun ω ↦ ({ω' | Y 0 ω' = 1} : Set Ω).indicator 1 ω - probOne Y P) P :=
      hi_g1.sub (integrable_const (probOne Y P))
    simp_rw [linScoreOne_def]
    rw [integral_const_mul (1 / probOne Y P),
      integral_sub hi_j (hi_g.const_mul _),
      integral_sub hi_j1 (integrable_const _),
      integral_const_mul (condProbOne X Y P a),
      integral_sub hi_g1 (integrable_const _),
      hint_ind hm_j, hint_ind hm_g, integral_const, integral_const, probReal_univ, one_smul,
      one_smul, mul_condProbOne hY0 hp0 a, ← probOne_def]
    ring
  have h0 (a : α) : ∫ ω, linScoreZero X Y P a 0 ω ∂P = 0 := by
    have hm_j : MeasurableSet {ω' | X 0 ω' = a ∧ Y 0 ω' = 0} :=
      (hX0 (measurableSet_singleton a)).inter (hY0 (measurableSet_singleton 0))
    have hm_g : MeasurableSet {ω' | Y 0 ω' = 0} := hY0 (measurableSet_singleton 0)
    have hi_j1 : Integrable ({ω' | X 0 ω' = a ∧ Y 0 ω' = 0}.indicator 1) P :=
      (integrable_const (μ := P) (1 : ℝ)).indicator hm_j
    have hi_g1 : Integrable ({ω' | Y 0 ω' = 0}.indicator 1) P :=
      (integrable_const (μ := P) (1 : ℝ)).indicator hm_g
    have hi_j : Integrable
        (fun ω ↦ ({ω' | X 0 ω' = a ∧ Y 0 ω' = 0} : Set Ω).indicator 1 ω -
          probZero Y P * condProbZero X Y P a) P :=
      hi_j1.sub (integrable_const (probZero Y P * condProbZero X Y P a))
    have hi_g : Integrable
        (fun ω ↦ ({ω' | Y 0 ω' = 0} : Set Ω).indicator 1 ω - probZero Y P) P :=
      hi_g1.sub (integrable_const (probZero Y P))
    simp_rw [linScoreZero_def]
    rw [integral_const_mul (1 / probZero Y P),
      integral_sub hi_j (hi_g.const_mul _),
      integral_sub hi_j1 (integrable_const _),
      integral_const_mul (condProbZero X Y P a),
      integral_sub hi_g1 (integrable_const _),
      hint_ind hm_j, hint_ind hm_g, integral_const, integral_const, probReal_univ, one_smul,
      one_smul, mul_condProbZero hY0 hq0 a, ← probZero_def]
    ring
  have h1a (a : α) : Integrable (fun ω ↦ linScoreOne X Y P a 0 ω) P :=
    Integrable.of_bound (measurable_linScoreOne_zero hX0 hY0 P a).aestronglyMeasurable
      (|1 / probOne Y P| *
        ((1 + |probOne Y P * condProbOne X Y P a|) +
          |condProbOne X Y P a| * (1 + |probOne Y P|)))
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact abs_linScoreOne_zero_le X Y P a ω)
  have h0a (a : α) : Integrable (fun ω ↦ linScoreZero X Y P a 0 ω) P :=
    Integrable.of_bound (measurable_linScoreZero_zero hX0 hY0 P a).aestronglyMeasurable
      (|1 / probZero Y P| *
        ((1 + |probZero Y P * condProbZero X Y P a|) +
          |condProbZero X Y P a| * (1 + |probZero Y P|)))
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact abs_linScoreZero_zero_le X Y P a ω)
  have hsum_zero : ∀ s : Finset α,
      ∫ ω, ∑ a ∈ s, (linScoreOne X Y P a 0 ω * b a + linScoreZero X Y P a 0 ω * c a) ∂P = 0 := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      have hterm : Integrable
          (fun ω ↦ linScoreOne X Y P a 0 ω * b a + linScoreZero X Y P a 0 ω * c a) P :=
        ((h1a a).mul_const (b a)).add ((h0a a).mul_const (c a))
      have hrest : Integrable
          (fun ω ↦ ∑ x ∈ s,
            (linScoreOne X Y P x 0 ω * b x + linScoreZero X Y P x 0 ω * c x)) P := by
        clear ha ih
        induction s using Finset.induction_on with
        | empty => simp
        | @insert x s hx ihs =>
          simp_rw [Finset.sum_insert hx]
          exact (((h1a x).mul_const (b x)).add ((h0a x).mul_const (c x))).add ihs
      rw [integral_add hterm hrest, ih, add_zero,
        integral_add ((h1a a).mul_const _) ((h0a a).mul_const _),
        integral_mul_const, integral_mul_const, h1 a, h0 a, zero_mul, zero_mul, add_zero]
  simp_rw [linWeightedScore_def]
  exact hsum_zero Finset.univ

/-- The variance of `linWeightedScore X Y P b c 0` equals `linAsympVar X Y P b c`. -/
theorem variance_linWeightedScore_eq_linAsympVar [Fintype α] {X : ℕ → Ω → α} {Y : ℕ → Ω → Fin 2}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hX0 : Measurable (X 0)) (hY0 : Measurable (Y 0))
    (hp0 : 0 < probOne Y P) (hq0 : 0 < probZero Y P) (b c : α → ℝ) :
    Var[linWeightedScore X Y P b c 0; P] = linAsympVar X Y P b c := by
  classical
  have hm : AEMeasurable (linWeightedScore X Y P b c 0) P := by
    rw [linWeightedScore_eq_comp]
    exact ((measurable_of_finite
      (f := singleScoreFun (probOne Y P) (probZero Y P)
        (condProbOne X Y P) (condProbZero X Y P) b c)).comp (hX0.prodMk hY0)).aemeasurable
  rw [variance_eq_integral hm, integral_linWeightedScore_eq_zero hX0 hY0 hp0 hq0 b c]
  simp [linAsympVar_def]

end Moments

/-! ### 3. Linearization error bounds (`26.11.8`–`26.11.19`) and Lemma 3 -/

section LinearizationBounds

private lemma linear_ratio_remainder_bound {jhat phat p pa : ℝ} {n : ℕ}
    (hp : 0 < p) (hn : n ≠ 0)
    (hz_le : |(phat - p) / p| ≤ 1 / 2) :
    |Real.sqrt (n : ℝ) * (jhat / phat - pa) -
        ((Real.sqrt (n : ℝ))⁻¹ *
          ((1 / p) * ((n : ℝ) * (jhat - p * pa) - pa * ((n : ℝ) * (phat - p)))))| ≤
      |((jhat - p * pa) / p) * ((phat - p) / p)| * Real.sqrt (n : ℝ) +
        2 * Real.sqrt (n : ℝ) * (|jhat| / p) * ((phat - p) / p) ^ 2 := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn_pos
  have hsqrt_sq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
    Real.mul_self_sqrt hn_pos.le
  set z : ℝ := (phat - p) / p
  have h1z : 1 / 2 ≤ 1 + z := by linarith [(abs_le.1 hz_le).1]
  have h1z_pos : 0 < 1 + z := by linarith
  have hphat_eq : phat = p * (1 + z) := by dsimp only [z]; field_simp [hp.ne']; ring
  have hlin_eq :
      (Real.sqrt (n : ℝ))⁻¹ *
        ((1 / p) * ((n : ℝ) * (jhat - p * pa) - pa * ((n : ℝ) * (phat - p)))) =
      Real.sqrt (n : ℝ) * ((jhat - p * pa) / p - pa * z) := by
    have hmul_inv : (Real.sqrt (n : ℝ))⁻¹ * (n : ℝ) = Real.sqrt (n : ℝ) := by
      calc
        (Real.sqrt (n : ℝ))⁻¹ * (n : ℝ)
          = (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by rw [hsqrt_sq]
        _ = Real.sqrt (n : ℝ) := inv_mul_cancel_left₀ hsqrt_pos.ne' _
    calc
      (Real.sqrt (n : ℝ))⁻¹ *
          ((1 / p) * ((n : ℝ) * (jhat - p * pa) - pa * ((n : ℝ) * (phat - p))))
        = ((Real.sqrt (n : ℝ))⁻¹ * (n : ℝ)) *
            ((1 / p) * ((jhat - p * pa) - pa * (phat - p))) := by ring
      _ = Real.sqrt (n : ℝ) * ((jhat - p * pa) / p - pa * z) := by
          rw [hmul_inv]
          dsimp only [z]
          field_simp [hp.ne']
  have hid :
      Real.sqrt (n : ℝ) * (jhat / phat - pa) -
        Real.sqrt (n : ℝ) * ((jhat - p * pa) / p - pa * z) =
      -((jhat - p * pa) / p) * z * Real.sqrt (n : ℝ) +
        Real.sqrt (n : ℝ) * (jhat / p) * (z ^ 2 / (1 + z)) := by
    rw [hphat_eq]
    field_simp [hp.ne', h1z_pos.ne']
    ring
  rw [hlin_eq, hid]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · dsimp only [z]
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hsqrt_pos]
  · rw [abs_mul, abs_mul, abs_of_pos hsqrt_pos, abs_div, abs_div, abs_pow, abs_of_pos h1z_pos]
    have hinv_le : z ^ 2 / (1 + z) ≤ 2 * z ^ 2 := by
      rw [div_le_iff₀ h1z_pos]; nlinarith [sq_nonneg z]
    calc
      Real.sqrt (n : ℝ) * (|jhat| / |p|) * (|z| ^ 2 / (1 + z))
        = Real.sqrt (n : ℝ) * (|jhat| / p) * (z ^ 2 / (1 + z)) := by
          rw [abs_of_pos hp, sq_abs]
      _ ≤ Real.sqrt (n : ℝ) * (|jhat| / p) * (2 * z ^ 2) := by gcongr
      _ = 2 * Real.sqrt (n : ℝ) * (|jhat| / p) * z ^ 2 := by ring

private lemma quarter_sqrt_decay_ratio_lin {Ω α : Type*} [Finite α] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {empGrp : ℕ → Ω → ℝ} {empJnt empPr : ℕ → Ω → α → ℝ}
    {linSum : α → ℕ → Ω → ℝ} {p Mpq : ℝ} {pVec : α → ℝ}
    (hp : 0 < p) (hpVec : ∀ a, 0 < pVec a) (hMpq : 0 < Mpq)
    (hdiv : ∀ n ω a, empPr n ω a = empJnt n ω a / empGrp n ω)
    (hj_nonneg : ∀ n ω a, 0 ≤ empJnt n ω a)
    (hlin : ∀ n ω a, linSum a n ω =
      (Real.sqrt (n : ℝ))⁻¹ *
        ((1 / p) *
          ((n : ℝ) * (empJnt n ω a - p * pVec a) - pVec a * ((n : ℝ) * (empGrp n ω - p)))))
    (hgrp : ∀ {g : ℝ}, 0 < g → ∀ n : ℕ,
      P.real {ω | g < |empGrp n ω - p|} ≤ 2 * Real.exp (-(n : ℝ) * g ^ 2 / (2 * Mpq ^ 2)))
    (hjnt : ∀ {g : ℝ}, 0 < g → ∀ (n : ℕ) (a : α),
      P.real {ω | g < |empJnt n ω a - p * pVec a|} ≤
        2 * Real.exp (-(n : ℝ) * g ^ 2 /
          (2 * (max (p * probMax pVec) (1 - p * probMin pVec)) ^ 2)))
    {ε : ℝ} (hε : 0 < ε) (a : α) :
    ∃ C₁ > 0, ∃ C > 0, ∀ n : ℕ,
      P.real {ω | ε < |Real.sqrt (n : ℝ) * (empPr n ω a - pVec a) - linSum a n ω|} ≤
        C₁ * Real.exp (-C * Real.sqrt (n : ℝ)) := by
  have hne : Nonempty α := ⟨a⟩
  have hpa : 0 < pVec a := hpVec a
  set Mj := max (p * probMax pVec) (1 - p * probMin pVec)
  have hMj : 0 < Mj :=
    (by positivity : (0 : ℝ) < 1 / 2).trans_le (half_le_max_mul_probMax_sub_probMin pVec hp.le)
  let c1 : ℝ := p * Real.sqrt (ε / 3)
  let c2 : ℝ := p * Real.sqrt (ε / (12 * pVec a))
  let c3 : ℝ := p * pVec a
  have hc1 : 0 < c1 := by positivity
  have hc2 : 0 < c2 := by positivity
  have hc3 : 0 < c3 := by positivity
  let A1 : ℝ := 1 / (2 * Mpq ^ 2)
  let A2 : ℝ := 1 / (2 * Mj ^ 2)
  let B1 : ℝ := (p / 2) ^ 2 / (2 * Mpq ^ 2)
  let B2 : ℝ := c3 ^ 2 / (2 * Mj ^ 2)
  have hA1 : 0 < A1 := by positivity
  have hA2 : 0 < A2 := by positivity
  have hB1 : 0 < B1 := by positivity
  have hB2 : 0 < B2 := by positivity
  let C : ℝ := min (min (A1 * c1 ^ 2) B1) (min (min (A2 * c1 ^ 2) (A1 * c2 ^ 2)) B2)
  have hC : 0 < C :=
    lt_min (lt_min (by positivity) hB1) (lt_min (lt_min (by positivity) (by positivity)) hB2)
  refine ⟨10, by norm_num, C, hC, fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · have hempty :
        {ω : Ω | ε < |Real.sqrt ((0 : ℕ) : ℝ) * (empPr 0 ω a - pVec a) - linSum a 0 ω|} = ∅ := by
      ext ω
      simp only [Nat.cast_zero, Real.sqrt_zero, zero_mul, hlin, inv_zero, zero_sub, abs_neg,
        abs_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact hε.le
    rw [hempty, measureReal_empty]; positivity
  · have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn_pos
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      rw [Real.sqrt_le_iff]
      exact ⟨Nat.cast_nonneg n, by
        have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hn); nlinarith⟩
    have hq_pos : 0 < ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by positivity
    have hsq_q : (((n : ℝ) ^ (1 / 4 : ℝ))⁻¹) ^ 2 = (Real.sqrt (n : ℝ))⁻¹ := by
      rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, Real.sqrt_eq_rpow]; norm_num
    have hn_mul_inv_sqrt : (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹ = Real.sqrt (n : ℝ) := by
      calc
        (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹
          = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * (Real.sqrt (n : ℝ))⁻¹ := by
            rw [Real.mul_self_sqrt hn_pos.le]
        _ = Real.sqrt (n : ℝ) := mul_inv_cancel_right₀ hsqrt_pos.ne' _
    let E1 : Set Ω := {ω | c1 * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ < |empGrp n ω - p|}
    let E2 : Set Ω := {ω | p / 2 < |empGrp n ω - p|}
    let E3 : Set Ω := {ω | c1 * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ < |empJnt n ω a - p * pVec a|}
    let E4 : Set Ω := {ω | c2 * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ < |empGrp n ω - p|}
    let E5 : Set Ω := {ω | c3 < |empJnt n ω a - p * pVec a|}
    have hsub :
        {ω : Ω | ε < |Real.sqrt (n : ℝ) * (empPr n ω a - pVec a) - linSum a n ω|} ⊆
          (E1 ∪ E2) ∪ (E3 ∪ E4 ∪ E5) := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω
      by_cases hE2 : ω ∈ E2
      · exact Or.inl (Or.inr hE2)
      · by_cases hE1 : ω ∈ E1
        · exact Or.inl (Or.inl hE1)
        · by_cases hE3 : ω ∈ E3
          · exact Or.inr (Or.inl (Or.inl hE3))
          · by_cases hE4 : ω ∈ E4
            · exact Or.inr (Or.inl (Or.inr hE4))
            · by_cases hE5 : ω ∈ E5
              · exact Or.inr (Or.inr hE5)
              · exfalso
                simp only [E1, E2, E3, E4, E5, Set.mem_ofPred_eq, not_lt] at hE1 hE2 hE3 hE4 hE5
                have hz_le : |(empGrp n ω - p) / p| ≤ 1 / 2 := by
                  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]; linarith
                have hj_le : |empJnt n ω a| ≤ 2 * (p * pVec a) := by
                  rw [abs_of_nonneg (hj_nonneg n ω a)]
                  linarith [(abs_le.1 hE5).2]
                have hrem := linear_ratio_remainder_bound
                  (jhat := empJnt n ω a) (phat := empGrp n ω) (p := p) (pa := pVec a)
                  hp hn hz_le
                rw [← hdiv n ω a, ← hlin n ω a] at hrem
                have ht1 : |((empJnt n ω a - p * pVec a) / p) * ((empGrp n ω - p) / p)| *
                    Real.sqrt (n : ℝ) ≤ ε / 3 := by
                  rw [abs_mul, abs_div, abs_div, abs_of_pos hp]
                  have hprod : |empJnt n ω a - p * pVec a| / p * (|empGrp n ω - p| / p) ≤
                      (c1 * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ / p) *
                        (c1 * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ / p) := by gcongr
                  have hrhs : (c1 * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ / p) *
                      (c1 * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ / p) * Real.sqrt (n : ℝ) = ε / 3 := by
                    dsimp only [c1]
                    calc
                      (p * Real.sqrt (ε / 3) * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ / p) *
                          (p * Real.sqrt (ε / 3) * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ / p) *
                          Real.sqrt (n : ℝ)
                        = (Real.sqrt (ε / 3) * Real.sqrt (ε / 3)) *
                            ((((n : ℝ) ^ (1 / 4 : ℝ))⁻¹) ^ 2 * Real.sqrt (n : ℝ)) := by
                          field_simp [hp.ne']
                      _ = (ε / 3) * ((Real.sqrt (n : ℝ))⁻¹ * Real.sqrt (n : ℝ)) := by
                          rw [Real.mul_self_sqrt (by positivity), hsq_q]
                      _ = ε / 3 := by rw [inv_mul_cancel₀ hsqrt_pos.ne', mul_one]
                  nlinarith
                have ht2 : 2 * Real.sqrt (n : ℝ) * (|empJnt n ω a| / p) *
                    ((empGrp n ω - p) / p) ^ 2 ≤ ε / 3 := by
                  have hj_div : |empJnt n ω a| / p ≤ 2 * pVec a := by
                    rw [div_le_iff₀ hp]; linarith
                  have hz_abs : |(empGrp n ω - p) / p| ≤
                      c2 * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ / p := by
                    rw [abs_div, abs_of_pos hp]
                    exact div_le_div_of_nonneg_right hE4 hp.le
                  have hz_sq : ((empGrp n ω - p) / p) ^ 2 ≤
                      (c2 * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ / p) ^ 2 :=
                    sq_le_sq.2 (hz_abs.trans (le_abs_self _))
                  have hrhs : 2 * Real.sqrt (n : ℝ) * (2 * pVec a) *
                      (c2 * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ / p) ^ 2 = ε / 3 := by
                    dsimp only [c2]
                    calc
                      2 * Real.sqrt (n : ℝ) * (2 * pVec a) *
                          (p * Real.sqrt (ε / (12 * pVec a)) * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ / p) ^ 2
                        = 4 * pVec a * (Real.sqrt (ε / (12 * pVec a))) ^ 2 *
                            (Real.sqrt (n : ℝ) * (((n : ℝ) ^ (1 / 4 : ℝ))⁻¹) ^ 2) := by
                          field_simp [hp.ne']; ring
                      _ = 4 * pVec a * (ε / (12 * pVec a)) *
                            (Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹) := by
                          rw [Real.sq_sqrt (by positivity), hsq_q]
                      _ = ε / 3 := by
                          rw [mul_inv_cancel₀ hsqrt_pos.ne', mul_one]
                          field_simp [hpa.ne']; ring
                  have hstep : 2 * Real.sqrt (n : ℝ) * (|empJnt n ω a| / p) *
                      ((empGrp n ω - p) / p) ^ 2 ≤
                      2 * Real.sqrt (n : ℝ) * (2 * pVec a) *
                        (c2 * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ / p) ^ 2 := by gcongr
                  linarith
                linarith
    have hE1_le : P.real E1 ≤ 2 * Real.exp (-C * Real.sqrt (n : ℝ)) := by
      refine (hgrp (by positivity) n).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
        (by norm_num))
      have hm : -(n : ℝ) * (c1 * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹) ^ 2 / (2 * Mpq ^ 2) =
          -(A1 * c1 ^ 2) * Real.sqrt (n : ℝ) := by
        dsimp only [A1]
        rw [show -(n : ℝ) * (c1 * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹) ^ 2 / (2 * Mpq ^ 2) =
            -(1 / (2 * Mpq ^ 2)) * ((n : ℝ) * (((n : ℝ) ^ (1 / 4 : ℝ))⁻¹) ^ 2) * c1 ^ 2 by ring,
          hsq_q, hn_mul_inv_sqrt]
        ring
      rw [hm]
      have hC_le : C ≤ A1 * c1 ^ 2 := (min_le_left _ _).trans (min_le_left _ _)
      nlinarith [Real.sqrt_nonneg (n : ℝ)]
    have hE2_le : P.real E2 ≤ 2 * Real.exp (-C * Real.sqrt (n : ℝ)) := by
      refine (hgrp (by positivity) n).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
        (by norm_num))
      have hm : -(n : ℝ) * (p / 2) ^ 2 / (2 * Mpq ^ 2) = -B1 * (n : ℝ) := by
        dsimp only [B1]; ring
      rw [hm]
      have hC_le : C ≤ B1 := (min_le_left _ _).trans (min_le_right _ _)
      nlinarith [Real.sqrt_nonneg (n : ℝ)]
    have hE3_le : P.real E3 ≤ 2 * Real.exp (-C * Real.sqrt (n : ℝ)) := by
      refine (hjnt (by positivity) n a).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
        (by norm_num))
      have hm : -(n : ℝ) * (c1 * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹) ^ 2 / (2 * Mj ^ 2) =
          -(A2 * c1 ^ 2) * Real.sqrt (n : ℝ) := by
        dsimp only [A2]
        rw [show -(n : ℝ) * (c1 * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹) ^ 2 / (2 * Mj ^ 2) =
            -(1 / (2 * Mj ^ 2)) * ((n : ℝ) * (((n : ℝ) ^ (1 / 4 : ℝ))⁻¹) ^ 2) * c1 ^ 2 by ring,
          hsq_q, hn_mul_inv_sqrt]
        ring
      rw [hm]
      have hC_le : C ≤ A2 * c1 ^ 2 :=
        (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
      nlinarith [Real.sqrt_nonneg (n : ℝ)]
    have hE4_le : P.real E4 ≤ 2 * Real.exp (-C * Real.sqrt (n : ℝ)) := by
      refine (hgrp (by positivity) n).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
        (by norm_num))
      have hm : -(n : ℝ) * (c2 * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹) ^ 2 / (2 * Mpq ^ 2) =
          -(A1 * c2 ^ 2) * Real.sqrt (n : ℝ) := by
        dsimp only [A1]
        rw [show -(n : ℝ) * (c2 * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹) ^ 2 / (2 * Mpq ^ 2) =
            -(1 / (2 * Mpq ^ 2)) * ((n : ℝ) * (((n : ℝ) ^ (1 / 4 : ℝ))⁻¹) ^ 2) * c2 ^ 2 by ring,
          hsq_q, hn_mul_inv_sqrt]
        ring
      rw [hm]
      have hC_le : C ≤ A1 * c2 ^ 2 :=
        (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
      nlinarith [Real.sqrt_nonneg (n : ℝ)]
    have hE5_le : P.real E5 ≤ 2 * Real.exp (-C * Real.sqrt (n : ℝ)) := by
      refine (hjnt hc3 n a).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
        (by norm_num))
      have hm : -(n : ℝ) * c3 ^ 2 / (2 * Mj ^ 2) = -B2 * (n : ℝ) := by
        dsimp only [B2]; ring
      rw [hm]
      have hC_le : C ≤ B2 := (min_le_right _ _).trans (min_le_right _ _)
      nlinarith [Real.sqrt_nonneg (n : ℝ)]
    calc
      P.real {ω | ε < |Real.sqrt (n : ℝ) * (empPr n ω a - pVec a) - linSum a n ω|}
        ≤ P.real ((E1 ∪ E2) ∪ (E3 ∪ E4 ∪ E5)) := measureReal_mono hsub
      _ ≤ P.real (E1 ∪ E2) + P.real (E3 ∪ E4 ∪ E5) := measureReal_union_le _ _
      _ ≤ (P.real E1 + P.real E2) + (P.real (E3 ∪ E4) + P.real E5) :=
          add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)
      _ ≤ (P.real E1 + P.real E2) + ((P.real E3 + P.real E4) + P.real E5) :=
          add_le_add le_rfl (add_le_add (measureReal_union_le _ _) le_rfl)
      _ ≤ 10 * Real.exp (-C * Real.sqrt (n : ℝ)) := by linarith

private lemma linSumOne_eq_expr {Ω α : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → α) (Y : ℕ → Ω → Fin 2) (P : Measure Ω) (a : α) (n : ℕ) (ω : Ω) :
    linSumOne X Y P a n ω =
      (Real.sqrt (n : ℝ))⁻¹ *
        ((1 / probOne Y P) *
          ((n : ℝ) * (empJointOne X Y n ω a - probOne Y P * condProbOne X Y P a) -
            condProbOne X Y P a * ((n : ℝ) * (empGroupOne Y n ω - probOne Y P)))) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [linSumOne_def]
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    simp only [linSumOne_def, linScoreOne_def, empJointOne_def, empGroupOne_def,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum]
    field_simp [hn_ne]

private lemma linSumZero_eq_expr {Ω α : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → α) (Y : ℕ → Ω → Fin 2) (P : Measure Ω) (a : α) (n : ℕ) (ω : Ω) :
    linSumZero X Y P a n ω =
      (Real.sqrt (n : ℝ))⁻¹ *
        ((1 / probZero Y P) *
          ((n : ℝ) * (empJointZero X Y n ω a - probZero Y P * condProbZero X Y P a) -
            condProbZero X Y P a * ((n : ℝ) * (empGroupZero Y n ω - probZero Y P)))) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [linSumZero_def]
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    simp only [linSumZero_def, linScoreZero_def, empJointZero_def, empGroupZero_def,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum]
    field_simp [hn_ne]

private lemma exists_sqrt_decay_finset_sum {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (s : Finset ι) (f : ι → ℕ → Ω → ℝ)
    (hf : ∀ a ∈ s, ∀ ε > 0, ∃ C₁ > 0, ∃ C > 0, ∀ n : ℕ,
      P.real {ω | ε < |f a n ω|} ≤ C₁ * Real.exp (-C * Real.sqrt (n : ℝ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C₁ > 0, ∃ C > 0, ∀ n : ℕ,
      P.real {ω | ε < |∑ a ∈ s, f a n ω|} ≤ C₁ * Real.exp (-C * Real.sqrt (n : ℝ)) := by
  classical
  induction s using Finset.induction_on generalizing ε with
  | empty =>
    refine ⟨1, zero_lt_one, 1, zero_lt_one, fun n ↦ ?_⟩
    have hempty : {ω : Ω | ε < |∑ a ∈ (∅ : Finset ι), f a n ω|} = ∅ := by
      ext ω; simp [not_lt_of_ge hε.le]
    rw [hempty, measureReal_empty]; positivity
  | @insert a s ha ih =>
    obtain ⟨C1a, hC1a, Ca, hCa, hbound_a⟩ := hf a (Finset.mem_insert_self a s) (ε / 2) (half_pos hε)
    obtain ⟨C1s, hC1s, Cs, hCs, hbound_s⟩ :=
      ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)) (half_pos hε)
    refine ⟨C1a + C1s, add_pos hC1a hC1s, min Ca Cs, lt_min hCa hCs, fun n ↦ ?_⟩
    have hsub : {ω : Ω | ε < |∑ b ∈ insert a s, f b n ω|} ⊆
        {ω | ε / 2 < |f a n ω|} ∪ {ω | ε / 2 < |∑ b ∈ s, f b n ω|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.sum_insert ha] at hω ⊢
      by_contra! hnot
      linarith [abs_add_le (f a n ω) (∑ b ∈ s, f b n ω)]
    have e1 : Real.exp (-Ca * Real.sqrt (n : ℝ)) ≤
        Real.exp (-min Ca Cs * Real.sqrt (n : ℝ)) := by
      refine Real.exp_le_exp.2 ?_
      nlinarith [min_le_left Ca Cs, Real.sqrt_nonneg (n : ℝ)]
    have e2 : Real.exp (-Cs * Real.sqrt (n : ℝ)) ≤
        Real.exp (-min Ca Cs * Real.sqrt (n : ℝ)) := by
      refine Real.exp_le_exp.2 ?_
      nlinarith [min_le_right Ca Cs, Real.sqrt_nonneg (n : ℝ)]
    calc
      P.real {ω | ε < |∑ b ∈ insert a s, f b n ω|}
        ≤ P.real ({ω | ε / 2 < |f a n ω|} ∪ {ω | ε / 2 < |∑ b ∈ s, f b n ω|}) :=
          measureReal_mono hsub
      _ ≤ P.real {ω | ε / 2 < |f a n ω|} + P.real {ω | ε / 2 < |∑ b ∈ s, f b n ω|} :=
          measureReal_union_le _ _
      _ ≤ C1a * Real.exp (-Ca * Real.sqrt (n : ℝ)) + C1s * Real.exp (-Cs * Real.sqrt (n : ℝ)) :=
          add_le_add (hbound_a n) (hbound_s n)
      _ ≤ C1a * Real.exp (-min Ca Cs * Real.sqrt (n : ℝ)) +
            C1s * Real.exp (-min Ca Cs * Real.sqrt (n : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left e1 hC1a.le) (mul_le_mul_of_nonneg_left e2 hC1s.le)
      _ = (C1a + C1s) * Real.exp (-min Ca Cs * Real.sqrt (n : ℝ)) := by ring

section MainLinearization

variable {Ω α : Type*} [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → α} {Y : ℕ → Ω → Fin 2}

/-- **Equation (`26.11.18`) of `arXiv:2401.16524v1`**: quarter-power sub-exponential tail decay
for the linearization error $\sqrt{n}(\hat{p}_{a, n} - p_a) - y_{a, n}$ in group `1`. -/
theorem exists_sqrt_decay_linSumOne_sub
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hp0 : 0 < probOne Y P) (hpVec0 : ∀ a, 0 < condProbOne X Y P a)
    {ε : ℝ} (hε : 0 < ε) (a : α) :
    ∃ C₁ > 0, ∃ C > 0, ∀ n : ℕ,
      P.real {ω | ε < |Real.sqrt (n : ℝ) * (empProbOne X Y n ω a - condProbOne X Y P a) -
        linSumOne X Y P a n ω|} ≤ C₁ * Real.exp (-C * Real.sqrt (n : ℝ)) :=
  quarter_sqrt_decay_ratio_lin hp0 hpVec0
    ((by positivity : (0 : ℝ) < 1 / 2).trans_le (half_le_max_probOne_probZero (P := P) (hY 0)))
    (empProbOne_eq_empJointOne_div X Y) (empJointOne_nonneg X Y)
    (fun n ω a' ↦ linSumOne_eq_expr X Y P a' n ω)
    (fun hg n' ↦ measureReal_abs_empGroupOne_sub_gt hY hindep hident hg n')
    (fun hg n' a' ↦ measureReal_abs_empJointOne_sub_gt hX hY hindep hident hp0 hg n' a')
    hε a

/-- **Equation (`26.11.19`) of `arXiv:2401.16524v1`**: quarter-power sub-exponential tail decay
for the linearization error $\sqrt{n}(\hat{q}_{a, n} - q_a) - y'_{a, n}$ in group `0`. -/
theorem exists_sqrt_decay_linSumZero_sub
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hq0 : 0 < probZero Y P) (hqVec0 : ∀ a, 0 < condProbZero X Y P a)
    {ε : ℝ} (hε : 0 < ε) (a : α) :
    ∃ C₁ > 0, ∃ C > 0, ∀ n : ℕ,
      P.real {ω | ε < |Real.sqrt (n : ℝ) * (empProbZero X Y n ω a - condProbZero X Y P a) -
        linSumZero X Y P a n ω|} ≤ C₁ * Real.exp (-C * Real.sqrt (n : ℝ)) :=
  quarter_sqrt_decay_ratio_lin hq0 hqVec0
    ((by positivity : (0 : ℝ) < 1 / 2).trans_le (half_le_max_probOne_probZero (P := P) (hY 0)))
    (empProbZero_eq_empJointZero_div X Y) (empJointZero_nonneg X Y)
    (fun n ω a' ↦ linSumZero_eq_expr X Y P a' n ω)
    (fun hg n' ↦ (measureReal_abs_empGroupZero_sub_gt hY hindep hident hg n').trans_eq (by
      rw [max_comm (probOne Y P) (probZero Y P)]))
    (fun hg n' a' ↦ measureReal_abs_empJointZero_sub_gt hX hY hindep hident hq0 hg n' a')
    hε a

end MainLinearization

/-- Quarter-power sub-exponential tail decay for the weighted linear approximation error between
$\sqrt{n}\sum_a ((\hat{p}_{a, n} - p_a) b_a + (\hat{q}_{a, n} - q_a) c_a)$ and
`linWeightedSum X Y P b c n`. -/
theorem exists_sqrt_decay_linWeightedSum_sub {Ω α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → α} {Y : ℕ → Ω → Fin 2}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hp0 : 0 < probOne Y P) (hq0 : 0 < probZero Y P)
    (hpVec0 : ∀ a, 0 < condProbOne X Y P a) (hqVec0 : ∀ a, 0 < condProbZero X Y P a)
    (b c : α → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C₁ > 0, ∃ C > 0, ∀ n : ℕ,
      P.real {ω | ε < |Real.sqrt (n : ℝ) *
        ∑ a : α, ((empProbOne X Y n ω a - condProbOne X Y P a) * b a +
          (empProbZero X Y n ω a - condProbZero X Y P a) * c a) -
        linWeightedSum X Y P b c n ω|} ≤ C₁ * Real.exp (-C * Real.sqrt (n : ℝ)) := by
  let f : α → ℕ → Ω → ℝ := fun a n ω ↦
    (Real.sqrt (n : ℝ) * (empProbOne X Y n ω a - condProbOne X Y P a) - linSumOne X Y P a n ω) *
        b a +
      (Real.sqrt (n : ℝ) * (empProbZero X Y n ω a - condProbZero X Y P a) -
          linSumZero X Y P a n ω) * c a
  have hsum_eq : ∀ (n : ℕ) (ω : Ω),
      Real.sqrt (n : ℝ) *
        ∑ a : α, ((empProbOne X Y n ω a - condProbOne X Y P a) * b a +
          (empProbZero X Y n ω a - condProbZero X Y P a) * c a) -
        linWeightedSum X Y P b c n ω = ∑ a : α, f a n ω := fun n ω ↦ by
    simp only [f, linWeightedSum_def, linWeightedScore_def, linSumOne_def, linSumZero_def,
      Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
    ring
  simp_rw [hsum_eq]
  refine exists_sqrt_decay_finset_sum Finset.univ f (fun a _ δ hδ ↦ ?_) hε
  obtain ⟨C1p, hC1p, Cp, hCp, hbp⟩ :=
    exists_sqrt_decay_linSumOne_sub hX hY hindep hident hp0 hpVec0
      (show 0 < δ / (2 * (|b a| + 1)) by positivity) a
  obtain ⟨C1q, hC1q, Cq, hCq, hbq⟩ :=
    exists_sqrt_decay_linSumZero_sub hX hY hindep hident hq0 hqVec0
      (show 0 < δ / (2 * (|c a| + 1)) by positivity) a
  refine ⟨C1p + C1q, add_pos hC1p hC1q, min Cp Cq, lt_min hCp hCq, fun n ↦ ?_⟩
  have hsub : {ω : Ω | δ < |f a n ω|} ⊆
      {ω | δ / (2 * (|b a| + 1)) <
        |Real.sqrt (n : ℝ) * (empProbOne X Y n ω a - condProbOne X Y P a) -
          linSumOne X Y P a n ω|} ∪
      {ω | δ / (2 * (|c a| + 1)) <
        |Real.sqrt (n : ℝ) * (empProbZero X Y n ω a - condProbZero X Y P a) -
          linSumZero X Y P a n ω|} := by
    intro ω hω
    simp only [f, Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra! hnot
    obtain ⟨h1, h2⟩ := hnot
    have h1' : |Real.sqrt (n : ℝ) * (empProbOne X Y n ω a - condProbOne X Y P a) -
        linSumOne X Y P a n ω| * |b a| ≤ δ / 2 := by
      have hm1 : |Real.sqrt (n : ℝ) * (empProbOne X Y n ω a - condProbOne X Y P a) -
          linSumOne X Y P a n ω| * |b a| ≤
          (δ / (2 * (|b a| + 1))) * (|b a| + 1) := by gcongr; linarith [abs_nonneg (b a)]
      have hrhs : (δ / (2 * (|b a| + 1))) * (|b a| + 1) = δ / 2 := by
        field_simp [(by positivity : |b a| + 1 ≠ 0)]
      linarith
    have h2' : |Real.sqrt (n : ℝ) * (empProbZero X Y n ω a - condProbZero X Y P a) -
        linSumZero X Y P a n ω| * |c a| ≤ δ / 2 := by
      have hm2 : |Real.sqrt (n : ℝ) * (empProbZero X Y n ω a - condProbZero X Y P a) -
          linSumZero X Y P a n ω| * |c a| ≤
          (δ / (2 * (|c a| + 1))) * (|c a| + 1) := by gcongr; linarith [abs_nonneg (c a)]
      have hrhs : (δ / (2 * (|c a| + 1))) * (|c a| + 1) = δ / 2 := by
        field_simp [(by positivity : |c a| + 1 ≠ 0)]
      linarith
    have htri := abs_add_le
      ((Real.sqrt (n : ℝ) * (empProbOne X Y n ω a - condProbOne X Y P a) -
        linSumOne X Y P a n ω) * b a)
      ((Real.sqrt (n : ℝ) * (empProbZero X Y n ω a - condProbZero X Y P a) -
        linSumZero X Y P a n ω) * c a)
    rw [abs_mul, abs_mul] at htri
    linarith
  have ep : Real.exp (-Cp * Real.sqrt (n : ℝ)) ≤
      Real.exp (-min Cp Cq * Real.sqrt (n : ℝ)) := by
    refine Real.exp_le_exp.2 ?_; nlinarith [min_le_left Cp Cq, Real.sqrt_nonneg (n : ℝ)]
  have eq : Real.exp (-Cq * Real.sqrt (n : ℝ)) ≤
      Real.exp (-min Cp Cq * Real.sqrt (n : ℝ)) := by
    refine Real.exp_le_exp.2 ?_; nlinarith [min_le_right Cp Cq, Real.sqrt_nonneg (n : ℝ)]
  calc
    P.real {ω | δ < |f a n ω|}
      ≤ P.real _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ C1p * Real.exp (-Cp * Real.sqrt (n : ℝ)) + C1q * Real.exp (-Cq * Real.sqrt (n : ℝ)) :=
        add_le_add (hbp n) (hbq n)
    _ ≤ (C1p + C1q) * Real.exp (-min Cp Cq * Real.sqrt (n : ℝ)) := by
        have := mul_le_mul_of_nonneg_left ep hC1p.le
        have := mul_le_mul_of_nonneg_left eq hC1q.le
        linarith

/-- **Lemma 3 of `arXiv:2401.16524v1`**: for any weight vectors `b c : α → ℝ`,
the normalized empirical linear combination
$\sqrt{n}\sum_a ((\hat{p}_{a, n} - p_a) b_a + (\hat{q}_{a, n} - q_a) c_a)$ converges in
distribution to a centered Gaussian law $\mathcal{N}(0, \sigma^2(b, c))$ with variance
$\sigma^2(b, c) = \text{linAsympVar}(X, Y, P, b, c)$. -/
theorem lemma_three_clt {Ω α Ω' : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → α} {Y : ℕ → Ω → Fin 2} {Z : Ω' → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hp0 : 0 < probOne Y P) (hq0 : 0 < probZero Y P)
    (hpVec0 : ∀ a, 0 < condProbOne X Y P a) (hqVec0 : ∀ a, 0 < condProbZero X Y P a)
    (b c : α → ℝ)
    (hZ : HasLaw Z (gaussianReal 0 ⟨linAsympVar X Y P b c, linAsympVar_nonneg X Y P b c⟩) P') :
    TendstoInDistribution
      (fun (n : ℕ) (ω : Ω) ↦ Real.sqrt (n : ℝ) *
        ∑ a : α, ((empProbOne X Y n ω a - condProbOne X Y P a) * b a +
          (empProbZero X Y n ω a - condProbZero X Y P a) * c a))
      atTop Z (fun _ ↦ P) P' := by
  have hvar_eq :
      gaussianReal 0 Var[linWeightedScore X Y P b c 0; P].toNNReal =
      gaussianReal 0 ⟨linAsympVar X Y P b c, linAsympVar_nonneg X Y P b c⟩ := by
    congr 1
    ext
    simp only [Real.coe_toNNReal',
      variance_linWeightedScore_eq_linAsympVar (hX 0) (hY 0) hp0 hq0 b c]
    exact max_eq_left (linAsympVar_nonneg X Y P b c)
  have hclt_base := tendstoInDistribution_inv_sqrt_mul_sum_sub
    (X := linWeightedScore X Y P b c) (P := P) (P' := P') (Y := Z)
    (hvar_eq ▸ hZ)
    (memLp_two_linWeightedScore (hX 0) (hY 0) b c)
    (iIndepFun_linWeightedScore hindep b c)
    (identDistrib_linWeightedScore hident b c)
  have hclt_lin : TendstoInDistribution (linWeightedSum X Y P b c) atTop Z (fun _ ↦ P) P' := by
    have hfun : (fun (n : ℕ) (ω : Ω) ↦
        (Real.sqrt (n : ℝ))⁻¹ *
          (∑ k ∈ Finset.range n, linWeightedScore X Y P b c k ω -
            (n : ℝ) * ∫ x, linWeightedScore X Y P b c 0 x ∂P)) =
        linWeightedSum X Y P b c := by
      ext n ω
      rw [linWeightedSum_def, integral_linWeightedScore_eq_zero (hX 0) (hY 0) hp0 hq0 b c,
        mul_zero, sub_zero]
    rwa [hfun] at hclt_base
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hclt_lin
    (fun (n : ℕ) ↦ (measurable_const.mul (Finset.measurable_sum Finset.univ fun a _ ↦
      (((measurable_empProbOne hX hY n a).sub measurable_const).mul measurable_const).add
        (((measurable_empProbZero hX hY n a).sub measurable_const).mul
          measurable_const))).aemeasurable)
    fun ε hε ↦ ?_
  obtain ⟨C₁, hC₁, C, hC, hdecay⟩ :=
    exists_sqrt_decay_linWeightedSum_sub hX hY hindep hident hp0 hq0 hpVec0 hqVec0 b c (half_pos hε)
  have hzero : Tendsto (fun n : ℕ ↦ C₁ * Real.exp (-C * Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
    have hsqrt_tendsto : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hmul_tendsto : Tendsto (fun n : ℕ ↦ C * Real.sqrt (n : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hC hsqrt_tendsto
    have hexp_tendsto : Tendsto (fun n : ℕ ↦ Real.exp (-C * Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ Real.exp (-(C * Real.sqrt (n : ℝ)))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul_tendsto
      simpa [neg_mul] using h1
    simpa using hexp_tendsto.const_mul C₁
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hzero
  refine (measureReal_mono ?_).trans (hdecay n)
  intro ω hω
  simp only [Set.mem_ofPred_eq, Real.dist_eq] at hω ⊢
  exact lt_of_lt_of_le (half_lt_self hε) hω

end LinearizationBounds

end Papers.arxiv_2401_16524

