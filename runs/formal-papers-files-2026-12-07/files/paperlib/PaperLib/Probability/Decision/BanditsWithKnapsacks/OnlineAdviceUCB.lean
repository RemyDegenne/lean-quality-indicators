module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Option

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online-Advice UCB Primal-Dual Scores and Scale-Free AdaHedge Updates

This module develops the deterministic primal-dual infrastructure for Online-Advice UCB (OA-UCB)
in bandits with knapsacks over canonical Mathlib carriers (`Fintype`, `Option R`, `Fin`, and `ℝ`):

1. **Scale-free AdaHedge state and recursion**: Over a finite nonempty expert set `E`, we define
   the mixability gap `oaAdaHedgeMixabilityGap`, exponential-weights distribution
   `oaAdaHedgeWeight`, state record `OAAdaHedgeState`, initial state `oaAdaHedgeInit`, single-step
   transition `oaAdaHedgeStep`, and recursive trajectory `oaAdaHedgeRun`. We prove simplex
   invariance (`oaAdaHedgeWeight_nonneg`, `sum_oaAdaHedgeWeight_eq_one`, `oaAdaHedgeRun_μ_nonneg`,
   `sum_oaAdaHedgeRun_μ_eq_one`), nonnegativity of the mixability gap via Jensen's inequality
   (`oaAdaHedgeMixabilityGap_nonneg`), nonnegativity and monotonicity of the scale parameter `η`
   (`oaAdaHedgeRun_η_nonneg`, `oaAdaHedgeRun_η_mono`), and the cumulative negative-gradient
   identity (`oaAdaHedgeRun_θ_eq_neg_sum`).
2. **OA-UCB primal-dual score, OCO loss gradient, and optimism**: On the null-augmented resource
   space `Option R`, we define `oaBudgetIndicator`, `oaUCBScore`, `oaUCBLossGrad`, and
   `oaUCBLossFn`. We prove the uniform gradient bound `abs_oaUCBLossGrad_le`, extreme-point
   mixture optimism `oaUCBScore_mixture_le_of_argmax`, and its rearranged dual-regret form
   `oaUCB_optimism_rearranged`.
3. **Non-vacuity witness**: A concrete two-action, single-resource instance with scaling parameter
   `κ = √(log 2)` instantiating the AdaHedge recursion, gradient bound, and strict optimism.

## Main declarations

- `ProbabilityTheory.oaAdaHedgeMixabilityGap`, `ProbabilityTheory.oaAdaHedgeWeight`,
  `ProbabilityTheory.OAAdaHedgeState`, `ProbabilityTheory.oaAdaHedgeInit`,
  `ProbabilityTheory.oaAdaHedgeStep`, `ProbabilityTheory.oaAdaHedgeRun`: scale-free AdaHedge
  update system on a finite nonempty expert set.
- `ProbabilityTheory.oaAdaHedgeMixabilityGap_nonneg`, `ProbabilityTheory.oaAdaHedgeRun_η_nonneg`,
  `ProbabilityTheory.oaAdaHedgeRun_η_mono`, `ProbabilityTheory.oaAdaHedgeRun_μ_nonneg`,
  `ProbabilityTheory.sum_oaAdaHedgeRun_μ_eq_one`, `ProbabilityTheory.oaAdaHedgeRun_θ_eq_neg_sum`:
  deterministic AdaHedge invariants.
- `ProbabilityTheory.oaBudgetIndicator`, `ProbabilityTheory.oaUCBScore`,
  `ProbabilityTheory.oaUCBLossGrad`, `ProbabilityTheory.oaUCBLossFn`: OA-UCB score and OCO loss.
- `ProbabilityTheory.abs_oaUCBLossGrad_le`, `ProbabilityTheory.oaUCBScore_mixture_le_of_argmax`,
  `ProbabilityTheory.oaUCB_optimism_rearranged`: gradient bound and extreme-point optimism.
- `ProbabilityTheory.exists_nontrivial_oaUCB_witness`: concrete non-vacuity witness.
-/

public section

open scoped BigOperators

namespace ProbabilityTheory

/-! ### Scale-Free AdaHedge State and Recursion -/

section ScaleFreeAdaHedge

/-- Mixability gap for scale-free AdaHedge at inverse-learning-rate parameter `η`, weight vector
`μ`, and loss gradient `g`. When `η ≤ 0`, it equals the gap between the expected loss and the
minimum coordinate loss; when `η > 0`, it equals the entropic mixability gap. -/
noncomputable def oaAdaHedgeMixabilityGap {E : Type*} [Fintype E] [Nonempty E]
    (η : ℝ) (μ g : E → ℝ) : ℝ :=
  if η ≤ 0 then
    (∑ j : E, g j * μ j) - Finset.univ.inf' Finset.univ_nonempty g
  else
    η * Real.log (∑ j : E, μ j * Real.exp (-g j / η)) + ∑ j : E, g j * μ j

/-- Definitional unfolding of `ProbabilityTheory.oaAdaHedgeMixabilityGap`. -/
lemma oaAdaHedgeMixabilityGap_def {E : Type*} [Fintype E] [Nonempty E]
    (η : ℝ) (μ g : E → ℝ) :
    oaAdaHedgeMixabilityGap η μ g =
      if η ≤ 0 then
        (∑ j : E, g j * μ j) - Finset.univ.inf' Finset.univ_nonempty g
      else
        η * Real.log (∑ j : E, μ j * Real.exp (-g j / η)) + ∑ j : E, g j * μ j := by rfl

/-- Exponential-weights distribution over `E` with inverse-learning-rate scale `η` and cumulative
score vector `θ`. Falls back to the uniform distribution when `η ≤ 0`. -/
noncomputable def oaAdaHedgeWeight {E : Type*} [Fintype E] (η : ℝ) (θ : E → ℝ) (j : E) : ℝ :=
  if η ≤ 0 then
    (1 : ℝ) / (Fintype.card E : ℝ)
  else
    Real.exp (θ j / η) / ∑ i : E, Real.exp (θ i / η)

/-- Definitional unfolding of `ProbabilityTheory.oaAdaHedgeWeight`. -/
lemma oaAdaHedgeWeight_def {E : Type*} [Fintype E] (η : ℝ) (θ : E → ℝ) (j : E) :
    oaAdaHedgeWeight η θ j =
      if η ≤ 0 then
        (1 : ℝ) / (Fintype.card E : ℝ)
      else
        Real.exp (θ j / η) / ∑ i : E, Real.exp (θ i / η) := by rfl

/-- State of the scale-free AdaHedge online learner on an expert set `E`. -/
@[ext]
structure OAAdaHedgeState (E : Type*) where
  /-- Cumulative negative loss gradient vector. -/
  θ : E → ℝ
  /-- Adaptive inverse-learning-rate scale parameter. -/
  η : ℝ
  /-- Current probability weight vector on `E`. -/
  μ : E → ℝ

/-- Initial state of scale-free AdaHedge with zero cumulative scores, scale `η = 0`, and uniform
weights on `E`. -/
noncomputable def oaAdaHedgeInit (E : Type*) [Fintype E] : OAAdaHedgeState E :=
  ⟨0, 0, fun _ ↦ (1 : ℝ) / (Fintype.card E : ℝ)⟩

/-- Definitional unfolding of `ProbabilityTheory.oaAdaHedgeInit`. -/
lemma oaAdaHedgeInit_def (E : Type*) [Fintype E] :
    oaAdaHedgeInit E = ⟨0, 0, fun _ ↦ (1 : ℝ) / (Fintype.card E : ℝ)⟩ := by rfl

@[simp]
lemma oaAdaHedgeInit_θ (E : Type*) [Fintype E] : (oaAdaHedgeInit E).θ = 0 := by rfl

@[simp]
lemma oaAdaHedgeInit_η (E : Type*) [Fintype E] : (oaAdaHedgeInit E).η = 0 := by rfl

@[simp]
lemma oaAdaHedgeInit_μ (E : Type*) [Fintype E] (j : E) :
    (oaAdaHedgeInit E).μ j = (1 : ℝ) / (Fintype.card E : ℝ) := by rfl

/-- Single scale-free AdaHedge update step with scaling constant `κ`, current state `st`, and
observed loss gradient `g`. -/
noncomputable def oaAdaHedgeStep {E : Type*} [Fintype E] [Nonempty E]
    (κ : ℝ) (st : OAAdaHedgeState E) (g : E → ℝ) : OAAdaHedgeState E :=
  let θ' : E → ℝ := fun j ↦ st.θ j - g j
  let η' : ℝ := st.η + oaAdaHedgeMixabilityGap st.η st.μ g / κ ^ 2
  ⟨θ', η', oaAdaHedgeWeight η' θ'⟩

/-- Definitional unfolding of `ProbabilityTheory.oaAdaHedgeStep`. -/
lemma oaAdaHedgeStep_def {E : Type*} [Fintype E] [Nonempty E]
    (κ : ℝ) (st : OAAdaHedgeState E) (g : E → ℝ) :
    oaAdaHedgeStep κ st g =
      ⟨fun j ↦ st.θ j - g j,
        st.η + oaAdaHedgeMixabilityGap st.η st.μ g / κ ^ 2,
        oaAdaHedgeWeight (st.η + oaAdaHedgeMixabilityGap st.η st.μ g / κ ^ 2)
          (fun j ↦ st.θ j - g j)⟩ := by rfl

@[simp]
lemma oaAdaHedgeStep_θ {E : Type*} [Fintype E] [Nonempty E]
    (κ : ℝ) (st : OAAdaHedgeState E) (g : E → ℝ) :
    (oaAdaHedgeStep κ st g).θ = fun j ↦ st.θ j - g j := by rfl

@[simp]
lemma oaAdaHedgeStep_η {E : Type*} [Fintype E] [Nonempty E]
    (κ : ℝ) (st : OAAdaHedgeState E) (g : E → ℝ) :
    (oaAdaHedgeStep κ st g).η = st.η + oaAdaHedgeMixabilityGap st.η st.μ g / κ ^ 2 := by rfl

@[simp]
lemma oaAdaHedgeStep_μ {E : Type*} [Fintype E] [Nonempty E]
    (κ : ℝ) (st : OAAdaHedgeState E) (g : E → ℝ) :
    (oaAdaHedgeStep κ st g).μ =
      oaAdaHedgeWeight (st.η + oaAdaHedgeMixabilityGap st.η st.μ g / κ ^ 2)
        (fun j ↦ st.θ j - g j) := by rfl

/-- Recursive trajectory of scale-free AdaHedge given scaling constant `κ` and gradient sequence
`g : ℕ → E → ℝ`. -/
noncomputable def oaAdaHedgeRun {E : Type*} [Fintype E] [Nonempty E]
    (κ : ℝ) (g : ℕ → E → ℝ) : ℕ → OAAdaHedgeState E
  | 0 => oaAdaHedgeInit E
  | t + 1 => oaAdaHedgeStep κ (oaAdaHedgeRun κ g t) (g t)

@[simp]
lemma oaAdaHedgeRun_zero {E : Type*} [Fintype E] [Nonempty E]
    (κ : ℝ) (g : ℕ → E → ℝ) :
    oaAdaHedgeRun κ g 0 = oaAdaHedgeInit E := by rfl

@[simp]
lemma oaAdaHedgeRun_succ {E : Type*} [Fintype E] [Nonempty E]
    (κ : ℝ) (g : ℕ → E → ℝ) (t : ℕ) :
    oaAdaHedgeRun κ g (t + 1) = oaAdaHedgeStep κ (oaAdaHedgeRun κ g t) (g t) := by rfl

/-- Every coordinate of `oaAdaHedgeWeight` is nonnegative. -/
lemma oaAdaHedgeWeight_nonneg {E : Type*} [Fintype E] (η : ℝ) (θ : E → ℝ) (j : E) :
    0 ≤ oaAdaHedgeWeight η θ j := by
  rw [oaAdaHedgeWeight_def]
  split_ifs
  · positivity
  · exact div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)

/-- On any finite nonempty expert set `E`, `oaAdaHedgeWeight η θ` sums to `1`. -/
lemma sum_oaAdaHedgeWeight_eq_one {E : Type*} [Fintype E] [Nonempty E] (η : ℝ) (θ : E → ℝ) :
    ∑ j : E, oaAdaHedgeWeight η θ j = 1 := by
  simp_rw [oaAdaHedgeWeight_def]
  split_ifs
  · have hcard : (Fintype.card E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [hcard]
  · rw [← Finset.sum_div]
    have hpos : 0 < ∑ i : E, Real.exp (θ i / η) :=
      Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
    exact div_self hpos.ne'

/-- Nonnegativity of the scale-free AdaHedge mixability gap whenever `μ` lies in the probability
simplex on `E`. -/
theorem oaAdaHedgeMixabilityGap_nonneg {E : Type*} [Fintype E] [Nonempty E] (η : ℝ)
    {μ : E → ℝ} (hμ₀ : ∀ j, 0 ≤ μ j) (hμ₁ : ∑ j : E, μ j = 1) (g : E → ℝ) :
    0 ≤ oaAdaHedgeMixabilityGap η μ g := by
  rw [oaAdaHedgeMixabilityGap_def]
  split_ifs with hη
  · rw [sub_nonneg]
    set m : ℝ := Finset.univ.inf' Finset.univ_nonempty g
    calc
      m = m * ∑ j : E, μ j := by rw [hμ₁, mul_one]
      _ = ∑ j : E, m * μ j := by rw [Finset.mul_sum]
      _ ≤ ∑ j : E, g j * μ j :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (Finset.inf'_le g (Finset.mem_univ j)) (hμ₀ j)
  · push Not at hη
    have hjensen := convexOn_exp.map_sum_le (t := Finset.univ) (w := μ)
      (p := fun j ↦ -g j / η) (fun j _ ↦ hμ₀ j) hμ₁ (fun _ _ ↦ Set.mem_univ _)
    have hlog := Real.log_le_log (Real.exp_pos _) hjensen
    simp only [Real.log_exp, smul_eq_mul] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hη.le
    have hlhs : η * ∑ j : E, μ j * (-g j / η) = -(∑ j : E, g j * μ j) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      field_simp [hη.ne']
    linarith

/-- Nonnegativity of the weight vector produced by `oaAdaHedgeRun` at every round `t`. -/
lemma oaAdaHedgeRun_μ_nonneg {E : Type*} [Fintype E] [Nonempty E]
    (κ : ℝ) (g : ℕ → E → ℝ) (t : ℕ) (j : E) :
    0 ≤ (oaAdaHedgeRun κ g t).μ j := by
  cases t with
  | zero =>
    rw [oaAdaHedgeRun_zero, oaAdaHedgeInit_μ]
    positivity
  | succ t =>
    rw [oaAdaHedgeRun_succ, oaAdaHedgeStep_μ]
    exact oaAdaHedgeWeight_nonneg _ _ j

/-- Simplex normalization of the weight vector produced by `oaAdaHedgeRun` at every round `t`. -/
lemma sum_oaAdaHedgeRun_μ_eq_one {E : Type*} [Fintype E] [Nonempty E]
    (κ : ℝ) (g : ℕ → E → ℝ) (t : ℕ) :
    ∑ j : E, (oaAdaHedgeRun κ g t).μ j = 1 := by
  cases t with
  | zero =>
    have hcard : (Fintype.card E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [oaAdaHedgeRun_zero, oaAdaHedgeInit_μ, hcard]
  | succ t =>
    rw [oaAdaHedgeRun_succ, oaAdaHedgeStep_μ]
    exact sum_oaAdaHedgeWeight_eq_one _ _

private lemma oaAdaHedgeRun_η_le_succ {E : Type*} [Fintype E] [Nonempty E]
    (κ : ℝ) (g : ℕ → E → ℝ) (t : ℕ) :
    (oaAdaHedgeRun κ g t).η ≤ (oaAdaHedgeRun κ g (t + 1)).η := by
  rw [oaAdaHedgeRun_succ, oaAdaHedgeStep_η]
  have hgap :
      0 ≤ oaAdaHedgeMixabilityGap (oaAdaHedgeRun κ g t).η (oaAdaHedgeRun κ g t).μ (g t) :=
    oaAdaHedgeMixabilityGap_nonneg _ (oaAdaHedgeRun_μ_nonneg κ g t)
      (sum_oaAdaHedgeRun_μ_eq_one κ g t) (g t)
  exact le_add_of_nonneg_right (div_nonneg hgap (sq_nonneg κ))

/-- Monotonicity of the adaptive scale parameter `η` along `oaAdaHedgeRun`. -/
lemma oaAdaHedgeRun_η_mono {E : Type*} [Fintype E] [Nonempty E]
    (κ : ℝ) (g : ℕ → E → ℝ) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    (oaAdaHedgeRun κ g t₁).η ≤ (oaAdaHedgeRun κ g t₂).η :=
  monotone_nat_of_le_succ (oaAdaHedgeRun_η_le_succ κ g) ht

/-- Nonnegativity of the adaptive scale parameter `η` along `oaAdaHedgeRun`. -/
lemma oaAdaHedgeRun_η_nonneg {E : Type*} [Fintype E] [Nonempty E]
    (κ : ℝ) (g : ℕ → E → ℝ) (t : ℕ) :
    0 ≤ (oaAdaHedgeRun κ g t).η := by
  have h := oaAdaHedgeRun_η_mono κ g (Nat.zero_le t)
  simpa using h

/-- Exact cumulative negative-gradient formula for the score vector `θ` in `oaAdaHedgeRun`. -/
lemma oaAdaHedgeRun_θ_eq_neg_sum {E : Type*} [Fintype E] [Nonempty E]
    (κ : ℝ) (g : ℕ → E → ℝ) (t : ℕ) (j : E) :
    (oaAdaHedgeRun κ g t).θ j = -∑ s ∈ Finset.range t, g s j := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [oaAdaHedgeRun_succ, oaAdaHedgeStep_θ]
    dsimp only
    rw [ih, Finset.sum_range_succ]
    ring

end ScaleFreeAdaHedge

/-! ### OA-UCB Score, OCO Loss Gradient, and Optimism -/

section OAUCBScore

/-- Budget indicator on the null-augmented resource space `Option R`: `1` for every real resource
`some i` and `0` for the null resource `none`. -/
def oaBudgetIndicator {R : Type*} : Option R → ℝ
  | some _ => 1
  | none => 0

/-- Definitional unfolding of `ProbabilityTheory.oaBudgetIndicator`. -/
lemma oaBudgetIndicator_def {R : Type*} (i : Option R) :
    oaBudgetIndicator i = match i with
      | some _ => 1
      | none => 0 := by
  cases i <;> rfl

@[simp]
lemma oaBudgetIndicator_some {R : Type*} (i : R) :
    oaBudgetIndicator (some i) = 1 := by rfl

@[simp]
lemma oaBudgetIndicator_none {R : Type*} :
    oaBudgetIndicator (none : Option R) = 0 := by rfl

/-- Primal-dual OA-UCB action score `ucbR - (QHat / B) * ∑ i, μ i * lcbC i`. -/
noncomputable def oaUCBScore {R : Type*} [Fintype R] (B QHat : ℝ) (μ : Option R → ℝ)
    (ucbR : ℝ) (lcbC : Option R → ℝ) : ℝ :=
  ucbR - (QHat / B) * ∑ i : Option R, μ i * lcbC i

/-- Definitional unfolding of `ProbabilityTheory.oaUCBScore`. -/
lemma oaUCBScore_def {R : Type*} [Fintype R] (B QHat : ℝ) (μ : Option R → ℝ)
    (ucbR : ℝ) (lcbC : Option R → ℝ) :
    oaUCBScore B QHat μ ucbR lcbC = ucbR - (QHat / B) * ∑ i : Option R, μ i * lcbC i := by rfl

/-- Online convex optimization (OCO) loss gradient on `Option R` fed into the dual learner in
OA-UCB: `(q * QHat / B) * ((B / QHat) * oaBudgetIndicator i - lcbC i)`. -/
noncomputable def oaUCBLossGrad {R : Type*} (B q QHat : ℝ) (lcbC : Option R → ℝ)
    (i : Option R) : ℝ :=
  (q * QHat / B) * ((B / QHat) * oaBudgetIndicator i - lcbC i)

/-- Definitional unfolding of `ProbabilityTheory.oaUCBLossGrad`. -/
lemma oaUCBLossGrad_def {R : Type*} (B q QHat : ℝ) (lcbC : Option R → ℝ) (i : Option R) :
    oaUCBLossGrad B q QHat lcbC i =
      (q * QHat / B) * ((B / QHat) * oaBudgetIndicator i - lcbC i) := by rfl

@[simp]
lemma oaUCBLossGrad_some {R : Type*} (B q QHat : ℝ) (lcbC : Option R → ℝ) (i : R) :
    oaUCBLossGrad B q QHat lcbC (some i) =
      (q * QHat / B) * (B / QHat - lcbC (some i)) := by
  simp [oaUCBLossGrad_def]

@[simp]
lemma oaUCBLossGrad_none {R : Type*} (B q QHat : ℝ) (lcbC : Option R → ℝ) :
    oaUCBLossGrad B q QHat lcbC none = -(q * QHat / B) * lcbC none := by
  rw [oaUCBLossGrad_def, oaBudgetIndicator_none]
  ring

/-- Linear OCO loss function `∑ i, oaUCBLossGrad B q QHat lcbC i * x i` on `Option R`. -/
noncomputable def oaUCBLossFn {R : Type*} [Fintype R] (B q QHat : ℝ)
    (lcbC x : Option R → ℝ) : ℝ :=
  ∑ i : Option R, oaUCBLossGrad B q QHat lcbC i * x i

/-- Definitional unfolding of `ProbabilityTheory.oaUCBLossFn`. -/
lemma oaUCBLossFn_def {R : Type*} [Fintype R] (B q QHat : ℝ) (lcbC x : Option R → ℝ) :
    oaUCBLossFn B q QHat lcbC x = ∑ i : Option R, oaUCBLossGrad B q QHat lcbC i * x i := by rfl

/-- Uniform coordinate bound on the OA-UCB OCO loss gradient: under `B = b * T`, `QHat ≤ qMax * T`,
`0 ≤ q ≤ qMax`, and `lcbC i ∈ [0, 1]`, we have
`|oaUCBLossGrad B q QHat lcbC i| ≤ qMax + qMax ^ 2 / b`. -/
theorem abs_oaUCBLossGrad_le {R : Type*} {B q QHat qMax b T : ℝ} {lcbC : Option R → ℝ}
    {i : Option R} (hB : 0 < B) (hQ : 0 < QHat) (hq₀ : 0 ≤ q) (hqMax : q ≤ qMax)
    (hQle : QHat ≤ qMax * T) (hBT : B = b * T) (hb : 0 < b) (hT : 0 < T)
    (hlcb : lcbC i ∈ Set.Icc (0 : ℝ) 1) :
    |oaUCBLossGrad B q QHat lcbC i| ≤ qMax + qMax ^ 2 / b := by
  have hrewrite :
      oaUCBLossGrad B q QHat lcbC i =
        q * oaBudgetIndicator i - (q * QHat / B) * lcbC i := by
    rw [oaUCBLossGrad_def]
    field_simp [hB.ne', hQ.ne']
  rw [hrewrite]
  have hind₀ : 0 ≤ oaBudgetIndicator i := by cases i <;> norm_num
  have hind₁ : oaBudgetIndicator i ≤ 1 := by cases i <;> norm_num
  have hterm1_nonneg : 0 ≤ q * oaBudgetIndicator i := mul_nonneg hq₀ hind₀
  have hterm1_le : q * oaBudgetIndicator i ≤ qMax := by
    calc
      q * oaBudgetIndicator i ≤ q * 1 := mul_le_mul_of_nonneg_left hind₁ hq₀
      _ = q := mul_one q
      _ ≤ qMax := hqMax
  have hqMax₀ : 0 ≤ qMax := le_trans hq₀ hqMax
  have hterm2_nonneg : 0 ≤ (q * QHat / B) * lcbC i :=
    mul_nonneg (div_nonneg (mul_nonneg hq₀ hQ.le) hB.le) hlcb.1
  have hterm2_le : (q * QHat / B) * lcbC i ≤ qMax ^ 2 / b := by
    calc
      (q * QHat / B) * lcbC i ≤ (q * QHat / B) * 1 :=
        mul_le_mul_of_nonneg_left hlcb.2 (div_nonneg (mul_nonneg hq₀ hQ.le) hB.le)
      _ = q * QHat / (b * T) := by rw [mul_one, hBT]
      _ ≤ qMax * (qMax * T) / (b * T) := by
        refine div_le_div_of_nonneg_right ?_ (mul_pos hb hT).le
        exact mul_le_mul hqMax hQle hQ.le hqMax₀
      _ = qMax ^ 2 / b := by
        field_simp [hb.ne', hT.ne']
  calc
    |q * oaBudgetIndicator i - (q * QHat / B) * lcbC i| ≤
        |q * oaBudgetIndicator i| + |(q * QHat / B) * lcbC i| := abs_sub _ _
    _ = q * oaBudgetIndicator i + (q * QHat / B) * lcbC i := by
      rw [abs_of_nonneg hterm1_nonneg, abs_of_nonneg hterm2_nonneg]
    _ ≤ qMax + qMax ^ 2 / b := add_le_add hterm1_le hterm2_le

/-- Extreme-point optimism for OA-UCB: if `aStar` maximizes `oaUCBScore` over `A`, then the
score of any probability mixture `u` on `A` is bounded above by the score of `aStar`. -/
theorem oaUCBScore_mixture_le_of_argmax {A R : Type*} [Fintype A] [Fintype R]
    {B QHat : ℝ} {μ : Option R → ℝ} {ucbR : A → ℝ} {lcbC : A → Option R → ℝ}
    {aStar : A}
    (hmax : ∀ a : A, oaUCBScore B QHat μ (ucbR a) (lcbC a) ≤
      oaUCBScore B QHat μ (ucbR aStar) (lcbC aStar))
    {u : A → ℝ} (hu₀ : ∀ a : A, 0 ≤ u a) (hu₁ : ∑ a : A, u a = 1) :
    ∑ a : A, u a * ucbR a -
        (QHat / B) * ∑ i : Option R, μ i * (∑ a : A, u a * lcbC a i) ≤
      oaUCBScore B QHat μ (ucbR aStar) (lcbC aStar) := by
  have hmix :
      ∑ a : A, u a * oaUCBScore B QHat μ (ucbR a) (lcbC a) =
        ∑ a : A, u a * ucbR a -
          (QHat / B) * ∑ i : Option R, μ i * (∑ a : A, u a * lcbC a i) := by
    simp_rw [oaUCBScore_def, mul_sub, Finset.sum_sub_distrib]
    congr 1
    calc
      ∑ a : A, u a * ((QHat / B) * ∑ i : Option R, μ i * lcbC a i) =
          ∑ a : A, ∑ i : Option R, (QHat / B) * (μ i * (u a * lcbC a i)) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i : Option R, ∑ a : A, (QHat / B) * (μ i * (u a * lcbC a i)) := Finset.sum_comm
      _ = (QHat / B) * ∑ i : Option R, μ i * (∑ a : A, u a * lcbC a i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [← hmix]
  calc
    ∑ a : A, u a * oaUCBScore B QHat μ (ucbR a) (lcbC a) ≤
        ∑ a : A, u a * oaUCBScore B QHat μ (ucbR aStar) (lcbC aStar) :=
      Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hmax a) (hu₀ a)
    _ = (∑ a : A, u a) * oaUCBScore B QHat μ (ucbR aStar) (lcbC aStar) := by
      rw [← Finset.sum_mul]
    _ = oaUCBScore B QHat μ (ucbR aStar) (lcbC aStar) := by rw [hu₁, one_mul]

/-- Rearranged extreme-point optimism inequality isolating the dual OCO loss difference between
a mixture `u` and the maximizing action `aStar`. -/
theorem oaUCB_optimism_rearranged {A R : Type*} [Fintype A] [Fintype R]
    {B QHat : ℝ} {μ : Option R → ℝ} {ucbR : A → ℝ} {lcbC : A → Option R → ℝ}
    {aStar : A}
    (hmax : ∀ a : A, oaUCBScore B QHat μ (ucbR a) (lcbC a) ≤
      oaUCBScore B QHat μ (ucbR aStar) (lcbC aStar))
    {u : A → ℝ} (hu₀ : ∀ a : A, 0 ≤ u a) (hu₁ : ∑ a : A, u a = 1) :
    (∑ a : A, u a * ucbR a) - ucbR aStar +
        (QHat / B) * ∑ i : Option R, μ i * ((B / QHat) * oaBudgetIndicator i -
          ∑ a : A, u a * lcbC a i) ≤
      (QHat / B) * ∑ i : Option R, μ i * ((B / QHat) * oaBudgetIndicator i - lcbC aStar i) := by
  have hopt := oaUCBScore_mixture_le_of_argmax hmax hu₀ hu₁
  rw [oaUCBScore_def] at hopt
  have hL :
      ∑ i : Option R, μ i * ((B / QHat) * oaBudgetIndicator i - ∑ a : A, u a * lcbC a i) =
        (∑ i : Option R, μ i * ((B / QHat) * oaBudgetIndicator i)) -
          ∑ i : Option R, μ i * (∑ a : A, u a * lcbC a i) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  have hR :
      ∑ i : Option R, μ i * ((B / QHat) * oaBudgetIndicator i - lcbC aStar i) =
        (∑ i : Option R, μ i * ((B / QHat) * oaBudgetIndicator i)) -
          ∑ i : Option R, μ i * lcbC aStar i := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [hL, hR]
  linarith

end OAUCBScore

/-! ### Non-Vacuity Witness -/

section NonVacuity

/-- Concrete two-action, single-resource non-vacuity witness with AdaHedge scaling constant
`κ = √(log 2)`, demonstrating strictly positive post-step scale `η > 0`, valid probability
weights, gradient bound satisfaction, and strict extreme-point optimism. -/
theorem exists_nontrivial_oaUCB_witness :
    ∃ (B q QHat qMax b T : ℝ) (ucbR : Fin 2 → ℝ) (lcbC : Fin 2 → Option (Fin 1) → ℝ)
      (g : ℕ → Option (Fin 1) → ℝ) (u : Fin 2 → ℝ),
      let κ : ℝ := Real.sqrt (Real.log 2)
      let st₀ := oaAdaHedgeRun κ g 0
      let st₁ := oaAdaHedgeRun κ g 1
      0 < B ∧ 0 < QHat ∧ 0 ≤ q ∧ q ≤ qMax ∧ QHat ≤ qMax * T ∧ B = b * T ∧ 0 < b ∧ 0 < T ∧
      (∀ a i, lcbC a i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ a, 0 ≤ u a) ∧ (∑ a : Fin 2, u a = 1) ∧
      (∀ a : Fin 2, oaUCBScore B QHat st₀.μ (ucbR a) (lcbC a) ≤
        oaUCBScore B QHat st₀.μ (ucbR 0) (lcbC 0)) ∧
      oaUCBScore B QHat st₀.μ (ucbR 1) (lcbC 1) <
        oaUCBScore B QHat st₀.μ (ucbR 0) (lcbC 0) ∧
      (∀ i : Option (Fin 1), |oaUCBLossGrad B q QHat (lcbC 0) i| ≤ qMax + qMax ^ 2 / b) ∧
      0 < st₁.η ∧
      (∀ j : Option (Fin 1), 0 ≤ st₁.μ j) ∧
      ∑ j : Option (Fin 1), st₁.μ j = 1 := by
  let lcbC : Fin 2 → Option (Fin 1) → ℝ
    | 0, some _ => (1 : ℝ) / 2
    | _, some _ => (1 : ℝ) / 4
    | _, none => 0
  let ucbR : Fin 2 → ℝ := ![(3 : ℝ) / 4, (1 : ℝ) / 2]
  let g : ℕ → Option (Fin 1) → ℝ := fun _ ↦ oaUCBLossGrad 4 1 2 (lcbC 0)
  let u : Fin 2 → ℝ := ![(1 : ℝ) / 2, (1 : ℝ) / 2]
  refine ⟨4, 1, 2, 2, 1, 4, ucbR, lcbC, g, u, ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlcb : ∀ a i, lcbC a i ∈ Set.Icc (0 : ℝ) 1 := by
    intro a i
    fin_cases a
    · cases i with
      | none => simp [lcbC]
      | some r => fin_cases r; norm_num [lcbC]
    · cases i with
      | none => simp [lcbC]
      | some r => fin_cases r; norm_num [lcbC]
  have hscore0 :
      oaUCBScore 4 2 (oaAdaHedgeRun (Real.sqrt (Real.log 2)) g 0).μ (ucbR 0) (lcbC 0) =
        (5 : ℝ) / 8 := by
    simp [oaUCBScore_def, oaAdaHedgeRun_zero, oaAdaHedgeInit_μ, Fintype.sum_option, ucbR, lcbC]
    norm_num
  have hscore1 :
      oaUCBScore 4 2 (oaAdaHedgeRun (Real.sqrt (Real.log 2)) g 0).μ (ucbR 1) (lcbC 1) =
        (7 : ℝ) / 16 := by
    simp [oaUCBScore_def, oaAdaHedgeRun_zero, oaAdaHedgeInit_μ, Fintype.sum_option, ucbR, lcbC]
    norm_num
  have hη1 : 0 < (oaAdaHedgeRun (Real.sqrt (Real.log 2)) g 1).η := by
    rw [oaAdaHedgeRun_succ, oaAdaHedgeStep_η, oaAdaHedgeRun_zero, oaAdaHedgeInit_η, zero_add]
    have hgap :
        0 < oaAdaHedgeMixabilityGap 0 (oaAdaHedgeInit (Option (Fin 1))).μ (g 0) := by
      rw [oaAdaHedgeMixabilityGap_def, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]
      have hinf :
          Finset.univ.inf' Finset.univ_nonempty (g 0) ≤ (0 : ℝ) := by
        have hmem : Finset.univ.inf' Finset.univ_nonempty (g 0) ≤ g 0 none :=
          Finset.inf'_le (g 0) (Finset.mem_univ (none : Option (Fin 1)))
        have hnone : g 0 none = 0 := by
          simp [g, oaUCBLossGrad_none, lcbC]
        linarith
      have hsum :
          ∑ j : Option (Fin 1), g 0 j * (oaAdaHedgeInit (Option (Fin 1))).μ j = (3 : ℝ) / 8 := by
        simp [g, oaAdaHedgeInit_μ, Fintype.sum_option, lcbC]
        norm_num
      linarith
    have hsq : 0 < (Real.sqrt (Real.log 2)) ^ 2 := by
      rw [Real.sq_sqrt hlog2.le]
      exact hlog2
    exact div_pos hgap hsq
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, hlcb, ?_, ?_, ?_, ?_, ?_, hη1, ?_, ?_⟩
  · intro a
    fin_cases a <;> norm_num [u]
  · simp [u, Fin.sum_univ_two]
    norm_num
  · intro a
    fin_cases a
    · exact le_rfl
    · dsimp only
      rw [show (⟨1, by omega⟩ : Fin 2) = 1 from rfl, hscore0, hscore1]
      norm_num
  · rw [hscore0, hscore1]
    norm_num
  · intro i
    exact abs_oaUCBLossGrad_le (T := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hlcb 0 i)
  · exact oaAdaHedgeRun_μ_nonneg _ _ 1
  · exact sum_oaAdaHedgeRun_μ_eq_one _ _ 1

end NonVacuity

end ProbabilityTheory
