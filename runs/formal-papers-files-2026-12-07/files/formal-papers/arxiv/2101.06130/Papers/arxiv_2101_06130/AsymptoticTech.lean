module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Noonan, Anatoly Zhigljavsky, "Random
   and quasi-random designs in group testing", arXiv:2101.06130,
   https://arxiv.org/abs/2101.06130. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Threshold Theorem for Exponential Sums

This module formalizes Theorem 6 (`\label{th:5.1}`) in Section 5.1 of `arXiv:2101.06130v1`,
establishing the asymptotic expansion $M(n) = C \log n + c + o(1)$ and integer threshold formula
$N(n) = \lfloor M(n) \rfloor + 1$ for finite exponential sum equations
$\sum_i q_{i,n} r_{i,n}^M = 1$, together with base-2 logarithmic specializations, active-subset
restrictions for vanishing terms, and $o(1 / \log n)$ error transfer lemmas.

## Main declarations

- `Papers.«arxiv-2101.06130».leadingExpC`, `Papers.«arxiv-2101.06130».maximizerSet`,
  `Papers.«arxiv-2101.06130».thresholdSum`, `Papers.«arxiv-2101.06130».limitConst`,
  `Papers.«arxiv-2101.06130».thresholdReal`, `Papers.«arxiv-2101.06130».thresholdNat`:
  asymptotic leading exponent $C$, maximizing index set $\mathcal{J}$, finite-sum threshold
  equation $\sum_i q_{i,n} r_{i,n}^M = 1$, constant term $c$, and integer threshold $N(n)$.
- `Papers.«arxiv-2101.06130».thresholdNat_eq_floor_add_one`,
  `Papers.«arxiv-2101.06130».thresholdNat_eq_of_one_le_sum`,
  `Papers.«arxiv-2101.06130».thresholdNat_eq_max`,
  `Papers.«arxiv-2101.06130».eventually_thresholdNat_eq_floor_add_one`:
  exact and eventual integer threshold identities $N(n) = \lfloor M(n) \rfloor + 1$.
- `Papers.«arxiv-2101.06130».tendsto_thresholdReal_sub`,
  `Papers.«arxiv-2101.06130».tendsto_thresholdReal_sub_logb2`,
  `Papers.«arxiv-2101.06130».leadingExpC_eq_of_maximizerSet_singleton`,
  `Papers.«arxiv-2101.06130».limitConst_eq_of_maximizerSet_singleton`,
  `Papers.«arxiv-2101.06130».limitConst_eq_logb2_of_maximizerSet_singleton`:
  asymptotic threshold expansion $M(n) = C \log n + c + o(1)$ and singleton-maximizer formulas.
- `Papers.«arxiv-2101.06130».thresholdSum_subtype`,
  `Papers.«arxiv-2101.06130».thresholdReal_subtype`,
  `Papers.«arxiv-2101.06130».thresholdNat_subtype`,
  `Papers.«arxiv-2101.06130».isLittleO_inv_log`,
  `Papers.«arxiv-2101.06130».isLittleO_log_sub_of_isLittleO`:
  active-index subtype restriction and logarithmic little-$o$ rate lemmas.

## Source correspondence

Corresponds to `arXiv:2101.06130v1` (`Group-testing-revision-submission-second.tex`):
- Section 5.1 (`\label{sec:5.1}`), Theorem 6 (`\label{th:5.1}`, `\label{eq:q}`, `\label{eq:51a}`,
  `\label{eq:C}`, `\label{eq:51d}`) — `leadingExpC`, `maximizerSet`, `thresholdSum`,
  `limitConst`, `thresholdReal`, `thresholdNat`, `thresholdNat_eq_of_one_le_sum`,
  `eventually_thresholdNat_eq_floor_add_one`, `tendsto_thresholdReal_sub`,
  `tendsto_thresholdReal_sub_logb2`, `leadingExpC_eq_of_maximizerSet_singleton`,
  `limitConst_eq_of_maximizerSet_singleton`, `limitConst_eq_logb2_of_maximizerSet_singleton`.
-/

public section

namespace Papers.arxiv_2101_06130

open Filter Topology Asymptotics

/-! ### Exponential sum equations and Theorem 6 (`th:5.1`) -/

private lemma exists_unique_finset_exp_sum_eq_one {ι : Type*} (J : Finset ι) (hJ : J.Nonempty)
    {a b : ι → ℝ} (ha : ∀ i ∈ J, 0 < a i) (hb : ∀ i ∈ J, 0 < b i ∧ b i < 1) :
    ∃! t : ℝ, ∑ i ∈ J, a i * (b i) ^ t = 1 := by
  let g : ℝ → ℝ := fun t ↦ ∑ i ∈ J, a i * (b i) ^ t
  have hg_cont : Continuous g := by
    refine continuous_finsetSum J fun i hi ↦ Continuous.mul continuous_const ?_
    exact continuous_const.rpow continuous_id fun _ ↦ Or.inl (hb i hi).1.ne'
  have hg_anti : StrictAnti g := by
    intro t₁ t₂ hlt
    refine Finset.sum_lt_sum_of_nonempty hJ fun i hi ↦ mul_lt_mul_of_pos_left ?_ (ha i hi)
    rw [Real.rpow_def_of_pos (hb i hi).1, Real.rpow_def_of_pos (hb i hi).1, Real.exp_lt_exp]
    have hlog : Real.log (b i) < 0 := Real.log_neg (hb i hi).1 (hb i hi).2
    nlinarith
  have hbot : Tendsto g atBot atTop := by
    obtain ⟨j, hj⟩ := hJ
    have hterm : Tendsto (fun t : ℝ ↦ a j * (b j) ^ t) atBot atTop := by
      have hexp : Tendsto (fun t : ℝ ↦ Real.exp (t * Real.log (b j))) atBot atTop := by
        refine Real.tendsto_exp_atTop.comp ?_
        have hneg : Real.log (b j) < 0 := Real.log_neg (hb j hj).1 (hb j hj).2
        exact tendsto_id.atBot_mul_const_of_neg hneg
      have hmul : Tendsto (fun t : ℝ ↦ a j * Real.exp (t * Real.log (b j))) atBot atTop :=
        Tendsto.const_mul_atTop (ha j hj) hexp
      refine hmul.congr fun t ↦ ?_
      rw [Real.rpow_def_of_pos (hb j hj).1, mul_comm (Real.log (b j)) t]
    refine tendsto_atTop_mono (fun t ↦ ?_) hterm
    exact Finset.single_le_sum (f := fun i ↦ a i * (b i) ^ t)
      (fun i hi ↦ mul_nonneg (ha i hi).le (Real.rpow_nonneg (hb i hi).1.le t)) hj
  have htop : Tendsto g atTop (nhds 0) := by
    have hsum : (0 : ℝ) = ∑ _ ∈ J, (0 : ℝ) := by simp
    rw [hsum]
    refine tendsto_finsetSum J fun i hi ↦ ?_
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (t * Real.log (b i))) atTop (nhds 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have hneg : Real.log (b i) < 0 := Real.log_neg (hb i hi).1 (hb i hi).2
      exact tendsto_id.atTop_mul_const_of_neg hneg
    have hmul := hexp.const_mul (a i)
    rw [mul_zero] at hmul
    refine hmul.congr fun t ↦ ?_
    rw [Real.rpow_def_of_pos (hb i hi).1, mul_comm (Real.log (b i)) t]
  obtain ⟨t₁, ht₁⟩ := (hbot.eventually_ge_atTop (1 : ℝ)).exists
  obtain ⟨t₂, ht₂⟩ := (htop.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).exists
  have hlt12 : t₁ ≤ t₂ := by
    by_contra! hgt
    have := hg_anti hgt
    linarith
  have hiv : (1 : ℝ) ∈ Set.Icc (g t₂) (g t₁) := ⟨ht₂.le, ht₁⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc' hlt12 hg_cont.continuousOn hiv
  refine ⟨t, ht, fun t' ht' ↦ ?_⟩
  rcases lt_trichotomy t' t with hlt | rfl | hgt
  · exact absurd (hg_anti hlt) (by linarith)
  · rfl
  · exact absurd (hg_anti hgt) (by linarith)

/-- Leading logarithmic exponent $C = \max_{i} \alpha_i / (-\log r_i)$ of a finite family of
exponential terms. -/
noncomputable def leadingExpC {ι : Type*} [Fintype ι] [Nonempty ι] (α rLim : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ α i / (- Real.log (rLim i))

lemma leadingExpC_def {ι : Type*} [Fintype ι] [Nonempty ι] (α rLim : ι → ℝ) :
    leadingExpC α rLim =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ α i / (- Real.log (rLim i)) := by rfl

/-- Positivity of the leading logarithmic exponent when $r_i \in (0, 1)$ and some $\alpha_i > 0$.
-/
lemma leadingExpC_pos {ι : Type*} [Fintype ι] [Nonempty ι] {α rLim : ι → ℝ}
    (hr : ∀ i, 0 < rLim i ∧ rLim i < 1) (hα : ∃ i, 0 < α i) :
    0 < leadingExpC α rLim := by
  obtain ⟨i, hi⟩ := hα
  have hlog : 0 < - Real.log (rLim i) := neg_pos.mpr (Real.log_neg (hr i).1 (hr i).2)
  have hdiv : 0 < α i / (- Real.log (rLim i)) := div_pos hi hlog
  exact lt_of_lt_of_le hdiv (Finset.le_sup' (fun j ↦ α j / (- Real.log (rLim j)))
    (Finset.mem_univ i))

/-- Pointwise bound $\alpha_i \le C (-\log r_i)$ for every index $i$. -/
lemma alpha_le_leadingExpC_mul {ι : Type*} [Fintype ι] [Nonempty ι] {α rLim : ι → ℝ}
    (hr : ∀ i, 0 < rLim i ∧ rLim i < 1) (i : ι) :
    α i ≤ leadingExpC α rLim * (- Real.log (rLim i)) := by
  have hlog : 0 < - Real.log (rLim i) := neg_pos.mpr (Real.log_neg (hr i).1 (hr i).2)
  have hle : α i / (- Real.log (rLim i)) ≤ leadingExpC α rLim :=
    Finset.le_sup' (fun j ↦ α j / (- Real.log (rLim j))) (Finset.mem_univ i)
  exact (div_le_iff₀ hlog).mp hle

/-- The subset $\mathcal{J}$ of indices maximizing $\alpha_i / (-\log r_i)$. -/
noncomputable def maximizerSet {ι : Type*} [Fintype ι] [Nonempty ι] (α rLim : ι → ℝ) :
    Finset ι :=
  @Finset.filter ι (fun i ↦ α i / (- Real.log (rLim i)) = leadingExpC α rLim)
    (Classical.decPred _) Finset.univ

lemma maximizerSet_def {ι : Type*} [Fintype ι] [Nonempty ι] (α rLim : ι → ℝ) :
    maximizerSet α rLim =
      @Finset.filter ι (fun i ↦ α i / (- Real.log (rLim i)) = leadingExpC α rLim)
        (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =]
lemma mem_maximizerSet_iff {ι : Type*} [Fintype ι] [Nonempty ι] {α rLim : ι → ℝ} {i : ι} :
    i ∈ maximizerSet α rLim ↔ α i / (- Real.log (rLim i)) = leadingExpC α rLim := by
  simp [maximizerSet]

lemma maximizerSet_nonempty {ι : Type*} [Fintype ι] [Nonempty ι] (α rLim : ι → ℝ) :
    (maximizerSet α rLim).Nonempty := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    fun j ↦ α j / (- Real.log (rLim j))
  exact ⟨i, mem_maximizerSet_iff.mpr hi.symm⟩

/-- Evaluation of `leadingExpC` at any maximizing index $j_0 \in \mathcal{J}$. -/
lemma leadingExpC_eq_of_mem_maximizerSet {ι : Type*} [Fintype ι] [Nonempty ι]
    {α rLim : ι → ℝ} {j₀ : ι} (hj₀ : j₀ ∈ maximizerSet α rLim) :
    leadingExpC α rLim = α j₀ / (- Real.log (rLim j₀)) :=
  (mem_maximizerSet_iff.mp hj₀).symm

/-- Singleton-maximizer evaluation of `leadingExpC` when $\mathcal{J} = \{j_0\}$. -/
lemma leadingExpC_eq_of_maximizerSet_singleton {ι : Type*} [Fintype ι] [Nonempty ι]
    {α rLim : ι → ℝ} {j₀ : ι} (hJ : maximizerSet α rLim = {j₀}) :
    leadingExpC α rLim = α j₀ / (- Real.log (rLim j₀)) := by
  have hj₀ : j₀ ∈ maximizerSet α rLim := by simp [hJ]
  exact leadingExpC_eq_of_mem_maximizerSet hj₀

/-- The finite exponential sum $\sum_i q_{i,n} r_{i,n}^M$. -/
noncomputable def thresholdSum {ι : Type*} [Fintype ι] (qSeq rSeq : ι → ℕ → ℝ) (n : ℕ)
    (M : ℝ) : ℝ :=
  ∑ i : ι, qSeq i n * (rSeq i n) ^ M

lemma thresholdSum_def {ι : Type*} [Fintype ι] (qSeq rSeq : ι → ℕ → ℝ) (n : ℕ) (M : ℝ) :
    thresholdSum qSeq rSeq n M = ∑ i : ι, qSeq i n * (rSeq i n) ^ M := by rfl

@[simp, grind =]
lemma thresholdSum_zero {ι : Type*} [Fintype ι] (qSeq rSeq : ι → ℕ → ℝ) (n : ℕ) :
    thresholdSum qSeq rSeq n 0 = ∑ i : ι, qSeq i n := by
  simp [thresholdSum]

/-- Constant term $c$ solving $\sum_{j \in \mathcal{J}} c_j r_j^c = 1$. -/
noncomputable def limitConst {ι : Type*} [Fintype ι] [Nonempty ι] (cCoeff rLim α : ι → ℝ) : ℝ :=
  @dite ℝ (∃! c : ℝ, ∑ j ∈ maximizerSet α rLim, cCoeff j * (rLim j) ^ c = 1)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h.exists) (fun _ ↦ 0)

lemma limitConst_def {ι : Type*} [Fintype ι] [Nonempty ι] (cCoeff rLim α : ι → ℝ) :
    limitConst cCoeff rLim α =
      @dite ℝ (∃! c : ℝ, ∑ j ∈ maximizerSet α rLim, cCoeff j * (rLim j) ^ c = 1)
        (Classical.propDecidable _) (fun h ↦ Classical.choose h.exists) (fun _ ↦ 0) := by rfl

lemma limitConst_spec {ι : Type*} [Fintype ι] [Nonempty ι] {cCoeff rLim α : ι → ℝ}
    (hc : ∀ i, 0 < cCoeff i) (hr : ∀ i, 0 < rLim i ∧ rLim i < 1) :
    ∑ j ∈ maximizerSet α rLim, cCoeff j * (rLim j) ^ limitConst cCoeff rLim α = 1 := by
  have hex : ∃! c : ℝ, ∑ j ∈ maximizerSet α rLim, cCoeff j * (rLim j) ^ c = 1 :=
    exists_unique_finset_exp_sum_eq_one (maximizerSet α rLim) (maximizerSet_nonempty α rLim)
      (fun j _ ↦ hc j) (fun j _ ↦ hr j)
  rw [limitConst, dite_eq_left hex]
  exact Classical.choose_spec hex.exists

lemma limitConst_unique {ι : Type*} [Fintype ι] [Nonempty ι] {cCoeff rLim α : ι → ℝ}
    (hc : ∀ i, 0 < cCoeff i) (hr : ∀ i, 0 < rLim i ∧ rLim i < 1) {c : ℝ}
    (heq : ∑ j ∈ maximizerSet α rLim, cCoeff j * (rLim j) ^ c = 1) :
    c = limitConst cCoeff rLim α := by
  have hex : ∃! x : ℝ, ∑ j ∈ maximizerSet α rLim, cCoeff j * (rLim j) ^ x = 1 :=
    exists_unique_finset_exp_sum_eq_one (maximizerSet α rLim) (maximizerSet_nonempty α rLim)
      (fun j _ ↦ hc j) (fun j _ ↦ hr j)
  exact hex.unique heq (limitConst_spec hc hr)

/-- Closed-form formula $c = \log c_{j_0} / (-\log r_{j_0})$ when $\mathcal{J} = \{j_0\}$. -/
theorem limitConst_eq_of_maximizerSet_singleton {ι : Type*} [Fintype ι] [Nonempty ι]
    {cCoeff rLim α : ι → ℝ} {j₀ : ι} (hc : ∀ i, 0 < cCoeff i)
    (hr : ∀ i, 0 < rLim i ∧ rLim i < 1) (hJ : maximizerSet α rLim = {j₀}) :
    limitConst cCoeff rLim α = Real.log (cCoeff j₀) / (- Real.log (rLim j₀)) := by
  symm
  refine limitConst_unique hc hr ?_
  rw [hJ, Finset.sum_singleton, Real.rpow_def_of_pos (hr j₀).1]
  have hlog_ne : Real.log (rLim j₀) ≠ 0 := (Real.log_neg (hr j₀).1 (hr j₀).2).ne
  have hexp : Real.log (rLim j₀) * (Real.log (cCoeff j₀) / (- Real.log (rLim j₀))) =
      - Real.log (cCoeff j₀) := by
    field_simp [hlog_ne]
  rw [hexp, Real.exp_neg, Real.exp_log (hc j₀), mul_inv_cancel₀ (hc j₀).ne']

/-- Base-2 closed-form formula $c = \log_2 c_{j_0} / (-\log_2 r_{j_0})$ when
$\mathcal{J} = \{j_0\}$. -/
theorem limitConst_eq_logb2_of_maximizerSet_singleton {ι : Type*} [Fintype ι] [Nonempty ι]
    {cCoeff rLim α : ι → ℝ} {j₀ : ι} (hc : ∀ i, 0 < cCoeff i)
    (hr : ∀ i, 0 < rLim i ∧ rLim i < 1) (hJ : maximizerSet α rLim = {j₀}) :
    limitConst cCoeff rLim α = Real.logb 2 (cCoeff j₀) / (- Real.logb 2 (rLim j₀)) := by
  rw [limitConst_eq_of_maximizerSet_singleton hc hr hJ, Real.logb, Real.logb]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hlogr : Real.log (rLim j₀) ≠ 0 := (Real.log_neg (hr j₀).1 (hr j₀).2).ne
  field_simp [hlog2, hlogr]

/-- Real threshold solution $M(n)$ of $\sum_i q_{i,n} r_{i,n}^{M(n)} = 1$. -/
noncomputable def thresholdReal {ι : Type*} [Fintype ι] (qSeq rSeq : ι → ℕ → ℝ) (n : ℕ) : ℝ :=
  @dite ℝ (∃! M : ℝ, thresholdSum qSeq rSeq n M = 1) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h.exists) (fun _ ↦ 0)

lemma thresholdReal_def {ι : Type*} [Fintype ι] (qSeq rSeq : ι → ℕ → ℝ) (n : ℕ) :
    thresholdReal qSeq rSeq n =
      @dite ℝ (∃! M : ℝ, thresholdSum qSeq rSeq n M = 1) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h.exists) (fun _ ↦ 0) := by rfl

lemma thresholdReal_spec {ι : Type*} [Fintype ι] [Nonempty ι] {qSeq rSeq : ι → ℕ → ℝ} {n : ℕ}
    (hq : ∀ i, 0 < qSeq i n) (hr : ∀ i, 0 < rSeq i n ∧ rSeq i n < 1) :
    thresholdSum qSeq rSeq n (thresholdReal qSeq rSeq n) = 1 := by
  have hex : ∃! M : ℝ, thresholdSum qSeq rSeq n M = 1 := by
    simpa only [thresholdSum_def] using
      exists_unique_finset_exp_sum_eq_one Finset.univ Finset.univ_nonempty
        (fun i _ ↦ hq i) (fun i _ ↦ hr i)
  rw [thresholdReal, dite_eq_left hex]
  exact Classical.choose_spec hex.exists

lemma thresholdSum_strictAnti {ι : Type*} [Fintype ι] [Nonempty ι] {qSeq rSeq : ι → ℕ → ℝ}
    {n : ℕ} (hq : ∀ i, 0 < qSeq i n) (hr : ∀ i, 0 < rSeq i n ∧ rSeq i n < 1) :
    StrictAnti (thresholdSum qSeq rSeq n) := by
  intro t₁ t₂ hlt
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
    mul_lt_mul_of_pos_left ?_ (hq i)
  rw [Real.rpow_def_of_pos (hr i).1, Real.rpow_def_of_pos (hr i).1, Real.exp_lt_exp]
  have hlog : Real.log (rSeq i n) < 0 := Real.log_neg (hr i).1 (hr i).2
  nlinarith

/-- Integer threshold $N(n) = \min\{k \ge 1 : \sum_i q_{i,n} r_{i,n}^k < 1\}$. -/
noncomputable def thresholdNat {ι : Type*} [Fintype ι] (qSeq rSeq : ι → ℕ → ℝ) (n : ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ thresholdSum qSeq rSeq n (k : ℝ) < 1}

lemma thresholdNat_def {ι : Type*} [Fintype ι] (qSeq rSeq : ι → ℕ → ℝ) (n : ℕ) :
    thresholdNat qSeq rSeq n = sInf {k : ℕ | 1 ≤ k ∧ thresholdSum qSeq rSeq n (k : ℝ) < 1} := by
  rfl

/-- Restricting `thresholdSum` to an active subset `S : Finset ι` outside which `qSeq i n = 0`.
-/
lemma thresholdSum_subtype {ι : Type*} [Fintype ι] (S : Finset ι) {qSeq rSeq : ι → ℕ → ℝ}
    {n : ℕ} (hq0 : ∀ i, i ∉ S → qSeq i n = 0) (M : ℝ) :
    thresholdSum qSeq rSeq n M =
      thresholdSum (fun j : S ↦ qSeq j.1) (fun j : S ↦ rSeq j.1) n M := by
  classical
  rw [thresholdSum_def, thresholdSum_def]
  rw [← Finset.sum_subset (Finset.subset_univ S) fun i _ hiS ↦ by rw [hq0 i hiS, zero_mul]]
  exact (Finset.sum_coe_sort S fun i ↦ qSeq i n * (rSeq i n) ^ M).symm

/-- Restricting `thresholdReal` to an active subset `S : Finset ι` outside which `qSeq i n = 0`.
-/
lemma thresholdReal_subtype {ι : Type*} [Fintype ι] (S : Finset ι) {qSeq rSeq : ι → ℕ → ℝ}
    {n : ℕ} (hq0 : ∀ i, i ∉ S → qSeq i n = 0) :
    thresholdReal qSeq rSeq n =
      thresholdReal (fun j : S ↦ qSeq j.1) (fun j : S ↦ rSeq j.1) n := by
  have hsum : thresholdSum qSeq rSeq n =
      thresholdSum (fun j : S ↦ qSeq j.1) (fun j : S ↦ rSeq j.1) n :=
    funext (thresholdSum_subtype S hq0)
  rw [thresholdReal_def, thresholdReal_def, hsum]

/-- Restricting `thresholdNat` to an active subset `S : Finset ι` outside which `qSeq i n = 0`.
-/
lemma thresholdNat_subtype {ι : Type*} [Fintype ι] (S : Finset ι) {qSeq rSeq : ι → ℕ → ℝ}
    {n : ℕ} (hq0 : ∀ i, i ∉ S → qSeq i n = 0) :
    thresholdNat qSeq rSeq n =
      thresholdNat (fun j : S ↦ qSeq j.1) (fun j : S ↦ rSeq j.1) n := by
  simp only [thresholdNat_def, thresholdSum_subtype S hq0]

/-- When $M(n) \ge 0$, the integer threshold $N(n)$ satisfies $N(n) = \lfloor M(n) \rfloor + 1$.
-/
theorem thresholdNat_eq_floor_add_one {ι : Type*} [Fintype ι] [Nonempty ι]
    {qSeq rSeq : ι → ℕ → ℝ} {n : ℕ} (hq : ∀ i, 0 < qSeq i n)
    (hr : ∀ i, 0 < rSeq i n ∧ rSeq i n < 1) (hM : 0 ≤ thresholdReal qSeq rSeq n) :
    thresholdNat qSeq rSeq n = Nat.floor (thresholdReal qSeq rSeq n) + 1 := by
  let M := thresholdReal qSeq rSeq n
  let m := Nat.floor M + 1
  have hanti := thresholdSum_strictAnti hq hr
  have hspec : thresholdSum qSeq rSeq n M = 1 := thresholdReal_spec hq hr
  have hmem : m ∈ {k : ℕ | 1 ≤ k ∧ thresholdSum qSeq rSeq n (k : ℝ) < 1} := by
    refine ⟨by omega, ?_⟩
    rw [← hspec]
    have hlt_m : M < (m : ℝ) := by
      dsimp only [m]
      push_cast
      exact Nat.lt_floor_add_one M
    exact hanti hlt_m
  refine le_antisymm (Nat.sInf_le hmem) ?_
  refine le_csInf ⟨m, hmem⟩ fun k hk ↦ ?_
  have hlt_real : M < (k : ℝ) := by
    by_contra! hle
    have hge : thresholdSum qSeq rSeq n M ≤ thresholdSum qSeq rSeq n (k : ℝ) :=
      hanti.antitone hle
    linarith [hk.2]
  have hfl : Nat.floor M < k := (Nat.floor_lt hM).mpr hlt_real
  dsimp only [M] at hfl
  omega

/-- Whenever $\sum_i q_{i,n} \ge 1$ (equivalently $M(n) \ge 0$), the integer threshold satisfies
$N(n) = \lfloor M(n) \rfloor + 1$. -/
theorem thresholdNat_eq_of_one_le_sum {ι : Type*} [Fintype ι] [Nonempty ι]
    {qSeq rSeq : ι → ℕ → ℝ} {n : ℕ} (hq : ∀ i, 0 < qSeq i n)
    (hr : ∀ i, 0 < rSeq i n ∧ rSeq i n < 1) (hsum : 1 ≤ thresholdSum qSeq rSeq n 0) :
    thresholdNat qSeq rSeq n = (⌊thresholdReal qSeq rSeq n⌋).toNat + 1 := by
  let M := thresholdReal qSeq rSeq n
  have hanti := thresholdSum_strictAnti hq hr
  have hspec : thresholdSum qSeq rSeq n M = 1 := thresholdReal_spec hq hr
  have hM : 0 ≤ M := by
    by_contra! hneg
    have hgt : thresholdSum qSeq rSeq n 0 < thresholdSum qSeq rSeq n M := hanti hneg
    linarith
  have hfl_eq : (⌊M⌋).toNat = Nat.floor M := by
    have h0 : 0 ≤ ⌊M⌋ := Int.floor_nonneg.mpr hM
    have h1 : ((⌊M⌋).toNat : ℝ) ≤ M := by
      have hle := Int.floor_le M
      exact_mod_cast (Int.toNat_of_nonneg h0).symm ▸ hle
    have h2 : M < ((⌊M⌋).toNat : ℝ) + 1 := by
      have hlt := Int.lt_floor_add_one M
      have hcast : ((⌊M⌋).toNat : ℝ) = (⌊M⌋ : ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
      linarith
    exact (Nat.floor_eq_iff hM).mpr ⟨h1, h2⟩
  rw [thresholdNat_eq_floor_add_one hq hr hM, hfl_eq]

/-- Exact all-$n$ identity $N(n) = \max(1, \lfloor M(n) \rfloor + 1)$ holding unconditionally
whenever $q_{i,n} > 0$ and $0 < r_{i,n} < 1$. -/
theorem thresholdNat_eq_max {ι : Type*} [Fintype ι] [Nonempty ι]
    {qSeq rSeq : ι → ℕ → ℝ} {n : ℕ} (hq : ∀ i, 0 < qSeq i n)
    (hr : ∀ i, 0 < rSeq i n ∧ rSeq i n < 1) :
    thresholdNat qSeq rSeq n = max 1 (⌊thresholdReal qSeq rSeq n⌋ + 1).toNat := by
  let M := thresholdReal qSeq rSeq n
  have hanti := thresholdSum_strictAnti hq hr
  have hspec : thresholdSum qSeq rSeq n M = 1 := thresholdReal_spec hq hr
  by_cases hM : 0 ≤ M
  · have hsum : 1 ≤ thresholdSum qSeq rSeq n 0 := by
      rw [← hspec]
      exact hanti.antitone hM
    have h0 : 0 ≤ ⌊M⌋ := Int.floor_nonneg.mpr hM
    have htoNat : (⌊M⌋ + 1).toNat = (⌊M⌋).toNat + 1 := by omega
    rw [thresholdNat_eq_of_one_le_sum hq hr hsum, htoNat]
    dsimp only [M]
    omega
  · push Not at hM
    have hfl_neg : ⌊M⌋ < 0 := Int.floor_lt.mpr (by simpa using hM)
    have htoNat0 : (⌊M⌋ + 1).toNat = 0 := by omega
    rw [htoNat0, Nat.max_zero]
    have hmem1 : 1 ∈ {k : ℕ | 1 ≤ k ∧ thresholdSum qSeq rSeq n (k : ℝ) < 1} := by
      refine ⟨le_rfl, ?_⟩
      rw [Nat.cast_one, ← hspec]
      exact hanti (by linarith)
    exact le_antisymm (Nat.sInf_le hmem1) (le_csInf ⟨1, hmem1⟩ fun k hk ↦ hk.1)

/-- Any error sequence satisfying $f(n) = O(1/n)$ also satisfies $f(n) = o(1 / \log n)$ as
$n \to \infty$. -/
theorem isLittleO_inv_log {f : ℕ → ℝ}
    (hf : f =O[atTop] (fun n : ℕ ↦ (1 : ℝ) / n)) :
    f =o[atTop] (fun n : ℕ ↦ 1 / Real.log (n : ℝ)) := by
  refine hf.trans_isLittleO ?_
  have hlog : (fun n : ℕ ↦ Real.log (n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) :=
    Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop
  rw [isLittleO_iff] at hlog ⊢
  intro ε hε
  filter_upwards [hlog hε, eventually_ge_atTop 2] with n hn hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rw [Real.norm_of_nonneg hlog_pos.le, Real.norm_of_nonneg hn_pos.le] at hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  rw [div_le_iff₀ hn_pos]
  calc
    (1 : ℝ) = (1 / Real.log (n : ℝ)) * Real.log (n : ℝ) := by field_simp [hlog_pos.ne']
    _ ≤ (1 / Real.log (n : ℝ)) * (ε * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hn (by positivity)
    _ = ε * (1 / Real.log (n : ℝ)) * (n : ℝ) := by ring

/-- Whenever $r_n - r = o(1 / \log n)$ with $0 < r$ and $r_n > 0$ eventually, we have $r_n \to r$
and $\log r_n - \log r = o(1 / \log n)$. -/
lemma isLittleO_log_sub_of_isLittleO {rSeq : ℕ → ℝ} {rLim : ℝ} (hr0 : 0 < rLim)
    (hr_pos : ∀ᶠ n in atTop, 0 < rSeq n)
    (hr_asymp : (fun n : ℕ ↦ rSeq n - rLim) =o[atTop] (fun n : ℕ ↦ 1 / Real.log (n : ℝ))) :
    Tendsto rSeq atTop (nhds rLim) ∧
      (fun n : ℕ ↦ Real.log (rSeq n) - Real.log rLim) =o[atTop]
        (fun n : ℕ ↦ 1 / Real.log (n : ℝ)) := by
  have hr_tend : Tendsto rSeq atTop (nhds rLim) := by
    have hsub : (fun n : ℕ ↦ rSeq n - rLim) =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
      refine hr_asymp.trans ?_
      have hinv : Tendsto (fun n : ℕ ↦ 1 / Real.log (n : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      simpa [isLittleO_const_iff one_ne_zero] using hinv
    have h0 : Tendsto (fun n : ℕ ↦ rSeq n - rLim) atTop (nhds 0) := by
      simpa [isLittleO_const_iff one_ne_zero] using hsub
    simpa using h0.add_const rLim
  refine ⟨hr_tend, ?_⟩
  have hbound : ∀ᶠ n in atTop,
      ‖Real.log (rSeq n) - Real.log rLim‖ ≤ (2 / rLim) * ‖rSeq n - rLim‖ := by
    have hhalf : ∀ᶠ n in atTop, rLim / 2 < rSeq n :=
      hr_tend.eventually (lt_mem_nhds (by linarith))
    filter_upwards [hr_pos, hhalf] with n hrn_pos hlow
    have h1 : Real.log (rSeq n) - Real.log rLim ≤ (rSeq n - rLim) / rLim := by
      have hpos : 0 < rSeq n / rLim := div_pos hrn_pos hr0
      have hlog_le := Real.log_le_sub_one_of_pos hpos
      rw [Real.log_div hrn_pos.ne' hr0.ne'] at hlog_le
      calc
        Real.log (rSeq n) - Real.log rLim ≤ rSeq n / rLim - 1 := hlog_le
        _ = (rSeq n - rLim) / rLim := by field_simp [hr0.ne']
    have h2 : Real.log rLim - Real.log (rSeq n) ≤ (rLim - rSeq n) / rSeq n := by
      have hpos : 0 < rLim / rSeq n := div_pos hr0 hrn_pos
      have hlog_le := Real.log_le_sub_one_of_pos hpos
      rw [Real.log_div hr0.ne' hrn_pos.ne'] at hlog_le
      calc
        Real.log rLim - Real.log (rSeq n) ≤ rLim / rSeq n - 1 := hlog_le
        _ = (rLim - rSeq n) / rSeq n := by field_simp [hrn_pos.ne']
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
    have habs : |rSeq n - rLim| / rLim ≤ (2 / rLim) * |rSeq n - rLim| := by
      have hnn : 0 ≤ |rSeq n - rLim| / rLim := div_nonneg (abs_nonneg _) hr0.le
      calc
        |rSeq n - rLim| / rLim ≤ 2 * (|rSeq n - rLim| / rLim) := by linarith
        _ = (2 / rLim) * |rSeq n - rLim| := by ring
    have habs2 : |rSeq n - rLim| / rSeq n ≤ (2 / rLim) * |rSeq n - rLim| := by
      have hle_inv : (rSeq n)⁻¹ ≤ 2 / rLim := by
        rw [inv_le_iff_one_le_mul₀ hrn_pos]
        have hmul : 1 ≤ 2 / rLim * rSeq n ↔ rLim / 2 ≤ rSeq n := by
          field_simp [hr0.ne']
        exact hmul.mpr hlow.le
      calc
        |rSeq n - rLim| / rSeq n = (rSeq n)⁻¹ * |rSeq n - rLim| := by ring
        _ ≤ (2 / rLim) * |rSeq n - rLim| :=
          mul_le_mul_of_nonneg_right hle_inv (abs_nonneg _)
    constructor
    · have hsub : (rLim - rSeq n) / rSeq n ≤ |rSeq n - rLim| / rSeq n := by
        rw [abs_sub_comm]
        exact div_le_div_of_nonneg_right (le_abs_self _) hrn_pos.le
      linarith
    · have hsub : (rSeq n - rLim) / rLim ≤ |rSeq n - rLim| / rLim :=
        div_le_div_of_nonneg_right (le_abs_self _) hr0.le
      linarith
  exact (IsBigO.of_bound (2 / rLim) hbound).trans_isLittleO hr_asymp

private lemma tendsto_thresholdSum_shifted {ι : Type*} [Fintype ι] [Nonempty ι]
    {cCoeff rLim α : ι → ℝ} {qSeq rSeq : ι → ℕ → ℝ} (hc : ∀ i, 0 < cCoeff i)
    (hr : ∀ i, 0 < rLim i ∧ rLim i < 1)
    (hq_pos : ∀ᶠ n in atTop, ∀ i, 0 < qSeq i n)
    (hr_range : ∀ᶠ n in atTop, ∀ i, 0 < rSeq i n ∧ rSeq i n < 1)
    (hq_asymp : ∀ i, Tendsto (fun n : ℕ ↦ qSeq i n / (cCoeff i * (n : ℝ) ^ (α i))) atTop (nhds 1))
    (hr_asymp : ∀ i, (fun n : ℕ ↦ rSeq i n - rLim i) =o[atTop] (fun n : ℕ ↦ 1 / Real.log (n : ℝ)))
    (δ : ℝ) :
    Tendsto (fun n : ℕ ↦ thresholdSum qSeq rSeq n
        (leadingExpC α rLim * Real.log (n : ℝ) + limitConst cCoeff rLim α + δ))
      atTop (nhds (∑ j ∈ maximizerSet α rLim,
        cCoeff j * (rLim j) ^ (limitConst cCoeff rLim α + δ))) := by
  classical
  let C := leadingExpC α rLim
  let c := limitConst cCoeff rLim α
  let target : ι → ℝ := fun i ↦
    if i ∈ maximizerSet α rLim then cCoeff i * (rLim i) ^ (c + δ) else 0
  have hsum_target : ∑ i : ι, target i =
      ∑ j ∈ maximizerSet α rLim, cCoeff j * (rLim j) ^ (c + δ) := by
    simp only [target, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    congr 1
    ext j
    simp
  rw [← hsum_target]
  refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
  have hlog_diff_o : (fun n : ℕ ↦ Real.log (rSeq i n) - Real.log (rLim i)) =o[atTop]
      (fun n : ℕ ↦ 1 / Real.log (n : ℝ)) :=
    (isLittleO_log_sub_of_isLittleO (hr i).1 (hr_range.mono fun _ h ↦ (h i).1) (hr_asymp i)).2
  have hmul_log_tend :
      Tendsto (fun n : ℕ ↦ (C * Real.log (n : ℝ) + c + δ) *
        (Real.log (rSeq i n) - Real.log (rLim i))) atTop (nhds 0) := by
    have hbig :
        (fun n : ℕ ↦ C * Real.log (n : ℝ) + c + δ) =O[atTop]
          (fun n : ℕ ↦ Real.log (n : ℝ)) := by
      have h1 : (fun n : ℕ ↦ C * Real.log (n : ℝ)) =O[atTop] (fun n : ℕ ↦ Real.log (n : ℝ)) :=
        (isBigO_refl _ _).const_mul_left C
      have h2 : (fun _ : ℕ ↦ c + δ) =O[atTop] (fun n : ℕ ↦ Real.log (n : ℝ)) :=
        (Real.isLittleO_const_log_atTop.comp_tendsto tendsto_natCast_atTop_atTop).isBigO
      simpa only [add_assoc] using h1.add h2
    have hprod_o := hbig.mul_isLittleO hlog_diff_o
    have hinv_eq : (fun n : ℕ ↦ Real.log (n : ℝ) * (1 / Real.log (n : ℝ))) =ᶠ[atTop]
        fun _ : ℕ ↦ (1 : ℝ) := by
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hlog_pos : 0 < Real.log (n : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      field_simp [hlog_pos.ne']
    exact (isLittleO_const_iff one_ne_zero).mp (hprod_o.congr' EventuallyEq.rfl hinv_eq)
  have hexp_eq : ∀ᶠ n in atTop,
      qSeq i n * (rSeq i n) ^ (C * Real.log (n : ℝ) + c + δ) =
        (qSeq i n / (cCoeff i * (n : ℝ) ^ (α i))) * cCoeff i *
          Real.exp ((C * Real.log (n : ℝ) + c + δ) *
            (Real.log (rSeq i n) - Real.log (rLim i))) *
          Real.exp ((α i + C * Real.log (rLim i)) * Real.log (n : ℝ)) *
          (rLim i) ^ (c + δ) := by
    filter_upwards [hq_pos, hr_range, eventually_ge_atTop 2] with n _ hnr hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [Real.rpow_def_of_pos (hnr i).1, Real.rpow_def_of_pos hn_pos,
      Real.rpow_def_of_pos (hr i).1]
    have hprod_exp :
        Real.exp ((C * Real.log (n : ℝ) + c + δ) *
            (Real.log (rSeq i n) - Real.log (rLim i))) *
            Real.exp ((α i + C * Real.log (rLim i)) * Real.log (n : ℝ)) *
            Real.exp (Real.log (rLim i) * (c + δ)) =
          Real.exp (Real.log (n : ℝ) * α i) *
            Real.exp (Real.log (rSeq i n) * (C * Real.log (n : ℝ) + c + δ)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    calc
      qSeq i n * Real.exp (Real.log (rSeq i n) * (C * Real.log (n : ℝ) + c + δ))
          = (qSeq i n / (cCoeff i * Real.exp (Real.log (n : ℝ) * α i))) * cCoeff i *
              (Real.exp (Real.log (n : ℝ) * α i) *
                Real.exp (Real.log (rSeq i n) * (C * Real.log (n : ℝ) + c + δ))) := by
            have hc_ne : cCoeff i ≠ 0 := (hc i).ne'
            have hexp_ne : Real.exp (Real.log (n : ℝ) * α i) ≠ 0 := Real.exp_ne_zero _
            field_simp [hc_ne, hexp_ne]
      _ = (qSeq i n / (cCoeff i * Real.exp (Real.log (n : ℝ) * α i))) * cCoeff i *
            Real.exp ((C * Real.log (n : ℝ) + c + δ) *
              (Real.log (rSeq i n) - Real.log (rLim i))) *
            Real.exp ((α i + C * Real.log (rLim i)) * Real.log (n : ℝ)) *
            Real.exp (Real.log (rLim i) * (c + δ)) := by
          rw [← hprod_exp]
          ring
  have hprefix : Tendsto (fun n : ℕ ↦
      (qSeq i n / (cCoeff i * (n : ℝ) ^ (α i))) * cCoeff i *
        Real.exp ((C * Real.log (n : ℝ) + c + δ) *
          (Real.log (rSeq i n) - Real.log (rLim i))))
      atTop (nhds (cCoeff i)) := by
    have h1 := ((hq_asymp i).mul_const (cCoeff i)).mul
      (Real.continuous_exp.tendsto 0 |>.comp hmul_log_tend)
    simpa [Real.exp_zero] using h1
  by_cases hiJ : i ∈ maximizerSet α rLim
  · have hzero : α i + C * Real.log (rLim i) = 0 := by
      rw [mem_maximizerSet_iff] at hiJ
      have hlog : - Real.log (rLim i) ≠ 0 :=
        (neg_pos.mpr (Real.log_neg (hr i).1 (hr i).2)).ne'
      have hmul : α i = C * (- Real.log (rLim i)) := (div_eq_iff hlog).mp hiJ
      linarith
    have hlim : Tendsto (fun n : ℕ ↦
        (qSeq i n / (cCoeff i * (n : ℝ) ^ (α i))) * cCoeff i *
          Real.exp ((C * Real.log (n : ℝ) + c + δ) *
            (Real.log (rSeq i n) - Real.log (rLim i))) *
          Real.exp ((α i + C * Real.log (rLim i)) * Real.log (n : ℝ)) *
          (rLim i) ^ (c + δ)) atTop (nhds (cCoeff i * (rLim i) ^ (c + δ))) := by
      have h' := (hprefix.mul_const (1 : ℝ)).mul_const ((rLim i) ^ (c + δ))
      rw [mul_one] at h'
      refine h'.congr fun n ↦ ?_
      simp only [hzero, zero_mul, Real.exp_zero]
    have hlim' := hlim.congr' (hexp_eq.mono fun _ h ↦ h.symm)
    simpa only [target, ite_eq_left hiJ, C, c] using hlim'
  · have hneg : α i + C * Real.log (rLim i) < 0 := by
      have hle := alpha_le_leadingExpC_mul (α := α) hr i
      have hne : α i / (- Real.log (rLim i)) ≠ C := by
        simpa [mem_maximizerSet_iff, C] using hiJ
      have hlog : 0 < - Real.log (rLim i) := neg_pos.mpr (Real.log_neg (hr i).1 (hr i).2)
      have hlt : α i / (- Real.log (rLim i)) < C :=
        lt_of_le_of_ne ((div_le_iff₀ hlog).mpr hle) hne
      have := (div_lt_iff₀ hlog).mp hlt
      linarith
    have hexp0 : Tendsto (fun n : ℕ ↦
        Real.exp ((α i + C * Real.log (rLim i)) * Real.log (n : ℝ))) atTop (nhds 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      exact (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop_of_neg
        hneg
    have hlim : Tendsto (fun n : ℕ ↦
        (qSeq i n / (cCoeff i * (n : ℝ) ^ (α i))) * cCoeff i *
          Real.exp ((C * Real.log (n : ℝ) + c + δ) *
            (Real.log (rSeq i n) - Real.log (rLim i))) *
          Real.exp ((α i + C * Real.log (rLim i)) * Real.log (n : ℝ)) *
          (rLim i) ^ (c + δ)) atTop (nhds 0) := by
      have h' := (hprefix.mul hexp0).mul_const ((rLim i) ^ (c + δ))
      simpa using h'
    have hlim' := hlim.congr' (hexp_eq.mono fun _ h ↦ h.symm)
    simpa only [target, ite_eq_right hiJ, C, c] using hlim'

/-- Asymptotic expansion $M(n) = C \log n + c + o(1)$ for the real threshold solution $M(n)$ of
$\sum_i q_{i,n} r_{i,n}^{M(n)} = 1$. Notice that only `∃ i, 0 < α i` is required, allowing other
indices to have $\alpha_i \le 0$. -/
theorem tendsto_thresholdReal_sub {ι : Type*} [Fintype ι] [Nonempty ι]
    {cCoeff rLim α : ι → ℝ} {qSeq rSeq : ι → ℕ → ℝ} (hc : ∀ i, 0 < cCoeff i)
    (hr : ∀ i, 0 < rLim i ∧ rLim i < 1) (hα : ∃ i, 0 < α i)
    (hq_pos : ∀ᶠ n in atTop, ∀ i, 0 < qSeq i n)
    (hr_range : ∀ᶠ n in atTop, ∀ i, 0 < rSeq i n ∧ rSeq i n < 1)
    (hq_asymp : ∀ i, Tendsto (fun n : ℕ ↦ qSeq i n / (cCoeff i * (n : ℝ) ^ (α i))) atTop (nhds 1))
    (hr_asymp : ∀ i, (fun n : ℕ ↦ rSeq i n - rLim i) =o[atTop] (fun n : ℕ ↦ 1 / Real.log (n : ℝ))) :
    Tendsto (fun n : ℕ ↦ thresholdReal qSeq rSeq n -
        (leadingExpC α rLim * Real.log (n : ℝ) + limitConst cCoeff rLim α))
      atTop (nhds 0) := by
  have _hC_pos : 0 < leadingExpC α rLim := leadingExpC_pos hr hα
  rw [Metric.tendsto_atTop]
  intro ε hε
  let J := maximizerSet α rLim
  have hJ : J.Nonempty := maximizerSet_nonempty α rLim
  let c := limitConst cCoeff rLim α
  have hc_eq : ∑ j ∈ J, cCoeff j * (rLim j) ^ c = 1 := limitConst_spec hc hr
  have hsum_anti : StrictAnti (fun t : ℝ ↦ ∑ j ∈ J, cCoeff j * (rLim j) ^ t) := by
    intro t₁ t₂ hlt
    refine Finset.sum_lt_sum_of_nonempty hJ fun j _ ↦ mul_lt_mul_of_pos_left ?_ (hc j)
    rw [Real.rpow_def_of_pos (hr j).1, Real.rpow_def_of_pos (hr j).1, Real.exp_lt_exp]
    nlinarith [Real.log_neg (hr j).1 (hr j).2]
  have htop_lim : ∑ j ∈ J, cCoeff j * (rLim j) ^ (c + ε) < 1 := by
    rw [← hc_eq]
    exact hsum_anti (by linarith)
  have hbot_lim : 1 < ∑ j ∈ J, cCoeff j * (rLim j) ^ (c - ε) := by
    rw [← hc_eq]
    exact hsum_anti (by linarith)
  have ht_top :=
    (tendsto_thresholdSum_shifted hc hr hq_pos hr_range hq_asymp hr_asymp ε).eventually
      (gt_mem_nhds htop_lim)
  have ht_bot :=
    (tendsto_thresholdSum_shifted hc hr hq_pos hr_range hq_asymp hr_asymp (-ε)).eventually
      (lt_mem_nhds hbot_lim)
  have hev : ∀ᶠ n in atTop,
      thresholdSum qSeq rSeq n (leadingExpC α rLim * Real.log (n : ℝ) + c + ε) < 1 ∧
        1 < thresholdSum qSeq rSeq n (leadingExpC α rLim * Real.log (n : ℝ) + c - ε) ∧
        (∀ i, 0 < qSeq i n) ∧ (∀ i, 0 < rSeq i n ∧ rSeq i n < 1) :=
    ht_top.and (ht_bot.and (hq_pos.and hr_range))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hup, hlo, hqn, hrn⟩ := hN n hn
  have hM : thresholdSum qSeq rSeq n (thresholdReal qSeq rSeq n) = 1 :=
    thresholdReal_spec hqn hrn
  have hanti := thresholdSum_strictAnti hqn hrn
  have hM_lt : thresholdReal qSeq rSeq n < leadingExpC α rLim * Real.log (n : ℝ) + c + ε := by
    by_contra! hge
    have := hanti.antitone hge
    linarith
  have hM_gt : leadingExpC α rLim * Real.log (n : ℝ) + c - ε < thresholdReal qSeq rSeq n := by
    by_contra! hle
    have := hanti.antitone hle
    linarith
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor <;> linarith

/-- Eventual integer threshold identity $N(n) = \lfloor M(n) \rfloor + 1$ as $n \to \infty$. -/
theorem eventually_thresholdNat_eq_floor_add_one {ι : Type*} [Fintype ι] [Nonempty ι]
    {cCoeff rLim α : ι → ℝ} {qSeq rSeq : ι → ℕ → ℝ} (hc : ∀ i, 0 < cCoeff i)
    (hr : ∀ i, 0 < rLim i ∧ rLim i < 1) (hα : ∃ i, 0 < α i)
    (hq_pos : ∀ᶠ n in atTop, ∀ i, 0 < qSeq i n)
    (hr_range : ∀ᶠ n in atTop, ∀ i, 0 < rSeq i n ∧ rSeq i n < 1)
    (hq_asymp : ∀ i, Tendsto (fun n : ℕ ↦ qSeq i n / (cCoeff i * (n : ℝ) ^ (α i))) atTop (nhds 1))
    (hr_asymp : ∀ i, (fun n : ℕ ↦ rSeq i n - rLim i) =o[atTop] (fun n : ℕ ↦ 1 / Real.log (n : ℝ))) :
    ∀ᶠ n in atTop, thresholdNat qSeq rSeq n = Nat.floor (thresholdReal qSeq rSeq n) + 1 := by
  have hsub := tendsto_thresholdReal_sub hc hr hα hq_pos hr_range hq_asymp hr_asymp
  have hC := leadingExpC_pos hr hα
  have hmain : Tendsto (fun n : ℕ ↦
      leadingExpC α rLim * Real.log (n : ℝ) + limitConst cCoeff rLim α) atTop atTop :=
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hC).atTop_add
      tendsto_const_nhds
  have hM_top : Tendsto (fun n : ℕ ↦ thresholdReal qSeq rSeq n) atTop atTop :=
    (hmain.atTop_add hsub).congr fun n ↦ by ring
  filter_upwards [hq_pos, hr_range, hM_top.eventually_ge_atTop 0] with n hqn hrn hM0
  exact thresholdNat_eq_floor_add_one hqn hrn hM0

/-- Base-2 logarithm form of the asymptotic threshold expansion, rewriting
`leadingExpC α rLim * Real.log n` in terms of `Real.logb 2`. -/
theorem tendsto_thresholdReal_sub_logb2 {ι : Type*} [Fintype ι] [Nonempty ι]
    {cCoeff rLim α : ι → ℝ} {qSeq rSeq : ι → ℕ → ℝ} (hc : ∀ i, 0 < cCoeff i)
    (hr : ∀ i, 0 < rLim i ∧ rLim i < 1) (hα : ∃ i, 0 < α i)
    (hq_pos : ∀ᶠ n in atTop, ∀ i, 0 < qSeq i n)
    (hr_range : ∀ᶠ n in atTop, ∀ i, 0 < rSeq i n ∧ rSeq i n < 1)
    (hq_asymp : ∀ i, Tendsto (fun n : ℕ ↦ qSeq i n / (cCoeff i * (n : ℝ) ^ (α i))) atTop (nhds 1))
    (hr_asymp : ∀ i, (fun n : ℕ ↦ rSeq i n - rLim i) =o[atTop] (fun n : ℕ ↦ 1 / Real.log (n : ℝ))) :
    Tendsto (fun n : ℕ ↦ thresholdReal qSeq rSeq n -
        ((Finset.univ.sup' Finset.univ_nonempty fun i ↦ α i / (- Real.logb 2 (rLim i))) *
          Real.logb 2 (n : ℝ) + limitConst cCoeff rLim α))
      atTop (nhds 0) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC_eq : (Finset.univ.sup' Finset.univ_nonempty fun i ↦ α i / (- Real.logb 2 (rLim i))) =
      leadingExpC α rLim * Real.log 2 := by
    rw [leadingExpC_def,
      Finset.sup'_mul₀ hlog2_pos.le (fun i ↦ α i / (- Real.log (rLim i))) Finset.univ
        Finset.univ_nonempty]
    congr 1; ext i
    rw [Real.logb]
    have hlog_ne : Real.log (rLim i) ≠ 0 := (Real.log_neg (hr i).1 (hr i).2).ne
    field_simp [hlog2_pos.ne', hlog_ne]
  have heq : (fun n : ℕ ↦ thresholdReal qSeq rSeq n -
      ((Finset.univ.sup' Finset.univ_nonempty fun i ↦ α i / (- Real.logb 2 (rLim i))) *
        Real.logb 2 (n : ℝ) + limitConst cCoeff rLim α)) =
      (fun n : ℕ ↦ thresholdReal qSeq rSeq n -
        (leadingExpC α rLim * Real.log (n : ℝ) + limitConst cCoeff rLim α)) := by
    ext n
    rw [hC_eq, Real.logb]
    field_simp [hlog2_pos.ne']
  rw [heq]
  exact tendsto_thresholdReal_sub hc hr hα hq_pos hr_range hq_asymp hr_asymp

/-- Singleton-maximizer evaluation of the base-2 leading exponent
$\max_i \alpha_i / (-\log_2 r_i)$. -/
lemma sup'_div_neg_logb2_eq_of_maximizerSet_singleton {ι : Type*} [Fintype ι] [Nonempty ι]
    {α rLim : ι → ℝ} {j₀ : ι} (hr : ∀ i, 0 < rLim i ∧ rLim i < 1)
    (hJ : maximizerSet α rLim = {j₀}) :
    (Finset.univ.sup' Finset.univ_nonempty fun i ↦ α i / (- Real.logb 2 (rLim i))) =
      α j₀ / (- Real.logb 2 (rLim j₀)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [show (Finset.univ.sup' Finset.univ_nonempty fun i ↦ α i / (- Real.logb 2 (rLim i))) =
      leadingExpC α rLim * Real.log 2 by
    rw [leadingExpC_def,
      Finset.sup'_mul₀ hlog2_pos.le (fun i ↦ α i / (- Real.log (rLim i))) Finset.univ
        Finset.univ_nonempty]
    congr 1; ext i
    rw [Real.logb]
    have hlog_ne : Real.log (rLim i) ≠ 0 := (Real.log_neg (hr i).1 (hr i).2).ne
    field_simp [hlog2_pos.ne', hlog_ne]]
  rw [leadingExpC_eq_of_maximizerSet_singleton hJ, Real.logb]
  have hlog_ne : Real.log (rLim j₀) ≠ 0 := (Real.log_neg (hr j₀).1 (hr j₀).2).ne
  field_simp [hlog2_pos.ne', hlog_ne]

end Papers.arxiv_2101_06130
