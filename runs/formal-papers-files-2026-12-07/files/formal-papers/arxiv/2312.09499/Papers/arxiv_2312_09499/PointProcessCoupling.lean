module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaoyu Li, Zhongquan Tan, "The limit
   theorems on extreme order statistics and partial sums of i.i.d. random variables",
   arXiv:2312.09499v1, https://arxiv.org/abs/2312.09499v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09499.Defs
public import Papers.arxiv_2312_09499.WeakCoupling
public import Papers.arxiv_2312_09499.IntervalMaximaCoupling

import PaperLib.Probability.RandomMeasure.VagueConvergence
import TauCeti.Probability.Cdf

/-!
# Point-Process Convergence Criterion and Coupled Exceedance Process (Lemma 2.9)

General interval-avoidance Poisson weak convergence criterion on `(0, 1]` and weak convergence of
the coupled exceedance point process `N_n^Z` (Lemma 2.9) from Li and Tan (`arXiv:2312.09499`).

## Main declarations

- `Papers.«arxiv-2312.09499».tendsto_poissonIntervalLaw_of_interval_avoidance`: weak convergence of
  simple point processes on `(0, 1]` from interval means and joint avoidance probabilities.
- `Papers.«arxiv-2312.09499».lemma_2_9_coupled_exceedance_process`: Lemma 2.9 (`\label{eq2.9.1}`).

## Source correspondence

- `main.tex` (`arXiv:2312.09499`, Section 2):
  - Lemma 2.9 (`\label{eq2.9.1}`, lines 302–315): `lemma_2_9_coupled_exceedance_process`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set Topology TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2312_09499

private lemma finset_prod_le_one {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (hg0 : ∀ i ∈ s, 0 ≤ g i) (hg1 : ∀ i ∈ s, g i ≤ 1) : ∏ i ∈ s, g i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (mul_le_mul (hg1 a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hg0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hg1 i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hg0 i (Finset.mem_insert_of_mem hi))
      zero_le_one).trans_eq (one_mul _)

private lemma integrable_and_integral_finset_sum {Ω α : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (s : Finset α) (g : α → Ω → ℝ)
    (hg : ∀ a ∈ s, Integrable (g a) P) :
    Integrable (fun ω ↦ ∑ a ∈ s, g a ω) P ∧
      ∫ ω, (∑ a ∈ s, g a ω) ∂P = ∑ a ∈ s, ∫ ω, g a ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_int : Integrable (g a) P := hg a (Finset.mem_insert_self a s)
    obtain ⟨hs_int, hs_eq⟩ := ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)
    simp only [Finset.sum_insert ha]
    exact ⟨ha_int.add hs_int, (integral_add ha_int hs_int).trans (congrArg _ hs_eq)⟩

/-! ### 5. Simple Point-Process Weak Convergence and Coupled Exceedances (Lemma 2.9) -/

/-- General convergence criterion for simple point processes on `(0, 1]` to a homogeneous Poisson
point process `poissonIntervalLaw lam` (`0 ≤ lam`): if `ξ_n` is supported on `(0, 1]`, takes
`ℕ`-valued counts on subintervals `(u, v] ⊆ (0, 1]`, has `E[ξ_n(u, v]] → (v - u) * lam`, and
satisfies `P(∀ r, ξ_n(a_r, b_r] = 0) → exp(-∑ r, (b_r - a_r) * lam)` for disjoint ordered
intervals `(a_r, b_r] ⊆ (0, 1]`, then `Law(ξ_n) → poissonIntervalLaw lam` weakly. -/
theorem tendsto_poissonIntervalLaw_of_interval_avoidance
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ξ : (n : ℕ) → Ω n → LocallyFiniteMeasure ℝ}
    (hξ : ∀ n : ℕ, Measurable (ξ n))
    (h_supp : ∀ (n : ℕ) (ω : Ω n), ((ξ n ω : Measure ℝ) (Set.Ioc (0 : ℝ) 1)ᶜ) = 0)
    (h_nat : ∀ (n : ℕ) (ω : Ω n) {u v : ℝ}, 0 ≤ u → u < v → v ≤ 1 →
      ∃ m : ℕ, (ξ n ω : Measure ℝ) (Set.Ioc u v) = (m : ℝ≥0∞))
    (h_int : ∀ (n : ℕ) {u v : ℝ}, 0 ≤ u → u < v → v ≤ 1 →
      Integrable (fun ω ↦ ((ξ n ω : Measure ℝ) (Set.Ioc u v)).toReal) (P n))
    {lam : ℝ} (hlam : 0 ≤ lam)
    (h_exp : ∀ {u v : ℝ}, 0 ≤ u → u < v → v ≤ 1 →
      Tendsto (fun n : ℕ ↦ ∫ ω, ((ξ n ω : Measure ℝ) (Set.Ioc u v)).toReal ∂(P n))
        atTop (𝓝 ((v - u) * lam)))
    (h_avoid : ∀ {k : ℕ} (_ : 1 ≤ k) {a_int b_int : Fin k → ℝ},
      0 ≤ a_int ⟨0, by omega⟩ → (∀ r : Fin k, a_int r < b_int r) →
      (∀ (r : Fin k) (hr : r.1 + 1 < k), b_int r ≤ a_int ⟨r.1 + 1, hr⟩) →
      b_int ⟨k - 1, by omega⟩ ≤ 1 →
      Tendsto (fun n : ℕ ↦
        (P n).real {ω | ∀ r : Fin k, (ξ n ω : Measure ℝ) (Set.Ioc (a_int r) (b_int r)) = 0})
        atTop (𝓝 (Real.exp (-∑ r : Fin k, (b_int r - a_int r) * lam)))) :
    Tendsto (fun n : ℕ ↦ ProbabilityMeasure.map ⟨P n, inferInstance⟩ (ξ n))
      atTop (𝓝 (poissonIntervalLaw lam)) := by
  classical
  have hid_map : ProbabilityMeasure.map
      ⟨(poissonIntervalLaw lam : Measure (LocallyFiniteMeasure ℝ)), inferInstance⟩ id =
      poissonIntervalLaw lam :=
    ProbabilityMeasure.toMeasure_injective Measure.map_id
  rw [← hid_map]
  refine (ProbabilityTheory.tendsto_probabilityMeasure_map_iff_forall_laplace_compactlySupported
    hξ measurable_id).mpr fun f hf ↦ ?_
  dsimp only [id_eq]
  rw [poissonIntervalLaw_def,
    MeasureTheory.Measure.integral_exp_neg_poissonLocallyFiniteLaw (poissonIntervalMeasure lam) hf,
    Metric.tendsto_nhds]
  intro ε hε
  let B : ℝ := lam + 1
  have hB_pos : 0 < B := by dsimp only [B]; linarith
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous f.continuous.continuousOn)
    (ε / (6 * B)) (by positivity)
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (max η⁻¹ (12 * B ^ 2 / ε))
  let M : ℕ := max M₀ 1
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hM_inv : 1 / (M : ℝ) < η := by
    rw [one_div, inv_lt_comm₀ hM_pos hη_pos]
    exact (lt_of_le_of_lt (le_max_left _ _) hM₀).trans_le (Nat.cast_le.mpr (le_max_left M₀ 1))
  have hM_sq : B ^ 2 / (M : ℝ) < ε / 12 := by
    have h1 : 12 * B ^ 2 / ε < (M : ℝ) :=
      (lt_of_le_of_lt (le_max_right _ _) hM₀).trans_le (Nat.cast_le.mpr (le_max_left M₀ 1))
    rw [div_lt_iff₀ hM_pos, div_mul_eq_mul_div, lt_div_iff₀ (by positivity : (0 : ℝ) < 12)]
    rw [div_lt_iff₀ hε] at h1; linarith
  let I : Fin M → Set ℝ := fun r ↦ Set.Ioc ((r.1 : ℝ) / (M : ℝ)) (((r.1 : ℝ) + 1) / (M : ℝ))
  let c : Fin M → ℝ := fun r ↦ f (((r.1 : ℝ) + 1) / (M : ℝ))
  let q : Fin M → ℝ := fun r ↦ 1 - Real.exp (-c r)
  have hr0 : ∀ r : Fin M, 0 ≤ (r.1 : ℝ) / (M : ℝ) := fun _ ↦
    div_nonneg (Nat.cast_nonneg _) hM_pos.le
  have hr_lt : ∀ r : Fin M, (r.1 : ℝ) / (M : ℝ) < ((r.1 : ℝ) + 1) / (M : ℝ) := fun r ↦
    div_lt_div_of_pos_right (by linarith) hM_pos
  have hr1 : ∀ r : Fin M, ((r.1 : ℝ) + 1) / (M : ℝ) ≤ 1 := fun r ↦
    (div_le_one hM_pos).mpr (by exact_mod_cast (by omega : r.1 + 1 ≤ M))
  have hI_disj : ∀ ⦃r₁ r₂ : Fin M⦄, r₁ ≠ r₂ → Disjoint (I r₁) (I r₂) := fun r₁ r₂ hne ↦ by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle : ((r₁.1 + 1 : ℕ) : ℝ) ≤ (r₂.1 : ℝ) := Nat.cast_le.mpr (by omega)
      push_cast at hle
      exact Set.Ioc_disjoint_Ioc_of_le (div_le_div_of_nonneg_right hle hM_pos.le)
    · have hle : ((r₂.1 + 1 : ℕ) : ℝ) ≤ (r₁.1 : ℝ) := Nat.cast_le.mpr (by omega)
      push_cast at hle
      exact (Set.Ioc_disjoint_Ioc_of_le (div_le_div_of_nonneg_right hle hM_pos.le)).symm
  have hI_union : (⋃ r : Fin M, I r) = Set.Ioc (0 : ℝ) 1 := by
    ext x; simp only [Set.mem_iUnion, Set.mem_Ioc, I]; constructor
    · rintro ⟨r, hx1, hx2⟩; exact ⟨(hr0 r).trans_lt hx1, hx2.trans (hr1 r)⟩
    · rintro ⟨hx0, hx1⟩
      have hceil1 : 1 ≤ ⌈(M : ℝ) * x⌉₊ := Nat.ceil_pos.mpr (mul_pos hM_pos hx0)
      have hceil_le : ⌈(M : ℝ) * x⌉₊ ≤ M :=
        Nat.ceil_le.mpr (mul_le_of_le_one_right hM_pos.le hx1)
      refine ⟨⟨⌈(M : ℝ) * x⌉₊ - 1, by omega⟩, ?_, ?_⟩
      · change ((⌈(M : ℝ) * x⌉₊ - 1 : ℕ) : ℝ) / (M : ℝ) < x
        rw [Nat.cast_sub hceil1, Nat.cast_one, div_lt_iff₀ hM_pos, sub_lt_iff_lt_add]
        have hlt := Nat.ceil_lt_add_one (mul_pos hM_pos hx0).le
        linarith [show x * (M : ℝ) = (M : ℝ) * x by ring]
      · change x ≤ (((⌈(M : ℝ) * x⌉₊ - 1 : ℕ) : ℝ) + 1) / (M : ℝ)
        rw [Nat.cast_sub hceil1, Nat.cast_one, sub_add_cancel, le_div_iff₀ hM_pos, mul_comm]
        exact Nat.le_ceil _
  have hf_grid : ∀ (r : Fin M) {z : ℝ}, z ∈ I r → |f z - c r| ≤ ε / (6 * B) := fun r {z} hz ↦ by
    have hz_icc : z ∈ Set.Icc (0 : ℝ) 1 := ⟨(hr0 r).trans hz.1.le, hz.2.trans (hr1 r)⟩
    have ht_icc : (((r.1 : ℝ) + 1) / (M : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(hr0 r).trans (hr_lt r).le, hr1 r⟩
    have hdist : dist z (((r.1 : ℝ) + 1) / (M : ℝ)) < η := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hz.2), neg_sub]
      have hlen : ((r.1 : ℝ) + 1) / (M : ℝ) - (r.1 : ℝ) / (M : ℝ) = 1 / (M : ℝ) := by ring
      linarith [hz.1, hM_inv]
    exact (hη z hz_icc _ ht_icc hdist).le
  have hq_mem : ∀ r : Fin M, 0 ≤ q r ∧ q r ≤ 1 := fun r ↦
    ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf _))),
      sub_le_self 1 (Real.exp_pos _).le⟩
  have hexp_lip : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
    have h1 : ∀ {d : ℝ}, 0 ≤ d → 1 - Real.exp (-d) ≤ d := fun {d} _ ↦ by
      linarith [Real.add_one_le_exp (-d)]
    intro a b ha hb; rcases le_total a b with hab | hba
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hab))),
        abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
      calc Real.exp (-a) - Real.exp (-b)
          = Real.exp (-a) * (1 - Real.exp (-(b - a))) := by
            rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
        _ ≤ 1 * (b - a) := mul_le_mul (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha))
            (h1 (sub_nonneg.mpr hab)) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
            zero_le_one
        _ = b - a := one_mul _
    · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (neg_le_neg hba))), neg_sub,
        abs_of_nonneg (sub_nonneg.mpr hba)]
      calc Real.exp (-b) - Real.exp (-a)
          = Real.exp (-b) * (1 - Real.exp (-(a - b))) := by
            rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
        _ ≤ 1 * (a - b) := mul_le_mul (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb))
            (h1 (sub_nonneg.mpr hba)) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
            zero_le_one
        _ = a - b := one_mul _
  have hexp_quad : ∀ {u : ℝ}, 0 ≤ u → u - (1 - Real.exp (-u)) ≤ u ^ 2 := fun {u} hu ↦ by
    have hinv : Real.exp (-u) ≤ (1 + u)⁻¹ := by
      rw [Real.exp_neg]; exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp u])
    have hrat : (1 + u)⁻¹ ≤ 1 - u + u ^ 2 := by
      rw [← mul_le_mul_iff_right₀ (by linarith : 0 < 1 + u), mul_inv_cancel₀ (by linarith)]
      nlinarith [pow_nonneg hu 3]
    linarith
  have hprod_diff : ∀ (s : Finset (Fin M)) (u v : Fin M → ℝ),
      (∀ r ∈ s, 0 ≤ u r ∧ u r ≤ 1) → (∀ r ∈ s, 0 ≤ v r ∧ v r ≤ 1) →
      |(∏ r ∈ s, u r) - (∏ r ∈ s, v r)| ≤ ∑ r ∈ s, |u r - v r| := by
    intro s u v hu hv
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
      have hpu0 : 0 ≤ ∏ r ∈ s, u r :=
        Finset.prod_nonneg fun r hr ↦ (hu r (Finset.mem_insert_of_mem hr)).1
      have hpu1 : ∏ r ∈ s, u r ≤ 1 :=
        finset_prod_le_one s u (fun r hr ↦ (hu r (Finset.mem_insert_of_mem hr)).1)
          (fun r hr ↦ (hu r (Finset.mem_insert_of_mem hr)).2)
      have hva0 : 0 ≤ v a := (hv a (Finset.mem_insert_self a s)).1
      have hva1 : v a ≤ 1 := (hv a (Finset.mem_insert_self a s)).2
      calc |u a * (∏ r ∈ s, u r) - v a * (∏ r ∈ s, v r)|
          = |(u a - v a) * (∏ r ∈ s, u r) + v a * ((∏ r ∈ s, u r) - (∏ r ∈ s, v r))| := by ring_nf
        _ ≤ |(u a - v a) * (∏ r ∈ s, u r)| + |v a * ((∏ r ∈ s, u r) - (∏ r ∈ s, v r))| :=
            abs_add_le _ _
        _ = |u a - v a| * (∏ r ∈ s, u r) + v a * |(∏ r ∈ s, u r) - (∏ r ∈ s, v r)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hpu0, abs_of_nonneg hva0]
        _ ≤ |u a - v a| * 1 + 1 * (∑ r ∈ s, |u r - v r|) :=
            add_le_add (mul_le_mul_of_nonneg_left hpu1 (abs_nonneg _))
              (mul_le_mul hva1 (ih (fun r hr ↦ hu r (Finset.mem_insert_of_mem hr))
                (fun r hr ↦ hv r (Finset.mem_insert_of_mem hr))) (abs_nonneg _) zero_le_one)
        _ = |u a - v a| + ∑ r ∈ s, |u r - v r| := by ring
  have hbern_pow : ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 → ∀ m : ℕ,
      0 ≤ (1 - p * (if m = 0 then (0 : ℝ) else 1)) - (1 - p) ^ m ∧
        (1 - p * (if m = 0 then (0 : ℝ) else 1)) - (1 - p) ^ m ≤
          (m : ℝ) - (if m = 0 then (0 : ℝ) else 1) := by
    intro p hp0 hp1 m
    cases m with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, mul_one, Nat.cast_succ]
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ]
        have hpow0 : 0 ≤ (1 - p) ^ (k + 1) := pow_nonneg (by linarith) _
        have hpow1 : (1 - p) ^ (k + 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        push_cast at ih ⊢; constructor <;> nlinarith [ih.1, ih.2]
  have hξ_fin : ∀ (n : ℕ) (ω : Ω n), IsFiniteMeasure (ξ n ω : Measure ℝ) := fun n ω ↦ ⟨by
    rw [← measure_add_measure_compl measurableSet_Ioc, h_supp n ω, add_zero]
    exact (measure_mono Set.Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top⟩
  let m : (n : ℕ) → Ω n → Fin M → ℕ := fun n ω r ↦
    Classical.choose (h_nat n ω (hr0 r) (hr_lt r) (hr1 r))
  have hm_spec : ∀ (n : ℕ) (ω : Ω n) (r : Fin M),
      ((ξ n ω : Measure ℝ) (I r)) = (m n ω r : ℝ≥0∞) := fun n ω r ↦
    Classical.choose_spec (h_nat n ω (hr0 r) (hr_lt r) (hr1 r))
  have hm_real : ∀ (n : ℕ) (ω : Ω n) (r : Fin M),
      ((ξ n ω : Measure ℝ) (I r)).toReal = (m n ω r : ℝ) := fun n ω r ↦ by
    rw [hm_spec n ω r, ENNReal.toReal_natCast]
  have hm_sum : ∀ (n : ℕ) (ω : Ω n),
      ∑ r : Fin M, (m n ω r : ℝ) = ((ξ n ω : Measure ℝ) (Set.Ioc (0 : ℝ) 1)).toReal := fun n ω ↦ by
    let _ := hξ_fin n ω
    have hI_union' : (⋃ r ∈ (Finset.univ : Finset (Fin M)), I r) = Set.Ioc (0 : ℝ) 1 := by
      simpa using hI_union
    simp_rw [← hm_real n ω, ← Measure.real_def]
    rw [← measureReal_biUnion_finset (fun _ _ _ _ hne ↦ hI_disj hne)
      (fun _ _ ↦ measurableSet_Ioc),
      hI_union']
  let u_grid : ℝ := (1 / (M : ℝ)) * lam
  have hu_nn : 0 ≤ u_grid := mul_nonneg (by positivity) hlam
  let B_inf : ℝ := ∏ r : Fin M, (1 - q r * (1 - Real.exp (-u_grid)))
  let C_inf : ℝ := ∏ r : Fin M, Real.exp (-q r * u_grid)
  let L_inf : ℝ := Real.exp (- ∫ x, (1 - Real.exp (-f x)) ∂(poissonIntervalMeasure lam))
  have hBC_inf : |B_inf - C_inf| ≤ ε / 6 := by
    refine (hprod_diff Finset.univ _ _ (fun r _ ↦ ?_) (fun r _ ↦ ?_)).trans ?_
    · have h1 : 0 ≤ 1 - Real.exp (-u_grid) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu_nn))
      have h2 : 1 - Real.exp (-u_grid) ≤ 1 := sub_le_self 1 (Real.exp_pos _).le
      exact ⟨by nlinarith [(hq_mem r).1, (hq_mem r).2], by nlinarith [(hq_mem r).1, h1]⟩
    · exact ⟨(Real.exp_pos _).le,
        Real.exp_le_one_iff.mpr (by nlinarith [(hq_mem r).1, hu_nn])⟩
    · have hterm_bd : ∀ r : Fin M,
          |(1 - q r * (1 - Real.exp (-u_grid))) - Real.exp (-q r * u_grid)| ≤ 2 * u_grid ^ 2 := by
        intro r
        have h1 := hexp_quad hu_nn
        have h2 := hexp_quad (mul_nonneg (hq_mem r).1 hu_nn)
        have hq0 := (hq_mem r).1; have hq1 := (hq_mem r).2
        have h1' : q r * (u_grid - (1 - Real.exp (-u_grid))) ≤ u_grid ^ 2 :=
          (mul_le_mul_of_nonneg_left h1 hq0).trans
            ((mul_le_mul_of_nonneg_right hq1 (sq_nonneg u_grid)).trans_eq (one_mul _))
        have h2' : (q r * u_grid) ^ 2 ≤ u_grid ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hq0 hu_nn) (mul_le_of_le_one_left hu_nn hq1) 2
        have h1_nn : 0 ≤ q r * (u_grid - (1 - Real.exp (-u_grid))) := by
          refine mul_nonneg hq0 ?_
          have he := Real.add_one_le_exp (-u_grid); linarith
        have h2_nn : 0 ≤ q r * u_grid - (1 - Real.exp (-(q r * u_grid))) := by
          have he := Real.add_one_le_exp (-(q r * u_grid)); linarith
        have hneg : -q r * u_grid = -(q r * u_grid) := by ring
        rw [hneg, abs_le]; constructor <;> linarith
      refine (calc (∑ r : Fin M, |(1 - q r * (1 - Real.exp (-u_grid))) - Real.exp (-q r * u_grid)|)
          ≤ ∑ _ : Fin M, (2 * u_grid ^ 2) := Finset.sum_le_sum fun r _ ↦ hterm_bd r
        _ = 2 * ((lam ^ 2) / (M : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            dsimp only [u_grid]; field_simp [hM_pos.ne']
        _ ≤ 2 * (B ^ 2 / (M : ℝ)) := by
            gcongr; dsimp only [B]; nlinarith
        _ < ε / 6 := by linarith).le
  have hCL_inf : |C_inf - L_inf| ≤ ε / 6 := by
    let Λ := poissonIntervalMeasure lam
    have hΛ_Ioc : Λ (Set.Ioc (0 : ℝ) 1)ᶜ = 0 := by
      dsimp only [Λ]
      rw [poissonIntervalMeasure_def, smul_apply, Measure.restrict_apply measurableSet_Ioc.compl,
        Set.compl_inter_self, measure_empty, smul_zero]
    have hΛ_r : ∀ r : Fin M, Λ.real (I r) = u_grid := fun r ↦ by
      dsimp only [Λ]
      rw [Measure.real_def, poissonIntervalMeasure_def, smul_apply,
        Measure.restrict_apply measurableSet_Ioc,
        Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc (hr0 r) (hr1 r)), Real.volume_Ioc,
        smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hlam,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (hr_lt r).le)]
      have hlen : ((r.1 : ℝ) + 1) / (M : ℝ) - (r.1 : ℝ) / (M : ℝ) = 1 / (M : ℝ) := by ring
      rw [hlen]; dsimp only [u_grid]; ring
    have hC_eq : C_inf = Real.exp (- ∑ r : Fin M, q r * Λ.real (I r)) := by
      dsimp only [C_inf]; rw [← Real.exp_sum]; congr 1; simp_rw [← Finset.sum_neg_distrib, hΛ_r]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    let g : ℝ → ℝ := fun x ↦ 1 - Real.exp (-f x)
    have hg_int : Integrable g Λ := (by fun_prop : Continuous g).integrable_of_hasCompactSupport
      (f.hasCompactSupport.comp_left (g := fun t : ℝ ↦ 1 - Real.exp (-t)) (by simp))
    have hg_nn : ∀ x, 0 ≤ g x := fun x ↦
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf x)))
    have hint_g : ∫ x, g x ∂Λ = ∑ r : Fin M, ∫ x in I r, g x ∂Λ := by
      have hI_union' : (⋃ r ∈ (Finset.univ : Finset (Fin M)), I r) = Set.Ioc (0 : ℝ) 1 := by
        simpa using hI_union
      rw [← integral_add_compl measurableSet_Ioc hg_int,
        setIntegral_measure_zero g hΛ_Ioc, add_zero, ← hI_union',
        integral_biUnion_finset Finset.univ
          (fun _ _ ↦ measurableSet_Ioc) (fun r₁ _ r₂ _ hne ↦ hI_disj hne)
          (fun _ _ ↦ hg_int.integrableOn)]
    have hdiff_sum : |(∑ r : Fin M, q r * Λ.real (I r)) - ∫ x, g x ∂Λ| ≤ ε / 6 := by
      rw [hint_g, ← Finset.sum_sub_distrib]
      calc |∑ r : Fin M, (q r * Λ.real (I r) - ∫ x in I r, g x ∂Λ)|
          ≤ ∑ r : Fin M, |q r * Λ.real (I r) - ∫ x in I r, g x ∂Λ| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r : Fin M, (ε / (6 * B)) * Λ.real (I r) := Finset.sum_le_sum fun r _ ↦ by
            have hconst : q r * Λ.real (I r) = ∫ _ in I r, q r ∂Λ := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
            rw [hconst, ← integral_sub (integrableOn_const (hs := measure_ne_top Λ _))
              hg_int.integrableOn]
            refine (norm_integral_le_integral_norm _).trans
              ((setIntegral_mono_on
                ((integrableOn_const (hs := measure_ne_top Λ _)).sub hg_int.integrableOn).norm
                (integrableOn_const (C := ε / (6 * B)) (hs := measure_ne_top Λ _))
                measurableSet_Ioc fun z hz ↦ by
                  rw [Real.norm_eq_abs]; dsimp only [Pi.sub_apply, q, g]
                  have hsub : (1 - Real.exp (-c r)) - (1 - Real.exp (-f z)) =
                      Real.exp (-f z) - Real.exp (-c r) := by ring
                  rw [hsub]; exact (hexp_lip (hf z) (hf _)).trans (hf_grid r hz)).trans_eq
                (by rw [setIntegral_const, smul_eq_mul, mul_comm]))
        _ = (ε / (6 * B)) * lam := by
            rw [← Finset.mul_sum]; simp_rw [hΛ_r]; rw [Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]; dsimp only [u_grid]; field_simp [hM_pos.ne']
        _ ≤ ε / 6 := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
            dsimp only [B]; nlinarith
    rw [hC_eq]; dsimp only [L_inf]
    change |Real.exp (- ∑ r : Fin M, q r * Λ.real (I r)) - Real.exp (- ∫ x, g x ∂Λ)| ≤ ε / 6
    refine (hexp_lip (Finset.sum_nonneg fun r _ ↦ mul_nonneg (hq_mem r).1 measureReal_nonneg)
      (integral_nonneg hg_nn)).trans ?_
    exact hdiff_sum
  have h1_ev : ∀ᶠ n : ℕ in atTop,
      |(∫ ω, Real.exp (- ∫ x, f x ∂(ξ n ω : Measure ℝ)) ∂(P n)) -
        ∫ ω, (∏ r : Fin M, (1 - q r) ^ (m n ω r)) ∂(P n)| ≤ ε / 6 := by
    filter_upwards [(h_exp le_rfl zero_lt_one le_rfl).eventually
      (Iio_mem_nhds (by dsimp only [B]; linarith : (1 - 0) * lam < B))] with n hnB
    have hpt : ∀ ω : Ω n,
        |Real.exp (- ∫ x, f x ∂(ξ n ω : Measure ℝ)) - ∏ r : Fin M, (1 - q r) ^ (m n ω r)| ≤
          (ε / (6 * B)) * ((ξ n ω : Measure ℝ) (Set.Ioc (0 : ℝ) 1)).toReal := fun ω ↦ by
      let ν := (ξ n ω : Measure ℝ)
      let _ := hξ_fin n ω
      have hf_int : Integrable f ν :=
        f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
      have hprod_exp : (∏ r : Fin M, (1 - q r) ^ (m n ω r)) =
          Real.exp (- ∑ r : Fin M, c r * ν.real (I r)) := by
        have h1 : ∀ r : Fin M,
            (1 - q r) ^ (m n ω r) = Real.exp (-(c r * ν.real (I r))) := fun r ↦ by
          dsimp only [q]; rw [sub_sub_cancel, ← Real.exp_nat_mul, Measure.real_def, hm_real n ω r]
          ring_nf
        simp_rw [h1, ← Real.exp_sum, Finset.sum_neg_distrib]
      have hint_f : ∫ x, f x ∂ν = ∑ r : Fin M, ∫ x in I r, f x ∂ν := by
        have hI_union' : (⋃ r ∈ (Finset.univ : Finset (Fin M)), I r) = Set.Ioc (0 : ℝ) 1 := by
          simpa using hI_union
        rw [← integral_add_compl measurableSet_Ioc hf_int,
          setIntegral_measure_zero f (h_supp n ω), add_zero, ← hI_union',
          integral_biUnion_finset Finset.univ
            (fun _ _ ↦ measurableSet_Ioc) (fun r₁ _ r₂ _ hne ↦ hI_disj hne)
            (fun _ _ ↦ hf_int.integrableOn)]
      rw [hprod_exp]
      refine (hexp_lip (integral_nonneg hf)
        (Finset.sum_nonneg fun r _ ↦ mul_nonneg (hf _) measureReal_nonneg)).trans ?_
      rw [hint_f, ← Finset.sum_sub_distrib]
      calc |∑ r : Fin M, ((∫ x in I r, f x ∂ν) - c r * ν.real (I r))|
          ≤ ∑ r : Fin M, |(∫ x in I r, f x ∂ν) - c r * ν.real (I r)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r : Fin M, (ε / (6 * B)) * ν.real (I r) := Finset.sum_le_sum fun r _ ↦ by
            have hconst : c r * ν.real (I r) = ∫ _ in I r, c r ∂ν := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
            rw [hconst, ← integral_sub hf_int.integrableOn
              (integrableOn_const (hs := measure_ne_top ν _))]
            refine (norm_integral_le_integral_norm _).trans
              ((setIntegral_mono_on
                (hf_int.integrableOn.sub (integrableOn_const (hs := measure_ne_top ν _))).norm
                (integrableOn_const (C := ε / (6 * B)) (hs := measure_ne_top ν _))
                measurableSet_Ioc
                fun z hz ↦ by rw [Real.norm_eq_abs]; exact hf_grid r hz).trans_eq
                (by rw [setIntegral_const, smul_eq_mul, mul_comm]))
        _ = (ε / (6 * B)) * ((ξ n ω : Measure ℝ) (Set.Ioc (0 : ℝ) 1)).toReal := by
            dsimp only [ν]; rw [← Finset.mul_sum]
            simp_rw [Measure.real_def, hm_real n ω]; rw [hm_sum n ω]
    have h_pow_meas : ∀ (n : ℕ) (r : Fin M), Measurable (fun ω : Ω n ↦ (1 - q r) ^ (m n ω r)) := by
      intro n r
      have heq : (fun ω : Ω n ↦ (1 - q r) ^ (m n ω r)) =
          fun ω ↦ Real.exp (-c r * ((ξ n ω : Measure ℝ) (I r)).toReal) := by
        ext ω; dsimp only [q]
        rw [sub_sub_cancel, ← Real.exp_nat_mul, hm_real n ω]; ring_nf
      rw [heq]
      exact Real.continuous_exp.measurable.comp (measurable_const.mul
        ((Measure.measurable_coe measurableSet_Ioc).comp
          (LocallyFiniteMeasure.measurable_toMeasure.comp (hξ n))).ennreal_toReal)
    have h_int_a : ∀ n : ℕ, Integrable (fun ω ↦ ∏ r : Fin M, (1 - q r) ^ (m n ω r)) (P n) :=
      fun n ↦ Integrable.of_bound
        (Finset.measurable_fun_prod Finset.univ fun r _ ↦ h_pow_meas n r).aestronglyMeasurable
        1 (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun r _ ↦
            pow_nonneg (sub_nonneg.mpr (hq_mem r).2) _)]
          exact finset_prod_le_one Finset.univ (fun r ↦ (1 - q r) ^ (m n ω r))
            (fun r _ ↦ pow_nonneg (sub_nonneg.mpr (hq_mem r).2) _)
            (fun r _ ↦ pow_le_one₀ (sub_nonneg.mpr (hq_mem r).2) (sub_le_self 1 (hq_mem r).1)))
    have h_int1 : Integrable (fun ω ↦ Real.exp (- ∫ x, f x ∂(ξ n ω : Measure ℝ))) (P n) :=
      Integrable.of_bound
        ((LocallyFiniteMeasure.continuous_exp_neg_integral f).measurable.comp
          (hξ n)).aestronglyMeasurable
        1 (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg hf)))
    rw [← integral_sub h_int1 (h_int_a n)]
    calc |∫ ω, (Real.exp (- ∫ x, f x ∂(ξ n ω : Measure ℝ)) -
            ∏ r : Fin M, (1 - q r) ^ (m n ω r)) ∂(P n)|
        ≤ ∫ ω, |Real.exp (- ∫ x, f x ∂(ξ n ω : Measure ℝ)) -
            ∏ r : Fin M, (1 - q r) ^ (m n ω r)| ∂(P n) := by
          simp only [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ ω, (ε / (6 * B)) * ((ξ n ω : Measure ℝ) (Set.Ioc (0 : ℝ) 1)).toReal ∂(P n) :=
          integral_mono (h_int1.sub (h_int_a n)).norm
            ((h_int n le_rfl zero_lt_one le_rfl).const_mul _) hpt
      _ = (ε / (6 * B)) * ∫ ω, ((ξ n ω : Measure ℝ) (Set.Ioc (0 : ℝ) 1)).toReal ∂(P n) :=
          integral_const_mul _ _
      _ ≤ (ε / (6 * B)) * B := mul_le_mul_of_nonneg_left hnB.le (by positivity)
      _ = ε / 6 := by field_simp [hB_pos.ne']
  let ind0 : (n : ℕ) → Fin M → Ω n → ℝ := fun n r ↦
    {ω : Ω n | m n ω r = 0}.indicator (fun _ ↦ 1)
  have hind0_meas : ∀ (n : ℕ) (r : Fin M), Measurable (ind0 n r) := fun n r ↦ by
    have heq : ind0 n r = {ω : Ω n | (ξ n ω : Measure ℝ) (I r) = 0}.indicator (fun _ ↦ 1) := by
      ext ω; simp only [ind0, Set.indicator_apply, Set.mem_ofPred_eq,
        hm_spec n ω r, Nat.cast_eq_zero]
    rw [heq]
    exact measurable_const.indicator (((Measure.measurable_coe measurableSet_Ioc).comp
      (LocallyFiniteMeasure.measurable_toMeasure.comp (hξ n))) (measurableSet_singleton 0))
  have h2_ev : ∀ᶠ n : ℕ in atTop,
      |(∫ ω, (∏ r : Fin M, (1 - q r) ^ (m n ω r)) ∂(P n)) -
        ∫ ω, (∏ r : Fin M, ((1 - q r) + q r * ind0 n r ω)) ∂(P n)| ≤ ε / 6 := by
    have hlim_err : Tendsto (fun n : ℕ ↦ ∑ r : Fin M,
        ((∫ ω, ((ξ n ω : Measure ℝ) (I r)).toReal ∂(P n)) -
          (1 - (P n).real {ω | (ξ n ω : Measure ℝ) (I r) = 0})))
        atTop (𝓝 (∑ _ : Fin M, (u_grid - (1 - Real.exp (-u_grid))))) := by
      have hterm_r : ∀ r : Fin M, Tendsto (fun n : ℕ ↦
          (∫ ω, ((ξ n ω : Measure ℝ) (I r)).toReal ∂(P n)) -
            (1 - (P n).real {ω | (ξ n ω : Measure ℝ) (I r) = 0}))
          atTop (𝓝 (u_grid - (1 - Real.exp (-u_grid)))) := fun r ↦ by
        have h1 := h_exp (hr0 r) (hr_lt r) (hr1 r)
        have hlen : ((r.1 : ℝ) + 1) / (M : ℝ) - (r.1 : ℝ) / (M : ℝ) = 1 / (M : ℝ) := by ring
        rw [hlen] at h1
        have h2 := @h_avoid 1 (by omega) (fun _ ↦ (r.1 : ℝ) / (M : ℝ))
          (fun _ ↦ ((r.1 : ℝ) + 1) / (M : ℝ)) (hr0 r) (fun _ ↦ hr_lt r)
          (fun _ hr ↦ by omega) (hr1 r)
        simp only [Fin.sum_univ_one, hlen] at h2
        have h2' : Tendsto (fun n : ℕ ↦ (P n).real {ω | (ξ n ω : Measure ℝ) (I r) = 0})
            atTop (𝓝 (Real.exp (-u_grid))) :=
          h2.congr fun n ↦ by dsimp only [I]; congr 1; ext ω; simp
        exact h1.sub (tendsto_const_nhds.sub h2')
      induction (Finset.univ : Finset (Fin M)) using Finset.induction_on with
      | empty => simp
      | insert r s hr ih => simp only [Finset.sum_insert hr]; exact (hterm_r r).add ih
    have hlim_le : (∑ _ : Fin M, (u_grid - (1 - Real.exp (-u_grid)))) < ε / 6 := by
      calc (∑ _ : Fin M, (u_grid - (1 - Real.exp (-u_grid))))
          ≤ ∑ _ : Fin M, u_grid ^ 2 := Finset.sum_le_sum fun _ _ ↦ hexp_quad hu_nn
        _ = lam ^ 2 / (M : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            dsimp only [u_grid]; field_simp [hM_pos.ne']
        _ ≤ B ^ 2 / (M : ℝ) := by gcongr; dsimp only [B]; nlinarith
        _ < ε / 6 := by linarith
    have h_pow_meas : ∀ (n : ℕ) (r : Fin M), Measurable (fun ω : Ω n ↦ (1 - q r) ^ (m n ω r)) := by
      intro n r
      have heq : (fun ω : Ω n ↦ (1 - q r) ^ (m n ω r)) =
          fun ω ↦ Real.exp (-c r * ((ξ n ω : Measure ℝ) (I r)).toReal) := by
        ext ω; dsimp only [q]
        rw [sub_sub_cancel, ← Real.exp_nat_mul, hm_real n ω]; ring_nf
      rw [heq]
      exact Real.continuous_exp.measurable.comp (measurable_const.mul
        ((Measure.measurable_coe measurableSet_Ioc).comp
          (LocallyFiniteMeasure.measurable_toMeasure.comp (hξ n))).ennreal_toReal)
    filter_upwards [hlim_err.eventually (Iio_mem_nhds hlim_le)] with n hn_err
    have hpt : ∀ ω : Ω n,
        |(∏ r : Fin M, (1 - q r) ^ (m n ω r)) -
          ∏ r : Fin M, ((1 - q r) + q r * ind0 n r ω)| ≤
          ∑ r : Fin M, (((ξ n ω : Measure ℝ) (I r)).toReal - (1 - ind0 n r ω)) := fun ω ↦ by
      have hid_term : ∀ r : Fin M,
          (1 - q r) + q r * ind0 n r ω =
            1 - q r * (if m n ω r = 0 then (0 : ℝ) else 1) := fun r ↦ by
        dsimp only [ind0]; by_cases hm0 : m n ω r = 0 <;> simp [hm0]
      simp_rw [hid_term]
      rw [abs_sub_comm]
      refine (hprod_diff Finset.univ
        (fun r ↦ 1 - q r * (if m n ω r = 0 then (0 : ℝ) else 1))
        (fun r ↦ (1 - q r) ^ (m n ω r))
        (fun r _ ↦ by
          by_cases hm0 : m n ω r = 0 <;> simp [hm0, (hq_mem r).1, (hq_mem r).2])
        (fun r _ ↦ ⟨pow_nonneg (sub_nonneg.mpr (hq_mem r).2) _,
          pow_le_one₀ (sub_nonneg.mpr (hq_mem r).2) (sub_le_self 1 (hq_mem r).1)⟩)).trans ?_
      refine Finset.sum_le_sum fun r _ ↦ ?_
      rw [abs_of_nonneg (hbern_pow (hq_mem r).1 (hq_mem r).2 (m n ω r)).1, hm_real n ω r]
      have h1_ind : (if m n ω r = 0 then (0 : ℝ) else 1) = 1 - ind0 n r ω := by
        dsimp only [ind0]; by_cases hm0 : m n ω r = 0 <;> simp [hm0]
      rw [← h1_ind]; exact (hbern_pow (hq_mem r).1 (hq_mem r).2 (m n ω r)).2
    have h_int_a : Integrable (fun ω ↦ ∏ r : Fin M, (1 - q r) ^ (m n ω r)) (P n) :=
      Integrable.of_bound
        (Finset.measurable_fun_prod Finset.univ fun r _ ↦ h_pow_meas n r).aestronglyMeasurable
        1 (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun r _ ↦
            pow_nonneg (sub_nonneg.mpr (hq_mem r).2) _)]
          exact finset_prod_le_one Finset.univ (fun r ↦ (1 - q r) ^ (m n ω r))
            (fun r _ ↦ pow_nonneg (sub_nonneg.mpr (hq_mem r).2) _)
            (fun r _ ↦ pow_le_one₀ (sub_nonneg.mpr (hq_mem r).2) (sub_le_self 1 (hq_mem r).1)))
    have h_int_b : Integrable (fun ω ↦ ∏ r : Fin M, ((1 - q r) + q r * ind0 n r ω)) (P n) :=
      Integrable.of_bound
        (Finset.measurable_fun_prod Finset.univ fun r _ ↦
          (measurable_const.add (measurable_const.mul (hind0_meas n r)))).aestronglyMeasurable
        1 (ae_of_all _ fun ω ↦ by
          have hmem : ∀ r : Fin M, 0 ≤ (1 - q r) + q r * ind0 n r ω ∧
              (1 - q r) + q r * ind0 n r ω ≤ 1 := fun r ↦ by
            dsimp only [ind0]; by_cases hm0 : m n ω r = 0 <;>
              simp [hm0, (hq_mem r).1, (hq_mem r).2]
          rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun r _ ↦ (hmem r).1)]
          exact finset_prod_le_one Finset.univ (fun r ↦ (1 - q r) + q r * ind0 n r ω)
            (fun r _ ↦ (hmem r).1) (fun r _ ↦ (hmem r).2))
    have hind_int : ∀ r : Fin M, Integrable (fun ω ↦ (1 : ℝ) - ind0 n r ω) (P n) := fun r ↦
      (integrable_const (1 : ℝ)).sub (Integrable.of_bound (hind0_meas n r).aestronglyMeasurable
        1 (ae_of_all _ fun ω ↦ by dsimp only [ind0]; by_cases hm0 : m n ω r = 0 <;> simp [hm0]))
    obtain ⟨h_int_rhs, h_sum_rhs⟩ := integrable_and_integral_finset_sum Finset.univ
      (fun r ω ↦ ((ξ n ω : Measure ℝ) (I r)).toReal - (1 - ind0 n r ω))
      fun r _ ↦ (h_int n (hr0 r) (hr_lt r) (hr1 r)).sub (hind_int r)
    rw [← integral_sub h_int_a h_int_b]
    calc |∫ ω, ((∏ r : Fin M, (1 - q r) ^ (m n ω r)) -
            ∏ r : Fin M, ((1 - q r) + q r * ind0 n r ω)) ∂(P n)|
        ≤ ∫ ω, |(∏ r : Fin M, (1 - q r) ^ (m n ω r)) -
            ∏ r : Fin M, ((1 - q r) + q r * ind0 n r ω)| ∂(P n) := by
          simp only [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ ω, ∑ r : Fin M, (((ξ n ω : Measure ℝ) (I r)).toReal - (1 - ind0 n r ω)) ∂(P n) :=
          integral_mono (h_int_a.sub h_int_b).norm h_int_rhs hpt
      _ = ∑ r : Fin M, ((∫ ω, ((ξ n ω : Measure ℝ) (I r)).toReal ∂(P n)) -
            (1 - (P n).real {ω | (ξ n ω : Measure ℝ) (I r) = 0})) := by
          rw [h_sum_rhs]; refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [integral_sub (h_int n (hr0 r) (hr_lt r) (hr1 r)) (hind_int r),
            integral_sub (integrable_const (1 : ℝ)) (Integrable.of_bound
              (hind0_meas n r).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
                dsimp only [ind0]; by_cases hm0 : m n ω r = 0 <;> simp [hm0])),
            integral_const, probReal_univ, one_smul]
          congr 2; dsimp only [ind0]
          have hset_eq : {ω : Ω n | m n ω r = 0} = {ω : Ω n | (ξ n ω : Measure ℝ) (I r) = 0} := by
            ext ω; simp [hm_spec n ω r]
          rw [hset_eq]
          exact (integral_indicator_const (1 : ℝ)
            ((Measure.measurable_coe measurableSet_Ioc).comp
              (LocallyFiniteMeasure.measurable_toMeasure.comp (hξ n))
              (measurableSet_singleton 0))).trans (by rw [smul_eq_mul, mul_one]; rfl)
      _ ≤ ε / 6 := hn_err.le
  have h3_lim : Tendsto (fun n : ℕ ↦
      ∫ ω, (∏ r : Fin M, ((1 - q r) + q r * ind0 n r ω)) ∂(P n)) atTop (𝓝 B_inf) := by
    have hB_exp : B_inf = ∑ S ∈ (Finset.univ : Finset (Fin M)).powerset,
        ((∏ r ∈ S, (1 - q r)) * (∏ r ∈ Finset.univ \ S, q r)) *
          (∏ _ ∈ Finset.univ \ S, Real.exp (-u_grid)) := by
      have h_id : ∀ r : Fin M,
          1 - q r * (1 - Real.exp (-u_grid)) = (1 - q r) + q r * Real.exp (-u_grid) :=
        fun r ↦ by ring
      simp only [B_inf, h_id]; rw [Finset.prod_add]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [Finset.prod_mul_distrib, mul_assoc]
    rw [hB_exp]
    have hterm_lim : ∀ S ∈ (Finset.univ : Finset (Fin M)).powerset,
        Tendsto (fun n : ℕ ↦
          ((∏ r ∈ S, (1 - q r)) * (∏ r ∈ Finset.univ \ S, q r)) *
            ∫ ω, (∏ r ∈ Finset.univ \ S, ind0 n r ω) ∂(P n))
          atTop (𝓝 (((∏ r ∈ S, (1 - q r)) * (∏ r ∈ Finset.univ \ S, q r)) *
            (∏ _ ∈ Finset.univ \ S, Real.exp (-u_grid)))) := fun S _ ↦ by
      refine tendsto_const_nhds.mul ?_
      generalize hT : Finset.univ \ S = T
      rcases T.eq_empty_or_nonempty with rfl | hT_ne
      · simp
      · let k := T.card
        have hk : 1 ≤ k := Finset.card_pos.mpr hT_ne
        let emb : Fin k ↪o Fin M :=
          (T.orderIsoOfFin rfl).toOrderEmbedding.trans (OrderEmbedding.subtype (· ∈ T))
        have hemb_mono : StrictMono emb := emb.strictMono
        have hT_map : Finset.univ.map emb.toEmbedding = T := by
          ext r; simp only [Finset.mem_map, Finset.mem_univ, true_and]
          exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (T.orderIsoOfFin rfl j).2,
            fun hr ↦ ⟨(T.orderIsoOfFin rfl).symm ⟨r, hr⟩,
              congrArg Subtype.val ((T.orderIsoOfFin rfl).apply_symm_apply ⟨r, hr⟩)⟩⟩
        let a_s : Fin k → ℝ := fun j ↦ ((emb j).1 : ℝ) / (M : ℝ)
        let b_s : Fin k → ℝ := fun j ↦ (((emb j).1 : ℝ) + 1) / (M : ℝ)
        have havoid_T := @h_avoid k hk a_s b_s (hr0 (emb ⟨0, by omega⟩))
          (fun j ↦ hr_lt (emb j))
          (fun j hj ↦ by
            have hlt : (emb j).1 < (emb ⟨j.1 + 1, hj⟩).1 := hemb_mono (Fin.mk_lt_mk.mpr (by omega))
            exact div_le_div_of_nonneg_right
              (by exact_mod_cast (by omega : (emb j).1 + 1 ≤ (emb ⟨j.1 + 1, hj⟩).1)) hM_pos.le)
          (hr1 (emb ⟨k - 1, by omega⟩))
        have hprod_rhs : Real.exp (-∑ j : Fin k, (b_s j - a_s j) * lam) =
            ∏ _ ∈ T, Real.exp (-u_grid) := by
          rw [← hT_map, Finset.prod_map, ← Real.exp_sum]
          congr 1; simp only [Finset.sum_neg_distrib]; congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hlen : b_s j - a_s j = 1 / (M : ℝ) := by dsimp only [a_s, b_s]; ring
          rw [hlen]
        rw [hprod_rhs] at havoid_T
        refine havoid_T.congr fun n ↦ ?_
        have hmeas_ev : MeasurableSet
            {ω : Ω n | ∀ j : Fin k, (ξ n ω : Measure ℝ) (Set.Ioc (a_s j) (b_s j)) = 0} := by
          rw [show {ω : Ω n | ∀ j : Fin k, (ξ n ω : Measure ℝ) (Set.Ioc (a_s j) (b_s j)) = 0} =
              ⋂ j : Fin k, {ω : Ω n | (ξ n ω : Measure ℝ) (Set.Ioc (a_s j) (b_s j)) = 0}
              from Set.ofPred_forall _]
          exact MeasurableSet.iInter fun j ↦
            (Measure.measurable_coe measurableSet_Ioc).comp
              (LocallyFiniteMeasure.measurable_toMeasure.comp (hξ n)) (measurableSet_singleton 0)
        rw [← mul_one ((P n).real _), ← smul_eq_mul, ← integral_indicator_const (1 : ℝ) hmeas_ev]
        congr 1; ext ω; dsimp only [ind0]
        by_cases hall : ∀ j : Fin k, (ξ n ω : Measure ℝ) (Set.Ioc (a_s j) (b_s j)) = 0
        · rw [Set.indicator_of_mem hall]
          refine (Finset.prod_eq_one fun r hr ↦ ?_).symm
          rw [← hT_map, Finset.mem_map] at hr
          rcases hr with ⟨j, _, rfl⟩
          have hm0 : m n ω (emb j) = 0 := by
            have hs := hm_spec n ω (emb j); rw [hall j] at hs; exact Nat.cast_eq_zero.mp hs.symm
          exact Set.indicator_of_mem hm0 _
        · rw [Set.indicator_of_notMem hall]; push Not at hall; obtain ⟨j, hj⟩ := hall
          have hmem : emb j ∈ T := by
            rw [← hT_map]; exact Finset.mem_map_of_mem emb.toEmbedding (Finset.mem_univ j)
          have hm_ne : m n ω (emb j) ≠ 0 := by
            intro hm0; have hs := hm_spec n ω (emb j); rw [hm0, Nat.cast_zero] at hs; exact hj hs
          exact (Finset.prod_eq_zero hmem
            (Set.indicator_of_notMem (show ω ∉ {ω' | m n ω' (emb j) = 0} from hm_ne) _)).symm
    have hsum_tendsto : Tendsto (fun n : ℕ ↦ ∑ S ∈ (Finset.univ : Finset (Fin M)).powerset,
        ((∏ r ∈ S, (1 - q r)) * (∏ r ∈ Finset.univ \ S, q r)) *
          ∫ ω, (∏ r ∈ Finset.univ \ S, ind0 n r ω) ∂(P n))
        atTop (𝓝 (∑ S ∈ (Finset.univ : Finset (Fin M)).powerset,
          ((∏ r ∈ S, (1 - q r)) * (∏ r ∈ Finset.univ \ S, q r)) *
            (∏ _ ∈ Finset.univ \ S, Real.exp (-u_grid)))) := by
      induction (Finset.univ : Finset (Fin M)).powerset using Finset.induction_on with
      | empty => simp
      | insert S s hS ih =>
        simp only [Finset.sum_insert hS]
        exact (hterm_lim S (Finset.mem_univ _)).add ih
    refine hsum_tendsto.congr fun n ↦ ?_
    have h_expand : ∀ ω : Ω n,
        (∏ r : Fin M, ((1 - q r) + q r * ind0 n r ω)) =
          ∑ S ∈ (Finset.univ : Finset (Fin M)).powerset,
            ((∏ r ∈ S, (1 - q r)) * (∏ r ∈ Finset.univ \ S, q r)) *
              (∏ r ∈ Finset.univ \ S, ind0 n r ω) := fun ω ↦ by
      rw [Finset.prod_add]; refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [Finset.prod_mul_distrib, mul_assoc]
    simp_rw [h_expand]
    rw [(integrable_and_integral_finset_sum (Finset.univ : Finset (Fin M)).powerset
      (fun S ω ↦ ((∏ r ∈ S, (1 - q r)) * (∏ r ∈ Finset.univ \ S, q r)) *
        (∏ r ∈ Finset.univ \ S, ind0 n r ω)) fun S _ ↦
      Integrable.const_mul (Integrable.of_bound
        (Finset.measurable_fun_prod (Finset.univ \ S) fun r _ ↦ hind0_meas n r).aestronglyMeasurable
        1 (ae_of_all _ fun ω ↦ ?_)) _).2]
    · refine Finset.sum_congr rfl fun S _ ↦ (integral_const_mul _ _).symm
    · rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun r _ ↦ by
        dsimp only [ind0]; by_cases hm0 : m n ω r = 0 <;> simp [hm0])]
      exact finset_prod_le_one (Finset.univ \ S) (fun r ↦ ind0 n r ω)
        (fun r _ ↦ by dsimp only [ind0]; by_cases hm0 : m n ω r = 0 <;> simp [hm0])
        (fun r _ ↦ by dsimp only [ind0]; by_cases hm0 : m n ω r = 0 <;> simp [hm0])
  filter_upwards [h1_ev, h2_ev,
    h3_lim.eventually (Metric.ball_mem_nhds B_inf (by positivity : 0 < ε / 6))]
    with n h1 h2 h3
  rw [Real.dist_eq] at h3 ⊢
  have h1' := abs_le.mp h1; have h2' := abs_le.mp h2; have h3' := abs_le.mp h3.le
  have hBC' := abs_le.mp hBC_inf; have hCL' := abs_le.mp hCL_inf
  rw [abs_lt]; constructor <;> linarith

/-- Lemma 2.9 (`\label{eq2.9.1}`, lines 302–315 of `arXiv:2312.09499`): let `Y` be an independent
copy of `X`. For any `x, y : ℝ` with `0 < cdf G x`, the coupled exceedance point process
`N_n^Z` (`coupledExceedanceProcess X Y a b n x y`) converges weakly in
`ProbabilityMeasure (LocallyFiniteMeasure ℝ)` to the homogeneous Poisson point process
`poissonIntervalLaw (-Real.log (cdf G x))` on `(0, 1]` with intensity `-log G(x)`. -/
theorem lemma_2_9_coupled_exceedance_process {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : ℕ → Ω → ℝ} {μ G : Measure ℝ} {a b : ℕ → ℝ}
    (h : IsStandardIIDMaxDomain P X μ G a b)
    (hY_meas : ∀ i : ℕ, Measurable (Y i))
    (hY_indep : iIndepFun Y P)
    (hY_law : ∀ i : ℕ, HasLaw (Y i) μ P)
    (hXY_indep : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω) P)
    {x : ℝ} (hx : 0 < cdf G x) (y : ℝ) :
    Tendsto
      (fun n : ℕ ↦ ProbabilityMeasure.map ⟨P, h.isProbabilityMeasure⟩
        (coupledExceedanceProcess X Y a b n x y))
      atTop (𝓝 (poissonIntervalLaw (-Real.log (cdf G x)))) := by
  classical
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  let _ : IsNonDegenerateLaw G := h.admissibleEVD.isNonDegenerateLaw
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_of_hasLaw (h.measurable 0) (h.hasLaw 0)
  let Z : ℕ → ℕ → Ω → ℝ := fun n ↦ coupledSeq X Y n y
  have hZ_meas : ∀ n i : ℕ, Measurable (Z n i) := fun n i ↦
    measurable_coupledSeq h.measurable hY_meas n y i
  have hξ_meas : ∀ n : ℕ, Measurable (coupledExceedanceProcess X Y a b n x y) := fun n ↦
    measurable_exceedanceProcess (hZ_meas n) a b n x
  have h_sum_apply : ∀ (s : Finset ℕ) (ν : ℕ → Measure ℝ) (B : Set ℝ),
      (∑ i ∈ s, ν i) B = ∑ i ∈ s, ν i B := fun s ν B ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simp [Finset.sum_insert hi, ih]
  have h_count_eq : ∀ (n : ℕ) (ω : Ω) {u v : ℝ}, 0 ≤ u → u < v → v ≤ 1 →
      ((coupledExceedanceProcess X Y a b n x y ω : Measure ℝ) (Set.Ioc u v)) =
        (((Finset.range n).filter (fun i : ℕ ↦
          (((i : ℝ) + 1) / (n : ℝ)) ∈ Set.Ioc u v ∧ threshold a b n x < Z n i ω)).card : ℝ≥0∞) := by
    intro n ω u v _ _ _
    rw [coupledExceedanceProcess_def, coe_exceedanceProcess, exceedanceMeasure_def,
      h_sum_apply, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Ioc]
    by_cases h1 : (((i : ℝ) + 1) / (n : ℝ)) ∈ Set.Ioc u v <;>
      by_cases h2 : threshold a b n x < Z n i ω <;> simp [Z, h1, h2]
  have h_supp : ∀ (n : ℕ) (ω : Ω),
      ((coupledExceedanceProcess X Y a b n x y ω : Measure ℝ) (Set.Ioc (0 : ℝ) 1)ᶜ) = 0 := by
    intro n ω
    rw [coupledExceedanceProcess_def, coe_exceedanceProcess, exceedanceMeasure_def, h_sum_apply]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by have := Finset.mem_range.mp hi; omega)
    have hmem : (((i : ℝ) + 1) / (n : ℝ)) ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast (Finset.mem_range.mp hi))⟩
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Ioc.compl,
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem), mul_zero]
  let g_ind : ℕ → ℕ → Ω → ℝ := fun n i ↦
    {ω' | threshold a b n x < Z n i ω'}.indicator (fun _ ↦ 1)
  have hg_int : ∀ n i : ℕ, Integrable (g_ind n i) P := fun n i ↦
    Integrable.indicator (integrable_const (1 : ℝ)) ((hZ_meas n i) measurableSet_Ioi)
  have h_toReal_eq : ∀ (n : ℕ) {u v : ℝ}, 0 ≤ u → u < v → v ≤ 1 →
      (fun ω ↦ ((coupledExceedanceProcess X Y a b n x y ω : Measure ℝ) (Set.Ioc u v)).toReal) =
        fun ω ↦ ∑ i ∈ (Finset.range n).filter
          (fun i : ℕ ↦ (((i : ℝ) + 1) / (n : ℝ)) ∈ Set.Ioc u v), g_ind n i ω := by
    intro n u v hu huv hv; ext ω
    rw [h_count_eq n ω hu huv hv, ENNReal.toReal_natCast, Finset.card_filter,
      Finset.sum_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [g_ind]
    by_cases h1 : (((i : ℝ) + 1) / (n : ℝ)) ∈ Set.Ioc u v <;>
      by_cases h2 : threshold a b n x < Z n i ω <;> simp [h1, h2]
  have h_int : ∀ (n : ℕ) {u v : ℝ}, 0 ≤ u → u < v → v ≤ 1 →
      Integrable (fun ω ↦
        ((coupledExceedanceProcess X Y a b n x y ω : Measure ℝ) (Set.Ioc u v)).toReal) P := by
    intro n u v hu huv hv; rw [h_toReal_eq n hu huv hv]
    exact (integrable_and_integral_finset_sum _ _ fun i _ ↦ hg_int n i).1
  let E_le : ℕ → Set Ω := fun n ↦ {ω | partialSum X n ω / Real.sqrt (n : ℝ) ≤ y}
  let E_gt : ℕ → Set Ω := fun n ↦ {ω | y < partialSum X n ω / Real.sqrt (n : ℝ)}
  have hEle_meas : ∀ n : ℕ, MeasurableSet (E_le n) := fun n ↦
    ((Finset.measurable_fun_sum (Finset.range n) fun i _ ↦ h.measurable i).div_const _)
      measurableSet_Iic
  have hEgt_eq : ∀ n : ℕ, E_gt n = (E_le n)ᶜ := fun n ↦ by ext ω; simp [E_le, E_gt, not_le]
  have h_exp : ∀ {u v : ℝ}, 0 ≤ u → u < v → v ≤ 1 →
      Tendsto (fun n : ℕ ↦ ∫ ω,
        ((coupledExceedanceProcess X Y a b n x y ω : Measure ℝ) (Set.Ioc u v)).toReal ∂P)
        atTop (𝓝 ((v - u) * (-Real.log (cdf G x)))) := by
    intro u v hu huv hv
    let I_uv : ℕ → Finset ℕ := fun n ↦
      (Finset.range n).filter (fun i : ℕ ↦ (((i : ℝ) + 1) / (n : ℝ)) ∈ Set.Ioc u v)
    have h_expect_eq : ∀ n : ℕ,
        (∫ ω, ((coupledExceedanceProcess X Y a b n x y ω : Measure ℝ) (Set.Ioc u v)).toReal ∂P) =
          (((I_uv n).card : ℝ) / (n : ℝ)) * ((n : ℝ) * (1 - cdf μ (threshold a b n x))) +
            ∑ i ∈ I_uv n,
              (P.real {ω | threshold a b n x < Y i ω ∧ y < partialSum X n ω / Real.sqrt (n : ℝ)} -
                P.real {ω | threshold a b n x < X i ω ∧
                  y < partialSum X n ω / Real.sqrt (n : ℝ)}) := fun n ↦ by
      rw [h_toReal_eq n hu huv hv,
        (integrable_and_integral_finset_sum (I_uv n) (g_ind n) fun i _ ↦ hg_int n i).2]
      have hterm : ∀ i ∈ I_uv n, (∫ ω, g_ind n i ω ∂P) =
          (1 - cdf μ (threshold a b n x)) +
            (P.real {ω | threshold a b n x < Y i ω ∧ y < partialSum X n ω / Real.sqrt (n : ℝ)} -
              P.real {ω | threshold a b n x < X i ω ∧
                y < partialSum X n ω / Real.sqrt (n : ℝ)}) := fun i _ ↦ by
        dsimp only [g_ind]
        rw [show {ω' | threshold a b n x < Z n i ω'} =
              Z n i ⁻¹' Set.Ioi (threshold a b n x) from rfl,
          integral_indicator_const (1 : ℝ) ((hZ_meas n i) measurableSet_Ioi), smul_eq_mul, mul_one,
          show Z n i ⁻¹' Set.Ioi (threshold a b n x) = {ω | threshold a b n x < Z n i ω} from rfl]
        have hsplit : {ω | threshold a b n x < Z n i ω} =
            ({ω | threshold a b n x < X i ω} ∩ E_le n) ∪
              ({ω | threshold a b n x < Y i ω} ∩ E_gt n) := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Z,
            coupledSeq_def, E_le, E_gt]
          split_ifs with hle <;> constructor
          · intro hX; exact Or.inl ⟨hX, hle⟩
          · rintro (⟨hX, _⟩ | ⟨_, hgt⟩)
            · exact hX
            · linarith
          · intro hY; exact Or.inr ⟨hY, lt_of_not_ge hle⟩
          · rintro (⟨_, hle'⟩ | ⟨hY, _⟩)
            · exact False.elim (hle hle')
            · exact hY
        have hdisj_XY : Disjoint ({ω | threshold a b n x < X i ω} ∩ E_le n)
            ({ω | threshold a b n x < Y i ω} ∩ E_gt n) :=
          Set.disjoint_left.mpr fun ω h1 h2 ↦
            not_lt_of_ge (show partialSum X n ω / Real.sqrt (n : ℝ) ≤ y from h1.2)
              (show y < partialSum X n ω / Real.sqrt (n : ℝ) from h2.2)
        have hdisj_XX : Disjoint ({ω | threshold a b n x < X i ω} ∩ E_le n)
            ({ω | threshold a b n x < X i ω} ∩ E_gt n) :=
          Set.disjoint_left.mpr fun ω h1 h2 ↦
            not_lt_of_ge (show partialSum X n ω / Real.sqrt (n : ℝ) ≤ y from h1.2)
              (show y < partialSum X n ω / Real.sqrt (n : ℝ) from h2.2)
        have hX_split : P.real {ω | threshold a b n x < X i ω} =
            P.real ({ω | threshold a b n x < X i ω} ∩ E_le n) +
              P.real ({ω | threshold a b n x < X i ω} ∩ E_gt n) := by
          rw [← measureReal_union hdisj_XX
            (((h.measurable i) measurableSet_Ioi).inter (hEgt_eq n ▸ (hEle_meas n).compl))
            (measure_ne_top P _) (measure_ne_top P _)]
          congr 1; ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff,
            E_le, E_gt]
          refine ⟨fun hX ↦ ?_, fun h1 ↦ h1.elim And.left And.left⟩
          by_cases hle : partialSum X n ω / Real.sqrt (n : ℝ) ≤ y
          · exact Or.inl ⟨hX, hle⟩
          · exact Or.inr ⟨hX, lt_of_not_ge hle⟩
        have hXi_prob : P.real {ω | threshold a b n x < X i ω} = 1 - cdf μ (threshold a b n x) := by
          have hcompl : {ω | threshold a b n x < X i ω} =
              (X i ⁻¹' Set.Iic (threshold a b n x))ᶜ := by ext ω; simp [not_le]
          rw [hcompl, probReal_compl_eq_one_sub ((h.measurable i) measurableSet_Iic),
            Measure.real_def, ← Measure.map_apply (h.measurable i) measurableSet_Iic,
            (h.hasLaw i).map_eq, ← Measure.real_def, ← cdf_eq_real]
        rw [hsplit, measureReal_union hdisj_XY
          (((hY_meas i) measurableSet_Ioi).inter (hEgt_eq n ▸ (hEle_meas n).compl))
          (measure_ne_top P _) (measure_ne_top P _)]
        have h_inter_Y : ({ω | threshold a b n x < Y i ω} ∩ E_gt n) =
            {ω | threshold a b n x < Y i ω ∧ y < partialSum X n ω / Real.sqrt (n : ℝ)} := rfl
        have h_inter_X : ({ω | threshold a b n x < X i ω} ∩ E_gt n) =
            {ω | threshold a b n x < X i ω ∧ y < partialSum X n ω / Real.sqrt (n : ℝ)} := rfl
        rw [h_inter_Y]; rw [h_inter_X] at hX_split; linarith
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      refine congrArg₂ (· + ·) ?_ rfl
      by_cases hn0 : n = 0
      · subst hn0; simp [I_uv]
      · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0; field_simp [hn_ne]
    have herr : Tendsto (fun n : ℕ ↦ ∑ i ∈ I_uv n,
        (P.real {ω | threshold a b n x < Y i ω ∧ y < partialSum X n ω / Real.sqrt (n : ℝ)} -
          P.real {ω | threshold a b n x < X i ω ∧ y < partialSum X n ω / Real.sqrt (n : ℝ)}))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ ?_)
        (lemma_2_7_single_exceedance_swap h hY_meas hY_law hXY_indep hx y u v)
      rw [Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      exact Finset.sum_congr rfl fun i _ ↦ abs_sub_comm _ _
    have hlim := ((tendsto_card_filter_Ioc_div_nat hu huv.le hv).mul
      (tendsto_mul_one_sub_cdf_threshold h.maxDomain hx)).add herr
    rw [add_zero] at hlim
    refine hlim.congr fun n ↦ ?_
    exact (h_expect_eq n).symm
  have h_avoid : ∀ {k : ℕ} (_ : 1 ≤ k) {a_int b_int : Fin k → ℝ},
      0 ≤ a_int ⟨0, by omega⟩ → (∀ r : Fin k, a_int r < b_int r) →
      (∀ (r : Fin k) (hr : r.1 + 1 < k), b_int r ≤ a_int ⟨r.1 + 1, hr⟩) →
      b_int ⟨k - 1, by omega⟩ ≤ 1 →
      Tendsto (fun n : ℕ ↦
        P.real {ω | ∀ r : Fin k,
          (coupledExceedanceProcess X Y a b n x y ω : Measure ℝ)
            (Set.Ioc (a_int r) (b_int r)) = 0})
        atTop (𝓝 (Real.exp (-∑ r : Fin k, (b_int r - a_int r) * (-Real.log (cdf G x))))) := by
    intro k hk a_int b_int ha0 hab hdisj hb1
    obtain ⟨h_order, ha_nn, hb_le1⟩ := interval_fin_order hk ha0 hab hdisj hb1
    let I_r : ℕ → Fin k → Finset ℕ := fun n r ↦
      (Finset.range n).filter (fun i : ℕ ↦ (((i : ℝ) + 1) / (n : ℝ)) ∈ Set.Ioc (a_int r) (b_int r))
    let J_r : ℕ → Finset ℕ := fun n ↦ Finset.biUnion Finset.univ (I_r n)
    have hI_disj : ∀ (n : ℕ) (r₁ r₂ : Fin k), r₁ ≠ r₂ → Disjoint (I_r n r₁) (I_r n r₂) := by
      intro n r₁ r₂ hne; rw [Finset.disjoint_left]; intro i hi1 hi2
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact (h_order r₁ r₂ hlt).not_gt
          ((Finset.mem_filter.mp hi2).2.1.trans_le (Finset.mem_filter.mp hi1).2.2)
      · exact (h_order r₂ r₁ hgt).not_gt
          ((Finset.mem_filter.mp hi1).2.1.trans_le (Finset.mem_filter.mp hi2).2.2)
    let L : ℝ := ∑ r : Fin k, (b_int r - a_int r)
    have hsum_tendsto : ∀ s : Finset (Fin k),
        Tendsto (fun n : ℕ ↦ ∑ r ∈ s, (((I_r n r).card : ℝ) / (n : ℝ)))
          atTop (𝓝 (∑ r ∈ s, (b_int r - a_int r))) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert r s hr ih =>
        simp only [Finset.sum_insert hr]
        exact (tendsto_card_filter_Ioc_div_nat (ha_nn r) (hab r).le (hb_le1 r)).add ih
    have hJ_frac : Tendsto (fun n : ℕ ↦ ((J_r n).card : ℝ) / (n : ℝ)) atTop (𝓝 L) :=
      (hsum_tendsto Finset.univ).congr fun n ↦ by
        rw [Finset.card_biUnion fun r₁ _ r₂ _ hne ↦ hI_disj n r₁ r₂ hne,
          Nat.cast_sum, Finset.sum_div]
    let A_Y : ℕ → Set Ω := fun n ↦ {ω | ∀ i ∈ J_r n, Y i ω ≤ threshold a b n x}
    have hAY_meas : ∀ n : ℕ, MeasurableSet (A_Y n) := fun n ↦ by
      rw [show A_Y n = ⋂ i ∈ J_r n, (Y i) ⁻¹' Set.Iic (threshold a b n x) by ext ω; simp [A_Y]]
      exact Finset.measurableSet_biInter _ fun i _ ↦ (hY_meas i) measurableSet_Iic
    have hAY_lim : Tendsto (fun n : ℕ ↦ P.real (A_Y n)) atTop
        (𝓝 (∏ r : Fin k, (cdf G x) ^ (b_int r - a_int r))) := by
      have heq : Real.exp (L * Real.log (cdf G x)) =
          ∏ r : Fin k, (cdf G x) ^ (b_int r - a_int r) := by
        dsimp only [L]; rw [Finset.sum_mul, Real.exp_sum]
        exact Finset.prod_congr rfl fun r _ ↦ by rw [mul_comm, Real.rpow_def_of_pos hx]
      rw [← heq]
      exact tendsto_probReal_forall_Iic_threshold h.maxDomain hY_meas hY_indep hY_law
        J_r h.admissibleEVD.continuous_cdf.continuousAt hJ_frac hx
    have h_rhs_eq : Real.exp (-∑ r : Fin k, (b_int r - a_int r) * (-Real.log (cdf G x))) =
        ∏ r : Fin k, (cdf G x) ^ (b_int r - a_int r) := by
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      exact Finset.prod_congr rfl fun r _ ↦ by rw [Real.rpow_def_of_pos hx]; ring_nf
    rw [h_rhs_eq]
    have hsum_lim : Tendsto (fun n : ℕ ↦
        P.real {ω | (∀ r : Fin k, intervalMax X n (a_int r) (b_int r) ω ≤ threshold a b n x) ∧
          partialSum X n ω / Real.sqrt (n : ℝ) ≤ y} +
        P.real (A_Y n) * P.real (E_gt n)) atTop
        (𝓝 (∏ r : Fin k, (cdf G x) ^ (b_int r - a_int r))) := by
      have hlim2 := (lemma_2_8_disjoint_interval_max_sum h hk ha0 hab hdisj hb1 x y).add
        (hAY_lim.mul (tendsto_prob_partialSum_div_sqrt_gt h y))
      have hring : (∏ r : Fin k, (cdf G x) ^ (b_int r - a_int r)) * cdf (gaussianReal 0 1) y +
          (∏ r : Fin k, (cdf G x) ^ (b_int r - a_int r)) * (1 - cdf (gaussianReal 0 1) y) =
          ∏ r : Fin k, (cdf G x) ^ (b_int r - a_int r) := by ring
      rwa [hring] at hlim2
    refine hsum_lim.congr' ?_
    filter_upwards [eventually_all.mpr fun r ↦
      eventually_filter_range_Ioc_nonempty (ha_nn r) (hab r) (hb_le1 r)] with n hne
    have hAY_eq_max : A_Y n =
        {ω | ∀ r : Fin k, intervalMax Y n (a_int r) (b_int r) ω ≤ threshold a b n x} := by
      ext ω; simp only [Set.mem_ofPred_eq, A_Y, J_r, Finset.mem_biUnion, Finset.mem_univ, true_and]
      refine ⟨fun hall r ↦ (intervalMax_le_iff Y (hne r) ω).mpr fun i hi1 hi2 ↦
        hall i ⟨r, Finset.mem_filter.mpr ⟨hi1, hi2⟩⟩,
        fun hall i ⟨r, hr⟩ ↦ (intervalMax_le_iff Y (hne r) ω).mp (hall r) i
          (Finset.mem_filter.mp hr).1 (Finset.mem_filter.mp hr).2⟩
    have hZ_set_eq : {ω | ∀ r : Fin k,
          (coupledExceedanceProcess X Y a b n x y ω : Measure ℝ)
            (Set.Ioc (a_int r) (b_int r)) = 0} =
        ({ω | (∀ r : Fin k, intervalMax X n (a_int r) (b_int r) ω ≤ threshold a b n x) ∧
          partialSum X n ω / Real.sqrt (n : ℝ) ≤ y}) ∪ (A_Y n ∩ E_gt n) := by
      ext ω
      have hiff_max : (∀ r : Fin k,
          (coupledExceedanceProcess X Y a b n x y ω : Measure ℝ)
            (Set.Ioc (a_int r) (b_int r)) = 0) ↔
          ∀ r : Fin k, intervalMax (Z n) n (a_int r) (b_int r) ω ≤ threshold a b n x := by
        refine forall_congr' fun r ↦ ?_
        rw [h_count_eq n ω (ha_nn r) (hab r) (hb_le1 r), Nat.cast_eq_zero,
          Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        refine ⟨fun h1 ↦ (intervalMax_le_iff (Z n) (hne r) ω).mpr fun i hi1 hi2 ↦
            not_lt.mp fun hgt ↦ h1 hi1 ⟨hi2, hgt⟩,
          fun h1 i hi1 ⟨hi2, hgt⟩ ↦
            ((intervalMax_le_iff (Z n) (hne r) ω).mp h1 i hi1 hi2).not_gt hgt⟩
      rw [Set.mem_ofPred_eq, hiff_max, hAY_eq_max]
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_inter_iff, E_gt, Z]
      have hcs : ∀ i, coupledSeq X Y n y i ω =
          if partialSum X n ω / Real.sqrt (n : ℝ) ≤ y then X i ω else Y i ω :=
        fun i ↦ coupledSeq_def X Y n y i ω
      by_cases hle : partialSum X n ω / Real.sqrt (n : ℝ) ≤ y
      · have hZ_eq : (fun i ↦ coupledSeq X Y n y i ω) = fun i ↦ X i ω :=
          funext fun i ↦ by rw [hcs, ite_eq_left_iff.mpr fun h ↦ False.elim (h hle)]
        simp [hle, hZ_eq, intervalMax_def]
      · have hgt : y < partialSum X n ω / Real.sqrt (n : ℝ) := lt_of_not_ge hle
        have hZ_eq : (fun i ↦ coupledSeq X Y n y i ω) = fun i ↦ Y i ω :=
          funext fun i ↦ by rw [hcs, ite_eq_right_iff.mpr fun h ↦ False.elim (hle h)]
        simp [hle, hgt, hZ_eq, intervalMax_def]
    have hdisj_union : Disjoint
        {ω | (∀ r : Fin k, intervalMax X n (a_int r) (b_int r) ω ≤ threshold a b n x) ∧
          partialSum X n ω / Real.sqrt (n : ℝ) ≤ y}
        (A_Y n ∩ E_gt n) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.2
    have hind_AY_Egt : P.real (A_Y n ∩ E_gt n) = P.real (A_Y n) * P.real (E_gt n) := by
      have hind_fun : IndepFun (fun ω (i : J_r n) ↦ Y i.1 ω)
          (fun ω ↦ partialSum X n ω / Real.sqrt (n : ℝ)) P :=
        (hXY_indep.symm).comp (Measurable.of_eval fun (i : J_r n) ↦ measurable_pi_apply i.1)
          ((Finset.measurable_fun_sum (Finset.range n) fun k _ ↦ measurable_pi_apply k).div_const _)
      let S_Y : Set (J_r n → ℝ) := {g | ∀ i : J_r n, g i ≤ threshold a b n x}
      have hSY_meas : MeasurableSet S_Y := by
        rw [show S_Y = Set.univ.pi (fun _ : J_r n ↦ Set.Iic (threshold a b n x)) from by
          ext g; simp only [S_Y, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Iic,
            forall_const]]
        exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic
      have hAY_pre : A_Y n = (fun ω (i : J_r n) ↦ Y i.1 ω) ⁻¹' S_Y := by
        ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, A_Y, S_Y, Subtype.forall]
      rw [hAY_pre,
        show E_gt n = (fun ω ↦ partialSum X n ω / Real.sqrt (n : ℝ)) ⁻¹' Set.Ioi y from rfl,
        Measure.real_def,
        (indepFun_iff_measure_inter_preimage_eq_mul.mp hind_fun) _ _ hSY_meas measurableSet_Ioi,
        ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def]
    rw [hZ_set_eq, measureReal_union hdisj_union
      ((hAY_meas n).inter (hEgt_eq n ▸ (hEle_meas n).compl))
      (measure_ne_top P _) (measure_ne_top P _), hind_AY_Egt]
  exact tendsto_poissonIntervalLaw_of_interval_avoidance hξ_meas h_supp
    (fun n ω {u v} hu huv hv ↦ ⟨_, h_count_eq n ω hu huv hv⟩)
    h_int (neg_nonneg.mpr (Real.log_nonpos (cdf_nonneg G x) (cdf_le_one G x)))
    h_exp h_avoid

end Papers.arxiv_2312_09499
