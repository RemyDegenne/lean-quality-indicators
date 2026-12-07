module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios Los, Thomas Sauerwald, "An
   Improved Drift Theorem for Balanced Allocations", arXiv:2308.11083,
   https://arxiv.org/abs/2308.11083, DOI: https://doi.org/10.1145/3673900. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11083.ProbVectors
public import Papers.arxiv_2308_11083.StochasticTools

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Inverse-CDF Rank Coupling and Majorization of Sequential Processes

Probability-vector measures (`probVecMeasure`), Lebesgue measure on $[0, 1]$ (`unif01Measure`),
inverse-CDF rank selection (`invCdfRank`), measurability of `binRank` and potentials, general
probability-vector sequential and random tie-breaking trajectories (`seqWeightedTraj`,
`tieBreakTraj`, `unitSeqTraj`), integer sorted-increment majorization, and pathwise majorization
coupling (`arXiv:2308.11083`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_11083

open Finset TauCeti MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-! ### 1. Probability-Vector Measure, Uniform $[0, 1]$ Measure, and Inverse-CDF Rank Selector -/

section InvCdf

/-- Discrete measure $\sum_{r=0}^{n-1} \mathrm{ofReal}(p_r)\,\delta_r$ on `Fin n`. -/
noncomputable def probVecMeasure {n : ℕ} (p : Fin n → ℝ) : Measure (Fin n) :=
  ∑ r : Fin n, ENNReal.ofReal (p r) • Measure.dirac r

theorem probVecMeasure_singleton {n : ℕ} (p : Fin n → ℝ) (r : Fin n) :
    probVecMeasure p {r} = ENNReal.ofReal (p r) := by
  unfold probVecMeasure; rw [sum_apply]
  simp [Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_apply]

theorem isProbabilityMeasure_probVecMeasure {n : ℕ} {p : Fin n → ℝ} (hp : IsProbVec p) :
    IsProbabilityMeasure (probVecMeasure p) where
  measure_univ := by
    unfold probVecMeasure; rw [sum_apply]
    simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ ↦ hp.nonneg r), hp.sum_eq_one, ENNReal.ofReal_one]

theorem integral_probVecMeasure {n : ℕ} {p : Fin n → ℝ} (hp : IsProbVec p) (f : Fin n → ℝ) :
    ∫ r, f r ∂(probVecMeasure p) = ∑ r : Fin n, p r * f r := by
  have : IsProbabilityMeasure (probVecMeasure p) := isProbabilityMeasure_probVecMeasure hp
  rw [integral_fintype Integrable.of_finite]
  exact sum_congr rfl fun r _ ↦ by
    rw [measureReal_def, probVecMeasure_singleton, ENNReal.toReal_ofReal (hp.nonneg r), smul_eq_mul]

theorem measureReal_probVecMeasure {n : ℕ} {p : Fin n → ℝ} (hp : IsProbVec p)
    (s : Set (Fin n)) [DecidablePred (· ∈ s)] :
    (probVecMeasure p).real s = ∑ r ∈ univ.filter (· ∈ s), p r := by
  have : IsProbabilityMeasure (probVecMeasure p) := isProbabilityMeasure_probVecMeasure hp
  rw [← integral_indicator_one MeasurableSet.of_discrete, integral_probVecMeasure hp, sum_filter]
  exact sum_congr rfl fun r _ ↦ by simp [Set.indicator_apply]

/-- Uniform probability measure on $[0, 1] \subseteq \mathbb{R}$ via Lebesgue restriction. -/
noncomputable def unif01Measure : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

lemma unif01Measure_def : unif01Measure = volume.restrict (Set.Icc (0 : ℝ) 1) := by rfl

instance instIsProbabilityMeasureUnif01Measure : IsProbabilityMeasure unif01Measure where
  measure_univ := by rw [unif01Measure_def, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num

/-- Inverse-CDF rank selector $|\{k \in \{1, \dots, n - 1\} : \mathrm{prefixSum}_k(p) < u\}|$. -/
noncomputable def invCdfRank {n : ℕ} (hn : 0 < n) (p : Fin n → ℝ) (u : ℝ) : Fin n :=
  ⟨((Icc 1 (n - 1)).filter fun k ↦ prefixSum k p < u).card, by
    have hle := card_filter_le (Icc 1 (n - 1)) (fun k ↦ prefixSum k p < u)
    rw [Nat.card_Icc] at hle; omega⟩

lemma invCdfRank_def {n : ℕ} (hn : 0 < n) (p : Fin n → ℝ) (u : ℝ) :
    (invCdfRank hn p u).1 = ((Icc 1 (n - 1)).filter fun k ↦ prefixSum k p < u).card := by rfl

@[fun_prop] theorem measurable_invCdfRank {n : ℕ} (hn : 0 < n) :
    Measurable (fun pu : (Fin n → ℝ) × ℝ ↦ invCdfRank hn pu.1 pu.2) := by
  have hval : Measurable (fun pu : (Fin n → ℝ) × ℝ ↦ (invCdfRank hn pu.1 pu.2).1) := by
    simp only [invCdfRank_def, card_filter]
    refine Finset.measurable_sum _ fun k _ ↦ Measurable.ite ?_ measurable_const measurable_const
    simp only [prefixSum_def]; exact measurableSet_lt
      (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).comp measurable_fst) measurable_snd
  exact measurable_to_countable' fun r ↦ by
    simpa [Set.preimage, Fin.ext_iff] using hval (measurableSet_singleton r.1)

/-- Pointwise coupling monotonicity under `PrefixMajorizes`. -/
theorem invCdfRank_le_of_prefixMajorizes {n : ℕ} (hn : 0 < n) {p q : Fin n → ℝ}
    (hpq : PrefixMajorizes p q) (u : ℝ) : invCdfRank hn p u ≤ invCdfRank hn q u := by
  rw [Fin.le_def, invCdfRank_def, invCdfRank_def]
  exact card_le_card fun k hk ↦ mem_filter.mpr
    ⟨(mem_filter.mp hk).1, lt_of_le_of_lt (hpq.le k) (mem_filter.mp hk).2⟩

/-- Threshold characterization on $[0, 1]$: `invCdfRank hn p u ≤ r ↔ u ≤ prefixSum (r.1 + 1) p`. -/
theorem invCdfRank_le_iff_of_mem_Icc {n : ℕ} (hn : 0 < n) {p : Fin n → ℝ} (hp : IsProbVec p)
    {u : ℝ} (hu : u ∈ Set.Icc 0 1) (r : Fin n) :
    invCdfRank hn p u ≤ r ↔ u ≤ prefixSum (r.1 + 1) p := by
  have hps_mono : Monotone (fun k : ℕ ↦ prefixSum k p) := monotone_nat_of_le_succ fun k ↦ by
    by_cases hkn : k < n
    · rw [prefixSum_succ hkn]; linarith [hp.nonneg ⟨k, hkn⟩]
    · rw [prefixSum_of_le (by omega : n ≤ k), prefixSum_of_le (by omega : n ≤ k + 1)]
  rw [Fin.le_def, invCdfRank_def]
  rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt r.2) with hr_top | hr_lt
  · rw [show r.1 + 1 = n by omega, hr_top, prefixSum_of_le le_rfl, hp.sum_eq_one]
    exact ⟨fun _ ↦ hu.2, fun _ ↦ (card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)⟩
  · refine ⟨fun hle ↦ ?_, fun hule ↦ ?_⟩
    · by_contra hgt; push Not at hgt
      have hc := card_le_card (show Icc 1 (r.1 + 1) ⊆
          (Icc 1 (n - 1)).filter fun k ↦ prefixSum k p < u from fun k hk ↦ by
        obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hk1, by omega⟩, lt_of_le_of_lt (hps_mono hk2) hgt⟩)
      rw [Nat.card_Icc] at hc; omega
    · have hc := card_le_card (show ((Icc 1 (n - 1)).filter fun k ↦ prefixSum k p < u) ⊆
          Icc 1 r.1 from fun k hk ↦ by
        obtain ⟨hkI, hklt⟩ := mem_filter.mp hk; refine mem_Icc.mpr ⟨(mem_Icc.mp hkI).1, ?_⟩
        by_contra hkr; linarith [hps_mono (by omega : r.1 + 1 ≤ k)])
      rw [Nat.card_Icc] at hc; omega

private lemma measureReal_unif01Measure_invCdfRank_le {n : ℕ} (hn : 0 < n) {p : Fin n → ℝ}
    (hp : IsProbVec p) (r : Fin n) :
    unif01Measure.real {u | invCdfRank hn p u ≤ r} = prefixSum (r.1 + 1) p := by
  have hps_nn : 0 ≤ prefixSum (r.1 + 1) p := by
    rw [prefixSum_def]; exact sum_nonneg fun i _ ↦ hp.nonneg i
  have hps_le1 : prefixSum (r.1 + 1) p ≤ 1 := by
    rw [← hp.sum_eq_one, prefixSum_def]; exact sum_le_univ_sum_of_nonneg fun i ↦ hp.nonneg i
  have hm : MeasurableSet {u : ℝ | invCdfRank hn p u ≤ r} :=
    ((measurable_invCdfRank hn).comp (measurable_const.prodMk measurable_id)) measurableSet_Iic
  have hinter : {u : ℝ | invCdfRank hn p u ≤ r} ∩ Set.Icc 0 1 =
      Set.Icc 0 (prefixSum (r.1 + 1) p) := Set.ext fun u ↦
    ⟨fun ⟨hle, hu⟩ ↦ ⟨hu.1, (invCdfRank_le_iff_of_mem_Icc hn hp hu r).mp hle⟩,
      fun ⟨hu0, hule⟩ ↦ ⟨(invCdfRank_le_iff_of_mem_Icc hn hp ⟨hu0, hule.trans hps_le1⟩ r).mpr hule,
        hu0, hule.trans hps_le1⟩⟩
  rw [measureReal_def, unif01Measure_def, Measure.restrict_apply hm, hinter, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith), sub_zero]

/-- Exact marginal law: `unif01Measure.real {u | invCdfRank hn p u = r} = p r`. -/
theorem measureReal_unif01Measure_invCdfRank_eq {n : ℕ} (hn : 0 < n) {p : Fin n → ℝ}
    (hp : IsProbVec p) (r : Fin n) :
    unif01Measure.real {u | invCdfRank hn p u = r} = p r := by
  rcases Nat.eq_zero_or_pos r.1 with hr0 | hr_pos
  · have hr_eq : r = ⟨0, hn⟩ := Fin.ext hr0; subst hr_eq
    rw [show {u : ℝ | invCdfRank hn p u = ⟨0, hn⟩} = {u : ℝ | invCdfRank hn p u ≤ ⟨0, hn⟩} by
        ext u; simp [Fin.le_def, Fin.ext_iff],
      measureReal_unif01Measure_invCdfRank_le hn hp, prefixSum_succ hn, prefixSum_zero, zero_add]
  · let r₀ : Fin n := ⟨r.1 - 1, by omega⟩
    have hunion : {u : ℝ | invCdfRank hn p u ≤ r} =
        {u : ℝ | invCdfRank hn p u ≤ r₀} ∪ {u : ℝ | invCdfRank hn p u = r} := by
      ext u; simp only [Set.mem_union, Set.mem_ofPred_eq, Fin.le_def, Fin.ext_iff, r₀]; omega
    have hdisj : Disjoint {u : ℝ | invCdfRank hn p u ≤ r₀} {u : ℝ | invCdfRank hn p u = r} :=
      Set.disjoint_left.mpr fun u h1 h2 ↦ by
        simp only [Set.mem_ofPred_eq, Fin.le_def, Fin.ext_iff, r₀] at h1 h2; omega
    have hm : MeasurableSet {u : ℝ | invCdfRank hn p u = r} :=
      ((measurable_invCdfRank hn).comp (measurable_const.prodMk measurable_id))
        (measurableSet_singleton r)
    have hmr := measureReal_unif01Measure_invCdfRank_le hn hp r
    rw [hunion, measureReal_union hdisj hm, measureReal_unif01Measure_invCdfRank_le hn hp r₀,
      show r₀.1 + 1 = r.1 from Nat.sub_add_cancel hr_pos, prefixSum_succ r.2] at hmr
    linarith

end InvCdf

/-! ### 2. Measurability of Ranks, Normalized Loads, and Potentials -/

section Measurability

lemma card_perm_val_lt {n k : ℕ} (hk : k ≤ n) (τ : Equiv.Perm (Fin n)) :
    (univ.filter fun i : Fin n ↦ (τ i).1 < k).card = k := by
  have hm : (univ.filter fun i : Fin n ↦ (τ i).1 < k) =
      (univ.filter fun r : Fin n ↦ r.1 < k).map τ.symm.toEmbedding := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_map]
    exact ⟨fun hi ↦ ⟨τ i, hi, Equiv.symm_apply_apply _ _⟩,
      fun ⟨r, hr, hri⟩ ↦ by simpa [← hri] using hr⟩
  rw [hm, card_map, card_filter_val_lt hk]

private lemma measurableSet_binRank_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurableSet {x : Fin n → ℝ | binRank x = σ} := by
  have hchar : {x : Fin n → ℝ | binRank x = σ} =
      ⋂ i : Fin n, ⋂ j : Fin n,
        {x : Fin n → ℝ | (x j < x i ∨ (x i = x j ∧ i ≤ j)) ↔ σ i ≤ σ j} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter, ← binRank_le_iff]
    refine ⟨fun h i j ↦ by rw [h], fun h ↦ ?_⟩; ext i
    rw [← card_perm_val_lt (binRank x i).2.le (binRank x), ← card_perm_val_lt (σ i).2.le σ]
    congr 1; ext j; simp only [mem_filter, mem_univ, true_and]
    rw [← Fin.lt_def, ← Fin.lt_def, ← not_le, ← not_le]; exact not_congr (h i j)
  rw [hchar]; refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
  have hbase : MeasurableSet {x : Fin n → ℝ | x j < x i ∨ (x i = x j ∧ i ≤ j)} :=
    (measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)).union
      ((measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).inter
        (MeasurableSet.const (i ≤ j)))
  by_cases hσ : σ i ≤ σ j <;> [convert hbase using 1; convert hbase.compl using 1] <;>
    (ext x; simp [hσ])

theorem measurable_of_binRank_cases {n : ℕ} {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {f : X → Fin n → ℝ} (hf : Measurable f)
    {g : Equiv.Perm (Fin n) → X → Y} (hg : ∀ σ, Measurable (g σ)) :
    Measurable (fun x ↦ g (binRank (f x)) x) := fun U hU ↦ by
  rw [show (fun x ↦ g (binRank (f x)) x) ⁻¹' U =
      ⋃ σ : Equiv.Perm (Fin n), (f ⁻¹' {z | binRank z = σ}) ∩ (g σ ⁻¹' U) by
    ext x; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun hx ↦ ⟨binRank (f x), rfl, hx⟩, fun ⟨σ, hσ, hx⟩ ↦ hσ ▸ hx⟩]
  exact MeasurableSet.iUnion fun σ ↦ (hf (measurableSet_binRank_eq σ)).inter (hg σ hU)

@[fun_prop] theorem measurable_binRank_apply {n : ℕ} (i : Fin n) :
    Measurable (fun x : Fin n → ℝ ↦ binRank x i) :=
  measurable_of_binRank_cases measurable_id (g := fun σ _ ↦ σ i) fun _ ↦ measurable_const

@[fun_prop] theorem measurable_binRank_symm_apply {n : ℕ} (r : Fin n) :
    Measurable (fun x : Fin n → ℝ ↦ (binRank x).symm r) :=
  measurable_of_binRank_cases measurable_id (g := fun σ _ ↦ σ.symm r) fun _ ↦ measurable_const

@[fun_prop] theorem measurable_normLoad {n : ℕ} :
    Measurable (normLoad : (Fin n → ℝ) → Fin n → ℝ) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_; simp only [normLoad_apply, totalWeight_def]; fun_prop

@[fun_prop] theorem measurable_sortedNormLoad {n : ℕ} :
    Measurable (sortedNormLoad : (Fin n → ℝ) → Fin n → ℝ) := by
  rw [show (sortedNormLoad : (Fin n → ℝ) → Fin n → ℝ) =
      fun x r ↦ normLoad x ((binRank x).symm r) by ext x r; exact (normLoad_binRank_symm x r).symm]
  exact measurable_of_binRank_cases measurable_id (g := fun σ x r ↦ normLoad x (σ.symm r)) fun σ ↦
    measurable_pi_iff.mpr fun r ↦ (measurable_pi_apply (σ.symm r)).comp measurable_normLoad

@[fun_prop] theorem measurable_chooseLighterHigherIndex {n : ℕ} :
    Measurable (fun p : (Fin n → ℝ) × Fin n × Fin n ↦
      chooseLighterHigherIndex p.1 p.2.1 p.2.2) := by
  rw [show (fun p : (Fin n → ℝ) × Fin n × Fin n ↦ chooseLighterHigherIndex p.1 p.2.1 p.2.2) =
      fun p ↦ (binRank p.1).symm (max (binRank p.1 p.2.1) (binRank p.1 p.2.2)) by
    funext p
    exact (binRank p.1).injective ((binRank_chooseLighterHigherIndex p.1 p.2.1 p.2.2).trans
      ((binRank p.1).apply_symm_apply _).symm)]
  exact measurable_of_binRank_cases measurable_fst
    (g := fun σ (p : (Fin n → ℝ) × Fin n × Fin n) ↦ σ.symm (max (σ p.2.1) (σ p.2.2))) fun σ ↦
      (measurable_to_countable' (f := fun ab : Fin n × Fin n ↦ σ.symm (max (σ ab.1) (σ ab.2)))
        fun _ ↦ MeasurableSet.of_discrete).comp measurable_snd

@[fun_prop] theorem measurable_overloadPot {n : ℕ} (γ : ℝ) :
    Measurable (overloadPot γ : (Fin n → ℝ) → ℝ) := by
  change Measurable fun x ↦ overloadPot γ x; simp_rw [overloadPot_def, overloadPotBin_apply]
  fun_prop

@[fun_prop] theorem measurable_underloadPot {n : ℕ} (γ : ℝ) :
    Measurable (underloadPot γ : (Fin n → ℝ) → ℝ) := by
  change Measurable fun x ↦ underloadPot γ x; simp_rw [underloadPot_def, underloadPotBin_apply]
  fun_prop

@[fun_prop] theorem measurable_coshPot {n : ℕ} (γ : ℝ) :
    Measurable (coshPot γ : (Fin n → ℝ) → ℝ) := by
  change Measurable fun x : Fin n → ℝ ↦ coshPot γ x; simp_rw [coshPot_def]; fun_prop

@[fun_prop] theorem measurable_allocGap {n : ℕ} : Measurable (allocGap : (Fin n → ℝ) → ℝ) := by
  rw [funext allocGap_def]; split_ifs with hn
  · exact (measurable_pi_apply ⟨0, hn⟩).comp measurable_sortedNormLoad
  · exact measurable_const

@[fun_prop] theorem measurable_maxAbsNormLoad {n : ℕ} :
    Measurable (maxAbsNormLoad : (Fin n → ℝ) → ℝ) := by
  rw [funext maxAbsNormLoad_def]; split_ifs with hn
  · refine measurable_of_Iic fun c ↦ ?_
    rw [show (fun x : Fin n → ℝ ↦ univ.sup' ⟨⟨0, hn⟩, mem_univ _⟩ (fun i ↦ |sortedNormLoad x i|))
        ⁻¹' Set.Iic c = ⋂ i : Fin n, (fun x : Fin n → ℝ ↦ |sortedNormLoad x i|) ⁻¹' Set.Iic c by
      ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iInter]
      exact ⟨fun h i ↦ (le_sup' (fun j ↦ |sortedNormLoad x j|) (mem_univ i)).trans h,
        fun h ↦ sup'_le _ _ fun i _ ↦ h i⟩]
    exact MeasurableSet.iInter fun i ↦
      (by fun_prop : Measurable fun x ↦ |sortedNormLoad x i|) measurableSet_Iic
  · exact measurable_const

theorem measurable_function_update_add {n : ℕ} :
    Measurable fun q : (Fin n → ℝ) × Fin n × ℝ ↦ Function.update q.1 q.2.1 (q.1 q.2.1 + q.2.2) := by
  classical
  refine measurable_pi_iff.mpr fun j ↦ ?_
  rw [show (fun q : (Fin n → ℝ) × Fin n × ℝ ↦ Function.update q.1 q.2.1 (q.1 q.2.1 + q.2.2) j) =
      fun q ↦ if q.2.1 = j then q.1 j + q.2.2 else q.1 j by
    ext ⟨x, i, w⟩; by_cases hji : j = i <;> [subst hji; skip] <;>
      simp [Function.update_of_ne, *, Ne.symm]]
  exact Measurable.ite ((measurable_fst.comp measurable_snd) (measurableSet_singleton j))
    (((measurable_pi_apply j).comp measurable_fst).add (measurable_snd.comp measurable_snd))
    ((measurable_pi_apply j).comp measurable_fst)

end Measurability

/-! ### 3. General Probability-Vector Sequential and Random Tie-Breaking Trajectories -/

section SeqAndTieBreak

/-- General single-ball weighted trajectory on `iidMeasure (κ.prod μ)`. -/
noncomputable def singleBallWeightedTraj {n : ℕ} {E₀ : Type*}
    (selectBin : ℕ → (Fin n → ℝ) → E₀ → Fin n) : ℕ → (ℕ → E₀ × ℝ) → Fin n → ℝ :=
  iidTraj (0 : Fin n → ℝ) fun t x ew ↦
    Function.update x (selectBin t x ew.1) (x (selectBin t x ew.1) + ew.2)

lemma singleBallWeightedTraj_def {n : ℕ} {E₀ : Type*}
    (selectBin : ℕ → (Fin n → ℝ) → E₀ → Fin n) :
    singleBallWeightedTraj selectBin =
      iidTraj (0 : Fin n → ℝ) fun t x ew ↦
        Function.update x (selectBin t x ew.1) (x (selectBin t x ew.1) + ew.2) := by rfl

theorem adapted_singleBallWeightedTraj {n : ℕ} {E₀ : Type*} [MeasurableSpace E₀]
    {selectBin : ℕ → (Fin n → ℝ) → E₀ → Fin n}
    (hsel : ∀ t, Measurable (Function.uncurry (selectBin t))) :
    Adapted (iidFiltration (E₀ × ℝ)) (singleBallWeightedTraj selectBin) := by
  rw [singleBallWeightedTraj_def]; refine adapted_iidTraj 0 fun t ↦ ?_
  exact measurable_function_update_add.comp (measurable_fst.prodMk
    (((hsel t).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_snd)))

/-- **General weighted sequential process** driven by `pStep` via `invCdfRank`. -/
noncomputable def seqWeightedTraj {n : ℕ} (hn : 0 < n)
    (pStep : ℕ → (Fin n → ℝ) → Fin n → ℝ) : ℕ → (ℕ → ℝ × ℝ) → Fin n → ℝ :=
  singleBallWeightedTraj fun t x u ↦ (binRank x).symm (invCdfRank hn (pStep t x) u)

theorem adapted_seqWeightedTraj {n : ℕ} (hn : 0 < n)
    {pStep : ℕ → (Fin n → ℝ) → Fin n → ℝ} (hp : ∀ t, Measurable (pStep t)) :
    Adapted (iidFiltration (ℝ × ℝ)) (seqWeightedTraj hn pStep) :=
  adapted_singleBallWeightedTraj fun t ↦
    measurable_of_binRank_cases measurable_fst
      (g := fun σ (pu : (Fin n → ℝ) × ℝ) ↦ σ.symm (invCdfRank hn (pStep t pu.1) pu.2)) fun σ ↦
        (measurable_to_countable' (f := σ.symm) fun _ ↦ MeasurableSet.of_discrete).comp
          ((measurable_invCdfRank hn).comp (((hp t).comp measurable_fst).prodMk measurable_snd))

theorem rankProb_seqWeighted {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) {p : Fin n → ℝ}
    (hp : IsProbVec p) (r : Fin n) :
    unif01Measure.real {u | binRank x ((binRank x).symm (invCdfRank hn p u)) = r} = p r := by
  simpa using measureReal_unif01Measure_invCdfRank_eq hn hp r

/-- Uniform probability vector over the equal-load equivalence class of rank $r$ in $x$. -/
noncomputable def equalLoadUnifProbVec {n : ℕ} (x : Fin n → ℝ) (r : Fin n) : Fin n → ℝ :=
  let S := univ.filter fun s : Fin n ↦ sortedNormLoad x s = sortedNormLoad x r
  fun s ↦ if s ∈ S then 1 / (S.card : ℝ) else 0

lemma isProbVec_equalLoadUnifProbVec {n : ℕ} (x : Fin n → ℝ) (r : Fin n) :
    IsProbVec (equalLoadUnifProbVec x r) := by
  let S := univ.filter fun s : Fin n ↦ sortedNormLoad x s = sortedNormLoad x r
  have hrS : r ∈ S := mem_filter.mpr ⟨mem_univ r, rfl⟩
  have hpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨r, hrS⟩)
  rw [isProbVec_iff]; refine ⟨fun s ↦ ?_, ?_⟩
  · dsimp only [equalLoadUnifProbVec]; split_ifs
    · exact ⟨by positivity,
        (div_le_one hpos).mpr (Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨r, hrS⟩))⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · dsimp only [equalLoadUnifProbVec]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
      mul_one_div_cancel hpos.ne']

private lemma measurable_equalLoadUnifProbVec {n : ℕ} :
    Measurable (fun xr : (Fin n → ℝ) × Fin n ↦ equalLoadUnifProbVec xr.1 xr.2) := by
  have hms : ∀ q r : Fin n,
      MeasurableSet {z : Fin n → ℝ | sortedNormLoad z q = sortedNormLoad z r} := fun q r ↦
    measurableSet_eq_fun ((measurable_pi_apply q).comp measurable_sortedNormLoad)
      ((measurable_pi_apply r).comp measurable_sortedNormLoad)
  have hfix : ∀ r s : Fin n, Measurable (fun z : Fin n → ℝ ↦ equalLoadUnifProbVec z r s) :=
    fun r s ↦ by
      dsimp only [equalLoadUnifProbVec]
      have hc : Measurable (fun z : Fin n → ℝ ↦
          ((univ.filter fun q : Fin n ↦ sortedNormLoad z q = sortedNormLoad z r).card : ℝ)) := by
        simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        exact Finset.measurable_sum univ fun q _ ↦
          Measurable.ite (hms q r) measurable_const measurable_const
      exact Measurable.ite (by simpa [mem_filter] using hms s r) (measurable_const.div hc)
        measurable_const
  refine measurable_pi_iff.mpr fun s ↦ ?_
  rw [show (fun xr : (Fin n → ℝ) × Fin n ↦ equalLoadUnifProbVec xr.1 xr.2 s) =
      fun xr ↦ ∑ r : Fin n, if xr.2 = r then equalLoadUnifProbVec xr.1 r s else 0 by ext; simp]
  exact Finset.measurable_sum univ fun r _ ↦ Measurable.ite
    (measurable_snd (measurableSet_singleton r)) ((hfix r s).comp measurable_fst) measurable_const

/-- **Random tie-breaking sequential process**. -/
noncomputable def tieBreakTraj {n : ℕ} (hn : 0 < n)
    (pStep : ℕ → (Fin n → ℝ) → Fin n → ℝ) : ℕ → (ℕ → (ℝ × ℝ) × ℝ) → Fin n → ℝ :=
  singleBallWeightedTraj fun t x uv ↦
    (binRank x).symm (invCdfRank hn (equalLoadUnifProbVec x (invCdfRank hn (pStep t x) uv.1)) uv.2)

theorem adapted_tieBreakTraj {n : ℕ} (hn : 0 < n)
    {pStep : ℕ → (Fin n → ℝ) → Fin n → ℝ} (hp : ∀ t, Measurable (pStep t)) :
    Adapted (iidFiltration ((ℝ × ℝ) × ℝ)) (tieBreakTraj hn pStep) := by
  refine adapted_singleBallWeightedTraj fun t ↦ measurable_of_binRank_cases measurable_fst
    (g := fun σ (q : (Fin n → ℝ) × ℝ × ℝ) ↦
      σ.symm (invCdfRank hn (equalLoadUnifProbVec q.1 (invCdfRank hn (pStep t q.1) q.2.1)) q.2.2))
    fun σ ↦ ?_
  have hr1 : Measurable (fun q : (Fin n → ℝ) × ℝ × ℝ ↦ invCdfRank hn (pStep t q.1) q.2.1) :=
    (measurable_invCdfRank hn).comp
      (((hp t).comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  exact (measurable_to_countable' (f := σ.symm) fun _ ↦ MeasurableSet.of_discrete).comp
    ((measurable_invCdfRank hn).comp
      ((measurable_equalLoadUnifProbVec.comp (measurable_fst.prodMk hr1)).prodMk
        (measurable_snd.comp measurable_snd)))

theorem rankProb_tieBreak {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) {p : Fin n → ℝ}
    (hp : IsProbVec p) (r₀ : Fin n) :
    (unif01Measure.prod unif01Measure).real
      {uv : ℝ × ℝ | binRank x ((binRank x).symm
        (invCdfRank hn (equalLoadUnifProbVec x (invCdfRank hn p uv.1)) uv.2)) = r₀} =
      tieBreakAvgProbVec x p r₀ := by
  let A : Set (ℝ × ℝ) :=
    {uv | invCdfRank hn (equalLoadUnifProbVec x (invCdfRank hn p uv.1)) uv.2 = r₀}
  have hA : MeasurableSet A := ((measurable_invCdfRank hn).comp
    ((measurable_equalLoadUnifProbVec.comp (measurable_const.prodMk
      ((measurable_invCdfRank hn).comp (measurable_const.prodMk measurable_fst)))).prodMk
      measurable_snd)) (measurableSet_singleton r₀)
  rw [show {uv : ℝ × ℝ | binRank x ((binRank x).symm
      (invCdfRank hn (equalLoadUnifProbVec x (invCdfRank hn p uv.1)) uv.2)) = r₀} = A by
      ext uv; simp [A], ← integral_indicator_one hA,
    integral_prod (f := A.indicator 1) ((integrable_const (1 : ℝ)).indicator hA)]
  have hin : ∀ u : ℝ, ∫ v, A.indicator 1 (u, v) ∂unif01Measure =
      equalLoadUnifProbVec x (invCdfRank hn p u) r₀ := fun u ↦ by
    let r := invCdfRank hn p u
    have hB : MeasurableSet {v : ℝ | invCdfRank hn (equalLoadUnifProbVec x r) v = r₀} :=
      ((measurable_invCdfRank hn).comp (measurable_const.prodMk measurable_id))
        (measurableSet_singleton r₀)
    rw [show (fun v : ℝ ↦ A.indicator (1 : ℝ × ℝ → ℝ) (u, v)) =
        ({v : ℝ | invCdfRank hn (equalLoadUnifProbVec x r) v = r₀}).indicator 1 by
        ext v; simp [A, r, Set.indicator_apply], integral_indicator_one hB,
      measureReal_unif01Measure_invCdfRank_eq hn (isProbVec_equalLoadUnifProbVec x r) r₀]
  simp_rw [hin]
  have hm : ∀ r : Fin n, MeasurableSet {u' : ℝ | invCdfRank hn p u' = r} := fun r ↦
    ((measurable_invCdfRank hn).comp (measurable_const.prodMk measurable_id))
      (measurableSet_singleton r)
  rw [show (fun u : ℝ ↦ equalLoadUnifProbVec x (invCdfRank hn p u) r₀) =
      fun u ↦ ∑ r : Fin n, ({u' : ℝ | invCdfRank hn p u' = r}).indicator
        (fun _ ↦ equalLoadUnifProbVec x r r₀) u by ext u; simp [Set.indicator_apply],
    integral_finsetSum univ fun r _ ↦ (integrable_const _).indicator (hm r),
    tieBreakAvgProbVec_apply, sum_div, sum_filter]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [integral_indicator_const _ (hm r), smul_eq_mul,
    measureReal_unif01Measure_invCdfRank_eq hn hp r]
  dsimp only [equalLoadUnifProbVec]
  by_cases hrr₀ : sortedNormLoad x r = sortedNormLoad x r₀
  · rw [ite_eq_left (mem_filter.mpr ⟨mem_univ r₀, hrr₀.symm⟩), ite_eq_left hrr₀,
      show (univ.filter fun s : Fin n ↦ sortedNormLoad x s = sortedNormLoad x r) =
        univ.filter fun s : Fin n ↦ sortedNormLoad x s = sortedNormLoad x r₀ by ext s; simp [hrr₀],
      mul_one_div]
  · rw [ite_eq_right (by simp [Ne.symm hrr₀]), ite_eq_right hrr₀, mul_zero]

end SeqAndTieBreak

/-! ### 4. Integer Sorted-Increment Majorization & Pathwise Process Coupling -/

section MajorizationCoupling

/-- If `PrefixMajorizes (sortedNormLoad x) (sortedNormLoad y)`, then `allocGap y ≤ allocGap x`. -/
theorem allocGap_le_of_prefixMajorizes {n : ℕ} {x y : Fin n → ℝ}
    (hxy : PrefixMajorizes (sortedNormLoad x) (sortedNormLoad y)) : allocGap y ≤ allocGap x := by
  by_cases hn : 0 < n
  · have h1 := hxy.le 1
    rw [prefixSum_succ hn, prefixSum_succ hn, prefixSum_zero, prefixSum_zero, zero_add,
      zero_add] at h1
    simpa [allocGap_of_pos hn] using h1
  · simp [allocGap_def, hn]

/-- Minimum normalized-load comparison under `PrefixMajorizes`. -/
theorem sortedNormLoad_last_le_of_prefixMajorizes {n : ℕ} (hn : 0 < n) {x y : Fin n → ℝ}
    (hxy : PrefixMajorizes (sortedNormLoad x) (sortedNormLoad y)) :
    sortedNormLoad x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ≤
      sortedNormLoad y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
  have hlt : n - 1 < n := Nat.sub_lt hn zero_lt_one
  have hsum : ∀ z : Fin n → ℝ, prefixSum (n - 1) (sortedNormLoad z) +
      sortedNormLoad z ⟨n - 1, hlt⟩ = 0 := fun z ↦ by
    rw [← prefixSum_succ hlt, Nat.sub_add_cancel hn, prefixSum_of_le le_rfl, sum_sortedNormLoad hn]
  linarith [hsum x, hsum y, hxy.le (n - 1)]

/-- Two-sided bound: `PrefixMajorizes` implies `maxAbsNormLoad y ≤ maxAbsNormLoad x`. -/
theorem maxAbsNormLoad_le_of_prefixMajorizes {n : ℕ} {x y : Fin n → ℝ}
    (hxy : PrefixMajorizes (sortedNormLoad x) (sortedNormLoad y)) :
    maxAbsNormLoad y ≤ maxAbsNormLoad x := by
  rw [maxAbsNormLoad_def]; split_ifs with hn
  · refine sup'_le _ _ fun r _ ↦ ?_
    let last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    have hhi : sortedNormLoad y r ≤ sortedNormLoad x ⟨0, hn⟩ :=
      (antitone_sortedNormLoad y (Fin.le_def.mpr (Nat.zero_le r.1))).trans
        (by simpa [allocGap_of_pos hn] using allocGap_le_of_prefixMajorizes hxy)
    have hlo : sortedNormLoad x last ≤ sortedNormLoad y r :=
      (sortedNormLoad_last_le_of_prefixMajorizes hn hxy).trans
        (antitone_sortedNormLoad y (Fin.le_def.mpr (Nat.le_sub_one_of_lt r.2)))
    have h0 := abs_sortedNormLoad_le_maxAbsNormLoad x ⟨0, hn⟩
    have hlast := abs_sortedNormLoad_le_maxAbsNormLoad x last
    rw [abs_le] at h0 hlast ⊢; exact ⟨by linarith, by linarith⟩
  · exact maxAbsNormLoad_nonneg x

/-- **Integer sorted-increment majorization**: incrementing antitone integer vectors `u, v` at
ranks `r_p ≤ r_q` and sorting preserves `PrefixMajorizes`. -/
theorem decSort_update_add_one_prefixMajorizes {n : ℕ} {u v : Fin n → ℤ}
    (hu : Antitone u) (hv : Antitone v)
    (huv : PrefixMajorizes (fun i ↦ (u i : ℝ)) (fun i ↦ (v i : ℝ)))
    {r_p r_q : Fin n} (hr : r_p ≤ r_q) :
    PrefixMajorizes (decSort (fun i : Fin n ↦ ((Function.update u r_p (u r_p + 1) i : ℤ) : ℝ)))
      (decSort (fun i : Fin n ↦ ((Function.update v r_q (v r_q + 1) i : ℤ) : ℝ))) := by
  classical
  let blockStart : (Fin n → ℤ) → Fin n → Fin n := fun w r ↦
    (univ.filter fun j : Fin n ↦ w j = w r).min' ⟨r, mem_filter.mpr ⟨mem_univ r, rfl⟩⟩
  have hbs_spec : ∀ (w : Fin n → ℤ) (hw : Antitone w) (r : Fin n),
      blockStart w r ≤ r ∧ w (blockStart w r) = w r ∧
        (∀ i : Fin n, i < blockStart w r → w r + 1 ≤ w i) ∧
        decSort (fun i : Fin n ↦ ((Function.update w r (w r + 1) i : ℤ) : ℝ)) =
          fun i ↦ ((Function.update w (blockStart w r) (w (blockStart w r) + 1) i : ℤ) : ℝ) := by
    intro w hw r; let F := univ.filter fun j : Fin n ↦ w j = w r; set s := blockStart w r
    have hs_eq : w s = w r := (mem_filter.mp (min'_mem F ⟨r, mem_filter.mpr ⟨mem_univ r, rfl⟩⟩)).2
    have hs_le : s ≤ r := min'_le F r (mem_filter.mpr ⟨mem_univ r, rfl⟩)
    have hs_lt : ∀ i : Fin n, i < s → w r + 1 ≤ w i := fun i hi ↦ by
      have hne : w i ≠ w r := fun heq ↦
        not_le.mpr hi (min'_le F i (mem_filter.mpr ⟨mem_univ i, heq⟩))
      have := hs_eq ▸ hw hi.le; omega
    have hanti_upd : Antitone (fun i : Fin n ↦ ((Function.update w s (w s + 1) i : ℤ) : ℝ)) := by
      intro i j hij; dsimp only; refine Int.cast_le.mpr ?_
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · by_cases hjs : j = s
        · subst hjs; rw [Function.update_self, Function.update_of_ne hlt.ne, hs_eq]
          exact hs_lt i hlt
        · by_cases his : i = s
          · subst his; rw [Function.update_self, Function.update_of_ne hjs]; linarith [hw hij]
          · rw [Function.update_of_ne hjs, Function.update_of_ne his]; exact hw hij
    refine ⟨hs_le, hs_eq, hs_lt, ?_⟩
    rw [← decSort_comp_perm _ (Equiv.swap s r), show
        (fun i : Fin n ↦ ((Function.update w r (w r + 1) i : ℤ) : ℝ)) ∘ Equiv.swap s r =
          fun i ↦ ((Function.update w s (w s + 1) i : ℤ) : ℝ) by
      ext k; dsimp only [Function.comp_apply]
      by_cases hks : k = s
      · subst hks; simp [hs_eq]
      · by_cases hkr : k = r
        · subst hkr; rw [Equiv.swap_apply_right, Function.update_of_ne hks,
            Function.update_of_ne (Ne.symm hks), hs_eq]
        · rw [Equiv.swap_apply_of_ne_of_ne hks hkr, Function.update_of_ne hkr,
            Function.update_of_ne hks], decSort_eq_self_of_antitone hanti_upd]
  obtain ⟨hsp_le, hsp_eq, hsp_lt, hdec_u⟩ := hbs_spec u hu r_p
  obtain ⟨_, hsq_eq, _, hdec_v⟩ := hbs_spec v hv r_q
  set sp := blockStart u r_p; set sq := blockStart v r_q
  have hsp_rq : sp.1 ≤ r_q.1 := Fin.le_def.mp (hsp_le.trans hr)
  rw [hdec_u, hdec_v, prefixMajorizes_iff]; intro k
  have hSuv : ∀ m : ℕ, (∑ i : Fin n with i.1 < m, v i) ≤ ∑ i : Fin n with i.1 < m, u i :=
    fun m ↦ by have h := huv.le m; simp only [prefixSum_def, ← Int.cast_sum] at h; exact_mod_cast h
  have hps_upd : ∀ (w : Fin n → ℤ) (s : Fin n),
      prefixSum k (fun i : Fin n ↦ ((Function.update w s (w s + 1) i : ℤ) : ℝ)) =
        (((∑ i : Fin n with i.1 < k, w i) + if s.1 < k then 1 else 0 : ℤ) : ℝ) := fun w s ↦ by
    rw [prefixSum_def, ← Int.cast_sum]; congr 1
    rw [show (∑ i : Fin n with i.1 < k, Function.update w s (w s + 1) i) =
        ∑ i : Fin n with i.1 < k, (w i + if i = s then 1 else 0) from sum_congr rfl fun j _ ↦ by
      by_cases hjs : j = s <;> [subst hjs; skip] <;> simp [Function.update_of_ne, *]]
    simp [sum_add_distrib]
  rw [hps_upd u sp, hps_upd v sq]; refine Int.cast_le.mpr ?_
  by_cases hsq_k : sq.1 < k
  · by_cases hsp_k : sp.1 < k
    · rw [ite_eq_left hsq_k, ite_eq_left hsp_k]; linarith [hSuv k]
    · have hk_le_sp : k ≤ sp.1 := not_lt.mp hsp_k
      rw [ite_eq_left hsq_k, ite_eq_right hsp_k, add_zero]
      rcases lt_or_eq_of_le (hSuv k) with hstrict | heq
      · exact Int.add_one_le_iff.mpr hstrict
      · exfalso
        have hk_pos : 0 < k := (Nat.zero_le sq.1).trans_lt hsq_k
        have hk_lt : k - 1 < n :=
          lt_of_lt_of_le (Nat.sub_lt hk_pos zero_lt_one) (hk_le_sp.trans sp.2.le)
        let km1 : Fin n := ⟨k - 1, hk_lt⟩
        have hu_km1_le : u km1 ≤ v km1 := by
          have h1 := huv.le (k - 1)
          have h2 : prefixSum k (fun i ↦ (v i : ℝ)) = prefixSum k (fun i ↦ (u i : ℝ)) := by
            simp only [prefixSum_def, ← Int.cast_sum, heq]
          rw [show k = (k - 1) + 1 from (Nat.sub_add_cancel hk_pos).symm,
            prefixSum_succ hk_lt, prefixSum_succ hk_lt] at h2
          exact Int.cast_le.mp (show (u ⟨k - 1, hk_lt⟩ : ℝ) ≤ (v ⟨k - 1, hk_lt⟩ : ℝ) by linarith)
        have hv_const : ∀ j : Fin n, sq.1 ≤ j.1 → j.1 ≤ r_q.1 → v j = v r_q := fun j hj1 hj2 ↦
          le_antisymm (hsq_eq ▸ hv (Fin.le_def.mpr hj1)) (hv (Fin.le_def.mpr hj2))
        have hkm1_v : v km1 = v r_q :=
          hv_const km1 (by dsimp only [km1]; omega) (by dsimp only [km1]; omega)
        have hsp_strict : u sp < v r_q := by
          have := hsp_lt km1 (Fin.lt_def.mpr (by dsimp only [km1]; omega)); omega
        let T := univ.filter fun j : Fin n ↦ k ≤ j.1 ∧ j.1 ≤ sp.1
        have hT_lt : ∑ j ∈ T, u j < ∑ j ∈ T, v j := sum_lt_sum
          (fun j hj ↦ by
            obtain ⟨_, hjk, hjsp⟩ := mem_filter.mp hj
            have huj : u j ≤ u km1 := hu (Fin.le_def.mpr (by dsimp only [km1]; omega))
            have hvj : v j = v r_q := hv_const j (by omega) (by omega)
            omega)
          ⟨sp, mem_filter.mpr ⟨mem_univ sp, hk_le_sp, le_rfl⟩,
            (hv_const sp (by omega) hsp_rq).symm ▸ hsp_strict⟩
        have hsplit : ∀ w : Fin n → ℤ, (∑ i : Fin n with i.1 < sp.1 + 1, w i) =
            (∑ i : Fin n with i.1 < k, w i) + ∑ j ∈ T, w j := fun w ↦ by
          rw [show (univ.filter fun i : Fin n ↦ i.1 < sp.1 + 1) =
              (univ.filter fun i : Fin n ↦ i.1 < k) ∪ T by
              ext i; simp only [T, mem_union, mem_filter, mem_univ, true_and]; omega,
            sum_union (disjoint_left.mpr fun i h1 h2 ↦ by
              simp only [T, mem_filter, mem_univ, true_and] at h1 h2; omega)]
        have hcontra := hSuv (sp.1 + 1); rw [hsplit u, hsplit v] at hcontra; linarith
  · rw [ite_eq_right hsq_k, add_zero]
    by_cases hsp_k : sp.1 < k
    · rw [ite_eq_left hsp_k]; linarith [hSuv k]
    · rw [ite_eq_right hsp_k, add_zero]; exact hSuv k

private lemma decSort_add_const {n : ℕ} (f : Fin n → ℝ) (c : ℝ) :
    decSort (fun i ↦ f i + c) = fun i ↦ decSort f i + c := by
  rw [← decSort_comp_perm _ (Tuple.sortDesc f),
    show (fun i ↦ f i + c) ∘ Tuple.sortDesc f = fun i ↦ decSort f i + c by
      ext i; simp [decSort_eq_comp_sortDesc],
    decSort_eq_self_of_antitone fun _ _ hij ↦ by linarith [decSort_antitone f hij]]

private lemma prefixMajorizes_add_const_iff {n : ℕ} (a b : Fin n → ℝ) (c : ℝ) :
    PrefixMajorizes (fun i ↦ a i + c) (fun i ↦ b i + c) ↔ PrefixMajorizes a b := by
  simp only [prefixMajorizes_iff, prefixSum_def, sum_add_distrib, sum_const, nsmul_eq_mul,
    add_le_add_iff_right]

/-- Sorted-normalized-load majorization step for integer raw load vectors of equal total weight. -/
theorem sortedNormLoad_update_add_one_prefixMajorizes {n : ℕ} {xInt yInt : Fin n → ℤ}
    (hsum : ∑ i, xInt i = ∑ i, yInt i)
    (hxy : PrefixMajorizes (sortedNormLoad (fun i ↦ (xInt i : ℝ)))
      (sortedNormLoad (fun i ↦ (yInt i : ℝ))))
    {r_p r_q : Fin n} (hr : r_p ≤ r_q) :
    PrefixMajorizes
      (sortedNormLoad (Function.update (fun i ↦ (xInt i : ℝ))
        ((binRank (fun i ↦ (xInt i : ℝ))).symm r_p)
        ((xInt ((binRank (fun i ↦ (xInt i : ℝ))).symm r_p) : ℝ) + 1)))
      (sortedNormLoad (Function.update (fun i ↦ (yInt i : ℝ))
        ((binRank (fun i ↦ (yInt i : ℝ))).symm r_q)
        ((yInt ((binRank (fun i ↦ (yInt i : ℝ))).symm r_q) : ℝ) + 1))) := by
  classical
  set x : Fin n → ℝ := fun i ↦ (xInt i : ℝ); set y : Fin n → ℝ := fun i ↦ (yInt i : ℝ)
  let W : ℝ := (∑ i, xInt i : ℤ)
  have hWx : totalWeight x = W := by simp [totalWeight_def, x, W]
  have hWy : totalWeight y = W := by simp [totalWeight_def, y, W, ← Int.cast_sum, hsum]
  have hsnl : ∀ (z : Fin n → ℝ) (c : ℝ), totalWeight z = c →
      sortedNormLoad z = fun i ↦ decSort z i + (-(c / (n : ℝ))) := fun z c hc ↦ by
    rw [sortedNormLoad_def, show normLoad z = fun i ↦ z i + (-(c / (n : ℝ))) by
      ext i; simp [normLoad_apply, hc, sub_eq_add_neg], decSort_add_const]
  rw [hsnl x W hWx, hsnl y W hWy, prefixMajorizes_add_const_iff,
    show decSort x = fun i ↦ ((xInt ∘ Tuple.sortDesc x) i : ℝ) by
      ext i; simp [decSort_eq_comp_sortDesc, x],
    show decSort y = fun i ↦ ((yInt ∘ Tuple.sortDesc y) i : ℝ) by
      ext i; simp [decSort_eq_comp_sortDesc, y]] at hxy
  have hupd_dec : ∀ (zInt : Fin n → ℤ) (r : Fin n),
      let z : Fin n → ℝ := fun i ↦ (zInt i : ℝ)
      let idx := (binRank z).symm r
      decSort (Function.update z idx ((zInt idx : ℝ) + 1)) =
        decSort (fun i : Fin n ↦
          ((Function.update (zInt ∘ Tuple.sortDesc z) r
            ((zInt ∘ Tuple.sortDesc z) r + 1) i : ℤ) : ℝ)) := by
    intro zInt r z idx; have hidx : idx = Tuple.sortDesc z r := by simp [idx, binRank_def]
    rw [← decSort_comp_perm (Function.update z idx ((zInt idx : ℝ) + 1)) (Tuple.sortDesc z)]
    congr 1; ext k; dsimp only [Function.comp_apply]
    by_cases hkr : k = r
    · subst hkr; simp [hidx, z]
    · simp [Function.update_of_ne (hidx ▸ (Tuple.sortDesc z).injective.ne hkr),
        Function.update_of_ne hkr, z]
  rw [hsnl _ (W + 1) (by simpa [x, hWx] using totalWeight_update_add x ((binRank x).symm r_p) 1),
    hsnl _ (W + 1) (by simpa [y, hWy] using totalWeight_update_add y ((binRank y).symm r_q) 1),
    prefixMajorizes_add_const_iff, hupd_dec xInt r_p, hupd_dec yInt r_q]
  exact decSort_update_add_one_prefixMajorizes
    (fun _ _ hij ↦ Int.cast_le.mp (Tuple.antitone_sortDesc x hij))
    (fun _ _ hij ↦ Int.cast_le.mp (Tuple.antitone_sortDesc y hij)) hxy hr

/-- **Unit-weight sequential trajectory** driven by `pStep` via `invCdfRank`. -/
noncomputable def unitSeqTraj {n : ℕ} (hn : 0 < n)
    (pStep : ℕ → (Fin n → ℝ) → Fin n → ℝ) : ℕ → (ℕ → ℝ) → Fin n → ℝ :=
  iidTraj 0 fun t x u ↦
    Function.update x ((binRank x).symm (invCdfRank hn (pStep t x) u))
      (x ((binRank x).symm (invCdfRank hn (pStep t x) u)) + 1)
lemma unitSeqTraj_def {n : ℕ} (hn : 0 < n) (pStep : ℕ → (Fin n → ℝ) → Fin n → ℝ) :
    unitSeqTraj hn pStep = iidTraj 0 fun t x u ↦
      Function.update x ((binRank x).symm (invCdfRank hn (pStep t x) u))
        (x ((binRank x).symm (invCdfRank hn (pStep t x) u)) + 1) := by rfl

@[simp, grind =] theorem unitSeqTraj_zero {n : ℕ} (hn : 0 < n)
    (pStep : ℕ → (Fin n → ℝ) → Fin n → ℝ) (ω : ℕ → ℝ) : unitSeqTraj hn pStep 0 ω = 0 := by
  simp [unitSeqTraj]

theorem unitSeqTraj_succ {n : ℕ} (hn : 0 < n) (pStep : ℕ → (Fin n → ℝ) → Fin n → ℝ)
    (t : ℕ) (ω : ℕ → ℝ) :
    unitSeqTraj hn pStep (t + 1) ω =
      let x := unitSeqTraj hn pStep t ω
      let i := (binRank x).symm (invCdfRank hn (pStep t x) (ω t))
      Function.update x i (x i + 1) := by dsimp only [unitSeqTraj]; rw [iidTraj_succ]

theorem adapted_unitSeqTraj {n : ℕ} (hn : 0 < n)
    {pStep : ℕ → (Fin n → ℝ) → Fin n → ℝ} (hp : ∀ t, Measurable (pStep t)) :
    Adapted (iidFiltration ℝ) (unitSeqTraj hn pStep) :=
  adapted_iidTraj 0 fun t ↦ measurable_function_update_add.comp (measurable_fst.prodMk
    ((measurable_of_binRank_cases measurable_fst
      (g := fun σ (pu : (Fin n → ℝ) × ℝ) ↦ σ.symm (invCdfRank hn (pStep t pu.1) pu.2)) fun σ ↦
        (measurable_to_countable' (f := σ.symm) fun _ ↦ MeasurableSet.of_discrete).comp
          ((measurable_invCdfRank hn).comp (((hp t).comp measurable_fst).prodMk measurable_snd))
      ).prodMk measurable_const))

/-- Equivalence of `unitSeqTraj` with `seqWeightedTraj` along constant-unit-weight paths. -/
theorem unitSeqTraj_eq_seqWeightedTraj {n : ℕ} (hn : 0 < n)
    (pStep : ℕ → (Fin n → ℝ) → Fin n → ℝ) (t : ℕ) (ω : ℕ → ℝ) :
    unitSeqTraj hn pStep t ω = seqWeightedTraj hn pStep t (fun s ↦ (ω s, 1)) := by
  induction t with
  | zero => simp [seqWeightedTraj, singleBallWeightedTraj_def]
  | succ t ih =>
    rw [unitSeqTraj_succ]; unfold seqWeightedTraj singleBallWeightedTraj at ih ⊢
    rw [iidTraj_succ, ← ih]

/-- **Pathwise Majorization Coupling Theorem**. -/
theorem prefixMajorizes_unitSeqTraj {n : ℕ} (hn : 0 < n)
    (pStep qStep : ℕ → (Fin n → ℝ) → Fin n → ℝ) (t : ℕ) (ω : ℕ → ℝ)
    (hmaj : ∀ s < t, PrefixMajorizes (pStep s (unitSeqTraj hn pStep s ω))
      (qStep s (unitSeqTraj hn qStep s ω))) :
    PrefixMajorizes (sortedNormLoad (unitSeqTraj hn pStep t ω))
      (sortedNormLoad (unitSeqTraj hn qStep t ω)) := by
  have hint_rep : ∀ (stepRule : ℕ → (Fin n → ℝ) → Fin n → ℝ) (m : ℕ), ∃ zInt : Fin n → ℤ,
      unitSeqTraj hn stepRule m ω = (fun i ↦ (zInt i : ℝ)) ∧ ∑ i, zInt i = (m : ℤ) := by
    intro stepRule m; induction m with
    | zero => exact ⟨0, by ext i; simp, by simp⟩
    | succ m ih =>
      obtain ⟨zInt, hz, hsum⟩ := ih
      let i := (binRank (unitSeqTraj hn stepRule m ω)).symm
        (invCdfRank hn (stepRule m (unitSeqTraj hn stepRule m ω)) (ω m))
      refine ⟨Function.update zInt i (zInt i + 1), ?_, ?_⟩
      · ext j; rw [unitSeqTraj_succ]
        change Function.update (unitSeqTraj hn stepRule m ω) i
            (unitSeqTraj hn stepRule m ω i + 1) j = _
        by_cases hji : j = i
        · subst hji; simp [hz]
        · rw [Function.update_of_ne hji, Function.update_of_ne hji, hz]
      · rw [← add_sum_erase univ _ (mem_univ i), Function.update_self,
          sum_congr rfl fun j hj ↦ Function.update_of_ne (mem_erase.mp hj).1 _ _]
        have : zInt i + ∑ x ∈ univ.erase i, zInt x = (m : ℤ) := by
          rwa [add_sum_erase univ zInt (mem_univ i)]
        omega
  induction t with
  | zero => simp
  | succ t ih =>
    have ih' := ih fun s hs ↦ hmaj s (Nat.lt_succ_of_lt hs)
    obtain ⟨xInt, hx, hsum_x⟩ := hint_rep pStep t; obtain ⟨yInt, hy, hsum_y⟩ := hint_rep qStep t
    have hr_le := invCdfRank_le_of_prefixMajorizes hn (hmaj t (Nat.lt_succ_self t)) (ω t)
    rw [unitSeqTraj_succ, unitSeqTraj_succ]; dsimp only; rw [hx, hy] at ih' hr_le ⊢
    exact sortedNormLoad_update_add_one_prefixMajorizes (hsum_x.trans hsum_y.symm) ih' hr_le

/-- Pathwise gap, minimum-load, and max-abs-load comparison. -/
theorem bounds_of_coupled_unitSeqTraj {n : ℕ} (hn : 0 < n)
    (pStep qStep : ℕ → (Fin n → ℝ) → Fin n → ℝ) (t : ℕ) (ω : ℕ → ℝ)
    (hmaj : ∀ s < t, PrefixMajorizes (pStep s (unitSeqTraj hn pStep s ω))
      (qStep s (unitSeqTraj hn qStep s ω))) :
    allocGap (unitSeqTraj hn qStep t ω) ≤ allocGap (unitSeqTraj hn pStep t ω) ∧
      sortedNormLoad (unitSeqTraj hn pStep t ω) ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ≤
        sortedNormLoad (unitSeqTraj hn qStep t ω) ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ∧
      maxAbsNormLoad (unitSeqTraj hn qStep t ω) ≤ maxAbsNormLoad (unitSeqTraj hn pStep t ω) := by
  have hp := prefixMajorizes_unitSeqTraj hn pStep qStep t ω hmaj
  exact ⟨allocGap_le_of_prefixMajorizes hp, sortedNormLoad_last_le_of_prefixMajorizes hn hp,
    maxAbsNormLoad_le_of_prefixMajorizes hp⟩

/-- Tail-probability stochastic-dominance transfer. -/
theorem measureReal_allocGap_le_unitSeqTraj {n : ℕ} (hn : 0 < n)
    {pStep qStep : ℕ → (Fin n → ℝ) → Fin n → ℝ}
    (hmaj : ∀ s x y, PrefixMajorizes (pStep s x) (qStep s y)) (t : ℕ) (B : ℝ) :
    (iidMeasure unif01Measure).real {ω | allocGap (unitSeqTraj hn pStep t ω) ≤ B} ≤
      (iidMeasure unif01Measure).real {ω | allocGap (unitSeqTraj hn qStep t ω) ≤ B} ∧
    (iidMeasure unif01Measure).real {ω | maxAbsNormLoad (unitSeqTraj hn pStep t ω) ≤ B} ≤
      (iidMeasure unif01Measure).real {ω | maxAbsNormLoad (unitSeqTraj hn qStep t ω) ≤ B} :=
  ⟨measureReal_mono fun ω hω ↦
      (bounds_of_coupled_unitSeqTraj hn pStep qStep t ω fun s _ ↦ hmaj s _ _).1.trans hω,
    measureReal_mono fun ω hω ↦
      (bounds_of_coupled_unitSeqTraj hn pStep qStep t ω fun s _ ↦ hmaj s _ _).2.2.trans hω⟩

/-- Canonical pathwise majorization coupling of any unit-weight `IsCondC1 δ ε` process `qStep`
against `worstCaseProbVec δ ε`. -/
theorem prefixMajorizes_worstCase_unitSeqTraj {n : ℕ} {δ ε : ℝ} (hgrid : IsGridQuantile n δ)
    {qStep : ℕ → (Fin n → ℝ) → Fin n → ℝ} (hq_prob : ∀ s y, IsProbVec (qStep s y))
    (hq_c1 : ∀ s y, IsCondC1 δ ε (qStep s y)) (t : ℕ) (ω : ℕ → ℝ) :
    let hn : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) hgrid.two_le_n
    let pWorst : ℕ → (Fin n → ℝ) → Fin n → ℝ := fun _ _ ↦ worstCaseProbVec δ ε
    PrefixMajorizes (sortedNormLoad (unitSeqTraj hn pWorst t ω))
      (sortedNormLoad (unitSeqTraj hn qStep t ω)) ∧
    allocGap (unitSeqTraj hn qStep t ω) ≤ allocGap (unitSeqTraj hn pWorst t ω) ∧
    maxAbsNormLoad (unitSeqTraj hn qStep t ω) ≤ maxAbsNormLoad (unitSeqTraj hn pWorst t ω) := by
  intro hn pWorst
  have hp := prefixMajorizes_unitSeqTraj hn pWorst qStep t ω fun s _ ↦
    prefixMajorizes_worstCaseProbVec_of_isCondC1 hgrid (hq_prob s _) (hq_c1 s _)
  exact ⟨hp, allocGap_le_of_prefixMajorizes hp, maxAbsNormLoad_le_of_prefixMajorizes hp⟩

end MajorizationCoupling

end Papers.arxiv_2308_11083
