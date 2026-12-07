module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.Defs.Filter

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Strict
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Lattice
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.IntermediateValue

/-!
# Parallel Gaussian Water-Filling Power Allocation and Capacity Optimality

This module formalizes the classical water-filling power allocation and sum-rate optimality theory
for parallel independent additive white Gaussian noise (AWGN) channels (Cover and Thomas,
*Elements of Information Theory*; Gallager, *Information Theory and Reliable Communication*).
Given a finite family of parallel subchannels indexed by `ι` with nonnegative channel power gains
`g : ι → ℝ`, common noise power `σSq > 0`, and total transmit power budget `P ≥ 0`:

1. **Water-filling allocation**: For a water level `c : ℝ`, each active subchannel (`0 < g i`)
   receives power `max (c - σSq / g i) 0`, while nonpositive-gain subchannels receive `0`
   (`waterfillAlloc`).
2. **Total allocated power**: `waterfillPowerSum g σSq c = ∑ i, waterfillAlloc g σSq c i` is
   nonnegative, vanishes for `c ≤ 0` when `0 < σSq`, is continuous and monotone in `c`, is
   strictly increasing on `{c | ∃ i, 0 < g i ∧ σSq / g i ≤ c}`, and diverges to `atTop` as
   `c → atTop` whenever at least one subchannel has positive gain.
3. **Water-level threshold**: Whenever `0 < σSq`, `0 < P`, and `∃ i, 0 < g i`, there exists a
   unique positive water level `c = waterfillThreshold g σSq P > 0` satisfying
   `waterfillPowerSum g σSq c = P`.
4. **Parallel Gaussian sum rate and global optimality**: For `parallelGaussianSumRate g σSq p =
   ∑ i, Real.logb 2 (1 + g i * p i / σSq)`, water-filling maximizes the sum rate over all
   nonnegative power allocations `p` with `∑ i, p i ≤ P`, and is the unique maximizer on all
   positive-gain coordinates `{i | 0 < g i}` when `0 < P`.
5. **Equal-power Jensen bound and high-SNR asymptotics**: Equal power allocation is bounded above
   by Jensen's inequality (with exact equality for constant gains), and as `P → atTop` with all
   gains positive, `waterfillThreshold g σSq P - (P + ∑ i, σSq / g i) / |ι| → 0`, each normalized
   share `waterfillAlloc g σSq (waterfillThreshold g σSq P) i / P → |ι|⁻¹`, and the rate gap
   between water-filling and equal-power allocation vanishes.
6. **Two-channel witness**: Explicit evaluation on `g = ![1, 4]`, `σSq = 1`, `P = 1 / 2`, where
   channel `0` is inactive (`0` power), channel `1` receives `1 / 2`, and equal power `(1/4, 1/4)`
   achieves strictly smaller sum rate than water-filling.

## Main declarations

- `InformationTheory.waterfillAlloc`, `InformationTheory.waterfillAlloc_def`,
  `InformationTheory.waterfillAlloc_apply`, `InformationTheory.waterfillAlloc_nonneg`,
  `InformationTheory.waterfillAlloc_eq_zero_of_nonpos`, `InformationTheory.waterfillAlloc_monotone`,
  `InformationTheory.continuous_waterfillAlloc`.
- `InformationTheory.waterfillPowerSum`, `InformationTheory.waterfillPowerSum_def`,
  `InformationTheory.waterfillPowerSum_apply`, `InformationTheory.waterfillPowerSum_nonneg`,
  `InformationTheory.waterfillPowerSum_eq_zero_of_nonpos`,
  `InformationTheory.waterfillPowerSum_monotone`,
  `InformationTheory.continuous_waterfillPowerSum`,
  `InformationTheory.waterfillPowerSum_strictMonoOn`,
  `InformationTheory.tendsto_waterfillPowerSum_atTop`.
- `InformationTheory.existsUnique_waterfillThreshold`, `InformationTheory.waterfillThreshold`,
  `InformationTheory.waterfillThreshold_pos`,
  `InformationTheory.waterfillPowerSum_waterfillThreshold`,
  `InformationTheory.sum_waterfillAlloc_waterfillThreshold_eq`,
  `InformationTheory.waterfillThreshold_eq_of_eq`,
  `InformationTheory.waterfillAlloc_waterfillThreshold_nonneg`.
- `InformationTheory.parallelGaussianSumRate`, `InformationTheory.parallelGaussianSumRate_def`,
  `InformationTheory.parallelGaussianSumRate_apply`,
  `InformationTheory.parallelGaussianSumRate_nonneg`,
  `InformationTheory.parallelGaussianSumRate_le_waterfill`,
  `InformationTheory.eq_waterfillAlloc_of_isMax_parallelGaussianSumRate`.
- `InformationTheory.parallelGaussianSumRate_equalPower_le_jensen`,
  `InformationTheory.parallelGaussianSumRate_equalPower_of_const`,
  `InformationTheory.tendsto_waterfillThreshold_sub_div_atTop`,
  `InformationTheory.tendsto_waterfillAlloc_div_atTop`,
  `InformationTheory.tendsto_parallelGaussianSumRate_waterfill_sub_equalPower_atTop`.
- `InformationTheory.waterfill_twoChannel_witness`.
-/

public section

open Filter Topology

namespace InformationTheory

/-! ### 1. Water-filling power allocation -/

section WaterfillAlloc

/-- Water-filling power allocation on subchannel `i` at water level `c` for channel gains `g`
and noise variance `σSq`: `max (c - σSq / g i) 0` when `0 < g i`, and `0` otherwise. -/
@[expose]
noncomputable def waterfillAlloc {ι : Type*} (g : ι → ℝ) (σSq c : ℝ) (i : ι) : ℝ :=
  if 0 < g i then max (c - σSq / g i) 0 else 0

/-- Definitional unfolding of `InformationTheory.waterfillAlloc`. -/
lemma waterfillAlloc_def {ι : Type*} (g : ι → ℝ) (σSq c : ℝ) :
    waterfillAlloc g σSq c = fun i ↦ if 0 < g i then max (c - σSq / g i) 0 else 0 := rfl

/-- Pointwise evaluation of `InformationTheory.waterfillAlloc`. -/
@[simp, grind =] lemma waterfillAlloc_apply {ι : Type*} (g : ι → ℝ) (σSq c : ℝ) (i : ι) :
    waterfillAlloc g σSq c i = if 0 < g i then max (c - σSq / g i) 0 else 0 := rfl

/-- Water-filling power allocations are always nonnegative. -/
theorem waterfillAlloc_nonneg {ι : Type*} (g : ι → ℝ) (σSq c : ℝ) (i : ι) :
    0 ≤ waterfillAlloc g σSq c i := by
  rw [waterfillAlloc_apply]
  split_ifs
  · exact le_max_right _ _
  · exact le_rfl

/-- Subchannels with nonpositive gain receive zero power under water-filling. -/
theorem waterfillAlloc_eq_zero_of_gain_nonpos {ι : Type*} {g : ι → ℝ} {i : ι}
    (hg : g i ≤ 0) (σSq c : ℝ) :
    waterfillAlloc g σSq c i = 0 := by
  rw [waterfillAlloc_apply]
  split_ifs with h
  · exact absurd h (not_lt.mpr hg)
  · rfl

/-- On a positive-gain subchannel above the cutoff `σSq / g i ≤ c`, the water-filling allocation
equals `c - σSq / g i`. -/
theorem waterfillAlloc_eq_sub {ι : Type*} {g : ι → ℝ} {i : ι} (hg : 0 < g i)
    {σSq c : ℝ} (hc : σSq / g i ≤ c) :
    waterfillAlloc g σSq c i = c - σSq / g i := by
  rw [waterfillAlloc_apply]
  split_ifs
  exact max_eq_left (sub_nonneg.mpr hc)

/-- On a positive-gain subchannel at or below the cutoff `c ≤ σSq / g i`, the water-filling
allocation vanishes. -/
theorem waterfillAlloc_eq_zero_of_le {ι : Type*} {g : ι → ℝ} {i : ι} (hg : 0 < g i)
    {σSq c : ℝ} (hc : c ≤ σSq / g i) :
    waterfillAlloc g σSq c i = 0 := by
  rw [waterfillAlloc_apply]
  split_ifs
  exact max_eq_right (sub_nonpos.mpr hc)

/-- When `0 < σSq` and the water level satisfies `c ≤ 0`, every subchannel receives zero power. -/
theorem waterfillAlloc_eq_zero_of_nonpos {ι : Type*} (g : ι → ℝ) {σSq c : ℝ}
    (hσ : 0 < σSq) (hc : c ≤ 0) (i : ι) :
    waterfillAlloc g σSq c i = 0 := by
  rcases le_or_gt (g i) 0 with hg | hg
  · exact waterfillAlloc_eq_zero_of_gain_nonpos hg σSq c
  · exact waterfillAlloc_eq_zero_of_le hg (hc.trans (div_nonneg hσ.le hg.le))

/-- A subchannel receives strictly positive water-filling power if and only if `0 < g i` and
`σSq / g i < c`. -/
theorem waterfillAlloc_pos_iff {ι : Type*} (g : ι → ℝ) (σSq c : ℝ) (i : ι) :
    0 < waterfillAlloc g σSq c i ↔ 0 < g i ∧ σSq / g i < c := by
  rw [waterfillAlloc_apply]
  split_ifs with hg
  · simp [hg, sub_pos]
  · simp [hg]

/-- For fixed channel gains `g` and noise power `σSq`, `c ↦ waterfillAlloc g σSq c i` is
monotone increasing. -/
theorem waterfillAlloc_monotone {ι : Type*} (g : ι → ℝ) (σSq : ℝ) (i : ι) :
    Monotone (fun c ↦ waterfillAlloc g σSq c i) := by
  intro c₁ c₂ hc
  dsimp only
  rcases le_or_gt (g i) 0 with hg | hg
  · rw [waterfillAlloc_eq_zero_of_gain_nonpos hg, waterfillAlloc_eq_zero_of_gain_nonpos hg]
  · rw [waterfillAlloc_apply, waterfillAlloc_apply]
    split_ifs with h
    · exact max_le_max_right 0 (sub_le_sub_right hc _)
    · exact absurd hg h

/-- For fixed channel gains `g` and noise power `σSq`, `c ↦ waterfillAlloc g σSq c i` is
continuous. -/
theorem continuous_waterfillAlloc {ι : Type*} (g : ι → ℝ) (σSq : ℝ) (i : ι) :
    Continuous (fun c ↦ waterfillAlloc g σSq c i) := by
  have hfun : (fun c ↦ waterfillAlloc g σSq c i) =
      fun c ↦ if 0 < g i then max (c - σSq / g i) 0 else 0 := rfl
  rw [hfun]
  split_ifs
  · exact (continuous_id.sub continuous_const).max continuous_const
  · exact continuous_const

end WaterfillAlloc

/-! ### 2. Total allocated power and monotonicity -/

section WaterfillPowerSum

/-- Total water-filling power allocated across all subchannels `ι` at water level `c`. -/
@[expose]
noncomputable def waterfillPowerSum {ι : Type*} [Fintype ι] (g : ι → ℝ) (σSq c : ℝ) : ℝ :=
  ∑ i : ι, waterfillAlloc g σSq c i

/-- Definitional unfolding of `InformationTheory.waterfillPowerSum`. -/
lemma waterfillPowerSum_def {ι : Type*} [Fintype ι] (g : ι → ℝ) (σSq : ℝ) :
    waterfillPowerSum g σSq = fun c ↦ ∑ i : ι, waterfillAlloc g σSq c i := rfl

/-- Pointwise evaluation of `InformationTheory.waterfillPowerSum`. -/
@[simp, grind =] lemma waterfillPowerSum_apply {ι : Type*} [Fintype ι]
    (g : ι → ℝ) (σSq c : ℝ) :
    waterfillPowerSum g σSq c = ∑ i : ι, waterfillAlloc g σSq c i := rfl

/-- Total water-filling power is always nonnegative. -/
theorem waterfillPowerSum_nonneg {ι : Type*} [Fintype ι] (g : ι → ℝ) (σSq c : ℝ) :
    0 ≤ waterfillPowerSum g σSq c :=
  Finset.sum_nonneg fun i _ ↦ waterfillAlloc_nonneg g σSq c i

/-- When `0 < σSq` and `c ≤ 0`, the total water-filling power vanishes. -/
theorem waterfillPowerSum_eq_zero_of_nonpos {ι : Type*} [Fintype ι]
    (g : ι → ℝ) {σSq c : ℝ} (hσ : 0 < σSq) (hc : c ≤ 0) :
    waterfillPowerSum g σSq c = 0 :=
  Finset.sum_eq_zero fun i _ ↦ waterfillAlloc_eq_zero_of_nonpos g hσ hc i

/-- Total water-filling power is monotone increasing in the water level `c`. -/
theorem waterfillPowerSum_monotone {ι : Type*} [Fintype ι] (g : ι → ℝ) (σSq : ℝ) :
    Monotone (waterfillPowerSum g σSq) :=
  fun _ _ hc ↦ Finset.sum_le_sum fun i _ ↦ waterfillAlloc_monotone g σSq i hc

/-- Total water-filling power is continuous in the water level `c`. -/
theorem continuous_waterfillPowerSum {ι : Type*} [Fintype ι] (g : ι → ℝ) (σSq : ℝ) :
    Continuous (waterfillPowerSum g σSq) := by
  rw [waterfillPowerSum_def]
  exact continuous_finsetSum _ fun i _ ↦ continuous_waterfillAlloc g σSq i

/-- Total water-filling power is strictly increasing on the region of water levels where at
least one positive-gain subchannel reaches or exceeds its cutoff `σSq / g i ≤ c`. -/
theorem waterfillPowerSum_strictMonoOn {ι : Type*} [Fintype ι] (g : ι → ℝ) (σSq : ℝ) :
    StrictMonoOn (waterfillPowerSum g σSq)
      {c : ℝ | ∃ i : ι, 0 < g i ∧ σSq / g i ≤ c} := by
  intro c₁ hc₁ c₂ _ hlt
  rcases hc₁ with ⟨i₀, hg₀, hcut⟩
  rw [waterfillPowerSum_apply, waterfillPowerSum_apply]
  refine Finset.sum_lt_sum (fun i _ ↦ waterfillAlloc_monotone g σSq i hlt.le)
    ⟨i₀, Finset.mem_univ i₀, ?_⟩
  rw [waterfillAlloc_eq_sub hg₀ hcut, waterfillAlloc_eq_sub hg₀ (hcut.trans hlt.le)]
  exact sub_lt_sub_right hlt _

/-- Whenever at least one subchannel has strictly positive gain, total water-filling power tends
to `atTop` as the water level `c → atTop`. -/
theorem tendsto_waterfillPowerSum_atTop {ι : Type*} [Fintype ι] {g : ι → ℝ}
    (hg : ∃ i : ι, 0 < g i) (σSq : ℝ) :
    Tendsto (waterfillPowerSum g σSq) atTop atTop := by
  rcases hg with ⟨i₀, hi₀⟩
  have hsub : Tendsto (fun c : ℝ ↦ c - σSq / g i₀) atTop atTop := by
    simpa [sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-(σSq / g i₀)) tendsto_id
  refine tendsto_atTop_mono (fun c ↦ ?_) hsub
  have hi₀_eq : max (c - σSq / g i₀) 0 = waterfillAlloc g σSq c i₀ := by
    rw [waterfillAlloc_apply]
    split_ifs
    rfl
  calc c - σSq / g i₀
      ≤ max (c - σSq / g i₀) 0 := le_max_left _ _
    _ = waterfillAlloc g σSq c i₀ := hi₀_eq
    _ ≤ ∑ i : ι, waterfillAlloc g σSq c i :=
        Finset.single_le_sum (fun i _ ↦ waterfillAlloc_nonneg g σSq c i) (Finset.mem_univ i₀)
    _ = waterfillPowerSum g σSq c := (waterfillPowerSum_apply g σSq c).symm

end WaterfillPowerSum

/-! ### 3. Water-level threshold existence and uniqueness -/

section WaterfillThreshold

private lemma mem_active_of_waterfillPowerSum_pos {ι : Type*} [Fintype ι]
    {g : ι → ℝ} {σSq c : ℝ} (hpos : 0 < waterfillPowerSum g σSq c) :
    ∃ i : ι, 0 < g i ∧ σSq / g i ≤ c := by
  by_contra hnone
  push Not at hnone
  have hzero : waterfillPowerSum g σSq c = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases le_or_gt (g i) 0 with hg | hg
    · exact waterfillAlloc_eq_zero_of_gain_nonpos hg σSq c
    · exact waterfillAlloc_eq_zero_of_le hg (hnone i hg).le
  exact hpos.ne' hzero

/-- For strictly positive noise variance `σSq`, strictly positive power budget `P`, and at least
one positive-gain subchannel, there exists a unique positive water level `c` such that
`waterfillPowerSum g σSq c = P`. -/
theorem existsUnique_waterfillThreshold {ι : Type*} [Fintype ι] {g : ι → ℝ} {σSq P : ℝ}
    (hσ : 0 < σSq) (hP : 0 < P) (hg : ∃ i : ι, 0 < g i) :
    ∃! c : ℝ, 0 < c ∧ waterfillPowerSum g σSq c = P := by
  obtain ⟨M, hM⟩ :=
    eventually_atTop.mp ((tendsto_atTop.mp (tendsto_waterfillPowerSum_atTop hg σSq)) P)
  let b : ℝ := max M 0
  have hb0 : 0 ≤ b := le_max_right M 0
  have hbP : P ≤ waterfillPowerSum g σSq b := hM b (le_max_left M 0)
  have h0P : waterfillPowerSum g σSq 0 ≤ P := by
    rw [waterfillPowerSum_eq_zero_of_nonpos g hσ le_rfl]
    exact hP.le
  obtain ⟨c, hcIcc, hcP⟩ := intermediate_value_Icc hb0
    (continuous_waterfillPowerSum g σSq).continuousOn ⟨h0P, hbP⟩
  have hc_pos : 0 < c := by
    refine lt_of_le_of_ne hcIcc.1 fun h0 ↦ ?_
    rw [← h0, waterfillPowerSum_eq_zero_of_nonpos g hσ le_rfl] at hcP
    exact hP.ne hcP
  refine ⟨c, ⟨hc_pos, hcP⟩, fun c' ⟨_, hc'P⟩ ↦ ?_⟩
  have hc_mem : c ∈ {x : ℝ | ∃ i : ι, 0 < g i ∧ σSq / g i ≤ x} :=
    mem_active_of_waterfillPowerSum_pos (hcP ▸ hP)
  have hc'_mem : c' ∈ {x : ℝ | ∃ i : ι, 0 < g i ∧ σSq / g i ≤ x} :=
    mem_active_of_waterfillPowerSum_pos (hc'P ▸ hP)
  exact (waterfillPowerSum_strictMonoOn g σSq).injOn hc'_mem hc_mem (hc'P.trans hcP.symm)

/-- The canonical water-filling threshold (water level) `c > 0` meeting power budget `P` when
`0 < σSq`, `0 < P`, and `∃ i, 0 < g i`, and `0` otherwise. -/
noncomputable def waterfillThreshold {ι : Type*} [Fintype ι]
    (g : ι → ℝ) (σSq P : ℝ) : ℝ := by
  classical
  exact if h : 0 < σSq ∧ 0 < P ∧ ∃ i : ι, 0 < g i then
    (existsUnique_waterfillThreshold h.1 h.2.1 h.2.2).exists.choose
  else 0

/-- The water-filling threshold is strictly positive whenever `0 < σSq`, `0 < P`, and at least one
subchannel has positive gain. -/
theorem waterfillThreshold_pos {ι : Type*} [Fintype ι] {g : ι → ℝ} {σSq P : ℝ}
    (hσ : 0 < σSq) (hP : 0 < P) (hg : ∃ i : ι, 0 < g i) :
    0 < waterfillThreshold g σSq P := by
  classical
  rw [waterfillThreshold]
  split_ifs with h
  · exact (existsUnique_waterfillThreshold hσ hP hg).exists.choose_spec.1
  · exact absurd ⟨hσ, hP, hg⟩ h

/-- Total allocated power at `waterfillThreshold g σSq P` equals the budget `P` whenever
`0 < σSq`, `0 < P`, and at least one subchannel has positive gain. -/
theorem waterfillPowerSum_waterfillThreshold {ι : Type*} [Fintype ι]
    {g : ι → ℝ} {σSq P : ℝ} (hσ : 0 < σSq) (hP : 0 < P) (hg : ∃ i : ι, 0 < g i) :
    waterfillPowerSum g σSq (waterfillThreshold g σSq P) = P := by
  classical
  rw [waterfillThreshold]
  split_ifs with h
  · exact (existsUnique_waterfillThreshold hσ hP hg).exists.choose_spec.2
  · exact absurd ⟨hσ, hP, hg⟩ h

/-- Sum form of `waterfillPowerSum_waterfillThreshold`: the water-filling allocations at
`waterfillThreshold g σSq P` sum to `P`. -/
theorem sum_waterfillAlloc_waterfillThreshold_eq {ι : Type*} [Fintype ι]
    {g : ι → ℝ} {σSq P : ℝ} (hσ : 0 < σSq) (hP : 0 < P) (hg : ∃ i : ι, 0 < g i) :
    ∑ i : ι, waterfillAlloc g σSq (waterfillThreshold g σSq P) i = P := by
  rw [← waterfillPowerSum_apply]
  exact waterfillPowerSum_waterfillThreshold hσ hP hg

/-- Any positive water level `c` whose total allocated power equals `P` coincides with
`waterfillThreshold g σSq P`. -/
theorem waterfillThreshold_eq_of_eq {ι : Type*} [Fintype ι]
    {g : ι → ℝ} {σSq P c : ℝ} (hσ : 0 < σSq) (hP : 0 < P) (hg : ∃ i : ι, 0 < g i)
    (hc_pos : 0 < c) (hc_eq : waterfillPowerSum g σSq c = P) :
    waterfillThreshold g σSq P = c :=
  (existsUnique_waterfillThreshold hσ hP hg).unique
    ⟨waterfillThreshold_pos hσ hP hg, waterfillPowerSum_waterfillThreshold hσ hP hg⟩
    ⟨hc_pos, hc_eq⟩

/-- Water-filling power allocations at `waterfillThreshold g σSq P` are always nonnegative. -/
theorem waterfillAlloc_waterfillThreshold_nonneg {ι : Type*} [Fintype ι]
    (g : ι → ℝ) (σSq P : ℝ) (i : ι) :
    0 ≤ waterfillAlloc g σSq (waterfillThreshold g σSq P) i :=
  waterfillAlloc_nonneg g σSq (waterfillThreshold g σSq P) i

/-- When `P ≤ 0`, `waterfillThreshold g σSq P` vanishes by definition. -/
theorem waterfillThreshold_eq_zero_of_nonpos {ι : Type*} [Fintype ι]
    (g : ι → ℝ) (σSq : ℝ) {P : ℝ} (hP : P ≤ 0) :
    waterfillThreshold g σSq P = 0 := by
  classical
  rw [waterfillThreshold]
  split_ifs with h
  · exact absurd h.2.1 (not_lt.mpr hP)
  · rfl

end WaterfillThreshold

/-! ### 4. Parallel Gaussian sum rate and global optimality -/

section ParallelGaussianSumRate

/-- Base-$2$ parallel Gaussian sum rate (in bits per channel use) for channel gains `g`, noise
variance `σSq`, and power allocation `p`: `∑ i, log₂ (1 + g i * p i / σSq)`. -/
@[expose]
noncomputable def parallelGaussianSumRate {ι : Type*} [Fintype ι]
    (g : ι → ℝ) (σSq : ℝ) (p : ι → ℝ) : ℝ :=
  ∑ i : ι, Real.logb 2 (1 + g i * p i / σSq)

/-- Definitional unfolding of `InformationTheory.parallelGaussianSumRate`. -/
lemma parallelGaussianSumRate_def {ι : Type*} [Fintype ι] (g : ι → ℝ) (σSq : ℝ) :
    parallelGaussianSumRate g σSq = fun p ↦ ∑ i : ι, Real.logb 2 (1 + g i * p i / σSq) := rfl

/-- Pointwise evaluation of `InformationTheory.parallelGaussianSumRate`. -/
@[simp, grind =] lemma parallelGaussianSumRate_apply {ι : Type*} [Fintype ι]
    (g : ι → ℝ) (σSq : ℝ) (p : ι → ℝ) :
    parallelGaussianSumRate g σSq p = ∑ i : ι, Real.logb 2 (1 + g i * p i / σSq) := rfl

/-- The parallel Gaussian sum rate is nonnegative whenever `0 < σSq` and both channel gains `g`
and allocated powers `p` are coordinatewise nonnegative. -/
theorem parallelGaussianSumRate_nonneg {ι : Type*} [Fintype ι]
    {g : ι → ℝ} {σSq : ℝ} (hσ : 0 < σSq) (hg : ∀ i : ι, 0 ≤ g i)
    {p : ι → ℝ} (hp : ∀ i : ι, 0 ≤ p i) :
    0 ≤ parallelGaussianSumRate g σSq p := by
  rw [parallelGaussianSumRate_apply]
  refine Finset.sum_nonneg fun i _ ↦ Real.logb_nonneg one_lt_two ?_
  exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (hg i) (hp i)) hσ.le)

private lemma ratio_sub_one_le_sub_div {g_i σSq c p_i pStar_i : ℝ}
    (hσ : 0 < σSq) (hc : 0 < c) (hg : 0 ≤ g_i) (hp : 0 ≤ p_i)
    (hpStar : pStar_i = if 0 < g_i then max (c - σSq / g_i) 0 else 0) :
    (1 + g_i * p_i / σSq) / (1 + g_i * pStar_i / σSq) - 1 ≤ (p_i - pStar_i) / c := by
  rcases eq_or_lt_of_le hg with hg0 | hg_pos
  · have hpStar0 : pStar_i = 0 := by
      rw [hpStar, ← hg0]
      split_ifs with h
      · exact absurd h (lt_irrefl 0)
      · rfl
    rw [← hg0, hpStar0]
    simp [div_nonneg hp hc.le]
  · rw [hpStar]
    split_ifs with h
    · rcases le_or_gt c (σSq / g_i) with hle | hlt
      · rw [max_eq_right (sub_nonpos.mpr hle)]
        have hdiv : g_i / σSq ≤ 1 / c := by
          rw [le_div_iff₀ hc, div_mul_eq_mul_div, div_le_one hσ, mul_comm]
          exact (le_div_iff₀ hg_pos).mp hle
        calc (1 + g_i * p_i / σSq) / (1 + g_i * 0 / σSq) - 1
            = (g_i / σSq) * p_i := by ring
          _ ≤ (1 / c) * p_i := mul_le_mul_of_nonneg_right hdiv hp
          _ = (p_i - 0) / c := by ring
      · rw [max_eq_left (sub_pos.mpr hlt).le]
        have h_eq : (1 + g_i * p_i / σSq) / (1 + g_i * (c - σSq / g_i) / σSq) - 1 =
            (p_i - (c - σSq / g_i)) / c := by
          field_simp [hg_pos.ne', hσ.ne', hc.ne']
          ring
        exact h_eq.le
    · exact absurd hg_pos h

private lemma log_ratio_le_sub_div {g_i σSq c p_i pStar_i : ℝ}
    (hσ : 0 < σSq) (hc : 0 < c) (hg : 0 ≤ g_i) (hp : 0 ≤ p_i)
    (hpStar : pStar_i = if 0 < g_i then max (c - σSq / g_i) 0 else 0) :
    Real.log (1 + g_i * p_i / σSq) - Real.log (1 + g_i * pStar_i / σSq) ≤
      (p_i - pStar_i) / c := by
  have hpStar_nn : 0 ≤ pStar_i := by
    rw [hpStar]; split_ifs
    · exact le_max_right _ _
    · exact le_rfl
  have hu : 0 < 1 + g_i * p_i / σSq :=
    lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (div_nonneg (mul_nonneg hg hp) hσ.le))
  have hv : 0 < 1 + g_i * pStar_i / σSq :=
    lt_of_lt_of_le zero_lt_one
      (le_add_of_nonneg_right (div_nonneg (mul_nonneg hg hpStar_nn) hσ.le))
  rw [← Real.log_div hu.ne' hv.ne']
  exact (Real.log_le_sub_one_of_pos (div_pos hu hv)).trans
    (ratio_sub_one_le_sub_div hσ hc hg hp hpStar)

private lemma eq_of_log_ratio_eq_sub_div {g_i σSq c p_i pStar_i : ℝ}
    (hσ : 0 < σSq) (hc : 0 < c) (hg : 0 < g_i) (hp : 0 ≤ p_i)
    (hpStar : pStar_i = max (c - σSq / g_i) 0)
    (heq : Real.log (1 + g_i * p_i / σSq) - Real.log (1 + g_i * pStar_i / σSq) =
      (p_i - pStar_i) / c) :
    p_i = pStar_i := by
  have hpStar_nn : 0 ≤ pStar_i := hpStar ▸ le_max_right _ _
  have hu : 0 < 1 + g_i * p_i / σSq :=
    lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (div_nonneg (mul_nonneg hg.le hp) hσ.le))
  have hv : 0 < 1 + g_i * pStar_i / σSq :=
    lt_of_lt_of_le zero_lt_one
      (le_add_of_nonneg_right (div_nonneg (mul_nonneg hg.le hpStar_nn) hσ.le))
  have huv_pos : 0 < (1 + g_i * p_i / σSq) / (1 + g_i * pStar_i / σSq) := div_pos hu hv
  have hpStar_ite : pStar_i = if 0 < g_i then max (c - σSq / g_i) 0 else 0 := by
    split_ifs
    exact hpStar
  have hlog_eq : Real.log ((1 + g_i * p_i / σSq) / (1 + g_i * pStar_i / σSq)) =
      (1 + g_i * p_i / σSq) / (1 + g_i * pStar_i / σSq) - 1 := by
    have h1 : Real.log ((1 + g_i * p_i / σSq) / (1 + g_i * pStar_i / σSq)) ≤
        (1 + g_i * p_i / σSq) / (1 + g_i * pStar_i / σSq) - 1 :=
      Real.log_le_sub_one_of_pos huv_pos
    have h2 : (1 + g_i * p_i / σSq) / (1 + g_i * pStar_i / σSq) - 1 ≤ (p_i - pStar_i) / c :=
      ratio_sub_one_le_sub_div hσ hc hg.le hp hpStar_ite
    have h3 : (1 + g_i * p_i / σSq) / (1 + g_i * pStar_i / σSq) - 1 ≤
        Real.log ((1 + g_i * p_i / σSq) / (1 + g_i * pStar_i / σSq)) := by
      rw [Real.log_div hu.ne' hv.ne', heq]
      exact h2
    exact le_antisymm h1 h3
  have huv_one : (1 + g_i * p_i / σSq) / (1 + g_i * pStar_i / σSq) = 1 := by
    by_contra hne
    exact (Real.log_lt_sub_one_of_pos huv_pos hne).ne hlog_eq
  have huv_eq : 1 + g_i * p_i / σSq = 1 + g_i * pStar_i / σSq :=
    (div_eq_one_iff_eq hv.ne').mp huv_one
  have hmul : g_i * p_i / σSq = g_i * pStar_i / σSq := add_left_cancel huv_eq
  exact mul_left_cancel₀ hg.ne' ((div_left_inj₀ hσ.ne').mp hmul)

/-- **Global optimality of water-filling**: for any nonnegative channel gains `g`, positive noise
variance `σSq`, nonnegative power budget `P`, and nonnegative power allocation `p` with
`∑ i, p i ≤ P`, the water-filling allocation at `waterfillThreshold g σSq P` achieves at least
the sum rate of `p`. -/
theorem parallelGaussianSumRate_le_waterfill {ι : Type*} [Fintype ι]
    {g : ι → ℝ} {σSq P : ℝ} (hσ : 0 < σSq) (hP : 0 ≤ P) (hg : ∀ i : ι, 0 ≤ g i)
    {p : ι → ℝ} (hp_nonneg : ∀ i : ι, 0 ≤ p i) (hp_sum : ∑ i : ι, p i ≤ P) :
    parallelGaussianSumRate g σSq p ≤
      parallelGaussianSumRate g σSq (waterfillAlloc g σSq (waterfillThreshold g σSq P)) := by
  rcases eq_or_lt_of_le hP with rfl | hP_pos
  · have hp0 : ∀ i ∈ Finset.univ, p i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hp_nonneg i).mp
        (le_antisymm hp_sum (Finset.sum_nonneg fun i _ ↦ hp_nonneg i))
    have hthr0 : waterfillThreshold g σSq 0 = 0 :=
      waterfillThreshold_eq_zero_of_nonpos g σSq le_rfl
    simp only [parallelGaussianSumRate_apply, hthr0]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [hp0 i hi, waterfillAlloc_eq_zero_of_nonpos g hσ le_rfl i]
  · by_cases hg_pos : ∃ i : ι, 0 < g i
    · let c : ℝ := waterfillThreshold g σSq P
      let pStar : ι → ℝ := waterfillAlloc g σSq c
      have hc_pos : 0 < c := waterfillThreshold_pos hσ hP_pos hg_pos
      have hsum_eq : ∑ i : ι, pStar i = P :=
        sum_waterfillAlloc_waterfillThreshold_eq hσ hP_pos hg_pos
      have hlog_sum : ∑ i : ι, Real.log (1 + g i * p i / σSq) ≤
          ∑ i : ι, Real.log (1 + g i * pStar i / σSq) := by
        rw [← sub_nonpos, ← Finset.sum_sub_distrib]
        calc ∑ i : ι, (Real.log (1 + g i * p i / σSq) - Real.log (1 + g i * pStar i / σSq))
            ≤ ∑ i : ι, (p i - pStar i) / c :=
              Finset.sum_le_sum fun i _ ↦
                log_ratio_le_sub_div hσ hc_pos (hg i) (hp_nonneg i) (waterfillAlloc_apply g σSq c i)
          _ = (∑ i : ι, p i - ∑ i : ι, pStar i) / c := by
              rw [← Finset.sum_div, Finset.sum_sub_distrib]
          _ ≤ (P - P) / c := div_le_div_of_nonneg_right (sub_le_sub hp_sum hsum_eq.ge) hc_pos.le
          _ = 0 := by simp
      change ∑ i : ι, Real.logb 2 (1 + g i * p i / σSq) ≤
        ∑ i : ι, Real.logb 2 (1 + g i * pStar i / σSq)
      simp only [Real.logb, ← Finset.sum_div]
      exact div_le_div_of_nonneg_right hlog_sum (Real.log_pos one_lt_two).le
    · push Not at hg_pos
      have hg0 : ∀ i : ι, g i = 0 := fun i ↦ le_antisymm (hg_pos i) (hg i)
      simp [parallelGaussianSumRate_apply, hg0]

/-- **Uniqueness of optimal power allocation**: when `0 < σSq`, `0 < P`, `∀ i, 0 ≤ g i`, and
`∃ i, 0 < g i`, any feasible allocation `p` achieving at least the water-filling sum rate
coincides with `waterfillAlloc g σSq (waterfillThreshold g σSq P)` on every positive-gain
subchannel `0 < g i`. -/
theorem eq_waterfillAlloc_of_isMax_parallelGaussianSumRate {ι : Type*} [Fintype ι]
    {g : ι → ℝ} {σSq P : ℝ} (hσ : 0 < σSq) (hP : 0 < P)
    (hg_nonneg : ∀ i : ι, 0 ≤ g i) (hg_pos : ∃ i : ι, 0 < g i)
    {p : ι → ℝ} (hp_nonneg : ∀ i : ι, 0 ≤ p i) (hp_sum : ∑ i : ι, p i ≤ P)
    (hmax : parallelGaussianSumRate g σSq
      (waterfillAlloc g σSq (waterfillThreshold g σSq P)) ≤
      parallelGaussianSumRate g σSq p)
    {i : ι} (hi : 0 < g i) :
    p i = waterfillAlloc g σSq (waterfillThreshold g σSq P) i := by
  let c : ℝ := waterfillThreshold g σSq P
  let pStar : ι → ℝ := waterfillAlloc g σSq c
  have hc_pos : 0 < c := waterfillThreshold_pos hσ hP hg_pos
  have hsum_eq : ∑ j : ι, pStar j = P := sum_waterfillAlloc_waterfillThreshold_eq hσ hP hg_pos
  let f : ι → ℝ := fun j ↦
    Real.log (1 + g j * p j / σSq) - Real.log (1 + g j * pStar j / σSq)
  let h : ι → ℝ := fun j ↦ (p j - pStar j) / c
  have hfh : ∀ j : ι, f j ≤ h j := fun j ↦
    log_ratio_le_sub_div hσ hc_pos (hg_nonneg j) (hp_nonneg j) (waterfillAlloc_apply g σSq c j)
  have hf_sum : 0 ≤ ∑ j : ι, f j := by
    change ∑ j : ι, Real.logb 2 (1 + g j * pStar j / σSq) ≤
      ∑ j : ι, Real.logb 2 (1 + g j * p j / σSq) at hmax
    simp only [Real.logb, ← Finset.sum_div] at hmax
    have hlog_le : ∑ j : ι, Real.log (1 + g j * pStar j / σSq) ≤
        ∑ j : ι, Real.log (1 + g j * p j / σSq) :=
      (div_le_div_iff_of_pos_right (Real.log_pos one_lt_two)).mp hmax
    simpa [f, Finset.sum_sub_distrib] using sub_nonneg.mpr hlog_le
  have hh_sum : ∑ j : ι, h j ≤ 0 := by
    have hEq : ∑ j : ι, h j = (∑ j : ι, p j - ∑ j : ι, pStar j) / c := by
      dsimp only [h]
      rw [← Finset.sum_div, Finset.sum_sub_distrib]
    rw [hEq, hsum_eq]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp_sum) hc_pos.le
  have hnonneg : 0 ≤ ∑ j : ι, (h j - f j) :=
    Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (hfh j)
  have hdiff_zero : ∑ j : ι, (h j - f j) = 0 := by
    have hle : ∑ j : ι, (h j - f j) ≤ 0 := by
      rw [Finset.sum_sub_distrib]
      linarith
    exact le_antisymm hle hnonneg
  have hterm_eq : ∀ j ∈ Finset.univ, h j - f j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr (hfh j)).mp hdiff_zero
  have hi_eq : f i = h i := (sub_eq_zero.mp (hterm_eq i (Finset.mem_univ i))).symm
  have hpStar_i : pStar i = max (c - σSq / g i) 0 := by
    dsimp only [pStar]
    rw [waterfillAlloc_apply]
    split_ifs
    rfl
  exact eq_of_log_ratio_eq_sub_div hσ hc_pos hi (hp_nonneg i) hpStar_i hi_eq

end ParallelGaussianSumRate

/-! ### 5. Equal-power Jensen bound and high-SNR asymptotics -/

section EqualPowerAndAsymptotics

/-- **Jensen upper bound for equal-power allocation**: for a nonempty finite family of
nonnegative-gain channels, splitting power `P` equally gives at most
`|ι| * log₂ (1 + P * (∑ i, g i) / (|ι|^2 * σSq))`. -/
theorem parallelGaussianSumRate_equalPower_le_jensen {ι : Type*} [Fintype ι] [Nonempty ι]
    {g : ι → ℝ} {σSq P : ℝ} (hσ : 0 < σSq) (hP : 0 ≤ P) (hg : ∀ i : ι, 0 ≤ g i) :
    parallelGaussianSumRate g σSq (fun _ ↦ P / (Fintype.card ι : ℝ)) ≤
      (Fintype.card ι : ℝ) *
        Real.logb 2 (1 + P * (∑ i : ι, g i) / ((Fintype.card ι : ℝ) ^ 2 * σSq)) := by
  let n : ℝ := Fintype.card ι
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let x : ι → ℝ := fun i ↦ 1 + g i * (P / n) / σSq
  have hx_mem : ∀ i ∈ (Finset.univ : Finset ι), x i ∈ Set.Ioi (0 : ℝ) := fun i _ ↦
    lt_of_lt_of_le zero_lt_one
      (le_add_of_nonneg_right (div_nonneg (mul_nonneg (hg i) (div_nonneg hP hn_pos.le)) hσ.le))
  have hw_nonneg : ∀ _i ∈ (Finset.univ : Finset ι), (0 : ℝ) ≤ n⁻¹ :=
    fun _ _ ↦ inv_nonneg.mpr hn_pos.le
  have hw_sum : ∑ _i ∈ (Finset.univ : Finset ι), n⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne']
  have hjensen : ∑ i : ι, n⁻¹ * Real.log (x i) ≤ Real.log (∑ i : ι, n⁻¹ * x i) :=
    ConcaveOn.le_map_sum strictConcaveOn_log_Ioi.concaveOn hw_nonneg hw_sum hx_mem
  have harg : ∑ i : ι, n⁻¹ * x i = 1 + P * (∑ i : ι, g i) / (n ^ 2 * σSq) := by
    have hterm : ∀ i : ι, n⁻¹ * x i = n⁻¹ + (P / (n ^ 2 * σSq)) * g i := fun i ↦ by
      dsimp only [x]
      ring
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne', ← Finset.mul_sum]
    ring
  rw [harg, ← Finset.mul_sum] at hjensen
  have hlog_le :
      ∑ i : ι, Real.log (x i) ≤ n * Real.log (1 + P * (∑ i : ι, g i) / (n ^ 2 * σSq)) := by
    calc ∑ i : ι, Real.log (x i)
        = n * (n⁻¹ * ∑ i : ι, Real.log (x i)) := by
            rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
      _ ≤ n * Real.log (1 + P * (∑ i : ι, g i) / (n ^ 2 * σSq)) :=
            mul_le_mul_of_nonneg_left hjensen hn_pos.le
  change ∑ i : ι, Real.logb 2 (x i) ≤ n * Real.logb 2 (1 + P * (∑ i : ι, g i) / (n ^ 2 * σSq))
  simp only [Real.logb, ← Finset.sum_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hlog_le (Real.log_pos one_lt_two).le

/-- When all subchannels have identical gain `g₀`, equal power allocation achieves the exact
Jensen bound `|ι| * log₂ (1 + P * g₀ / (|ι| * σSq))`. -/
theorem parallelGaussianSumRate_equalPower_of_const {ι : Type*} [Fintype ι]
    (g₀ σSq P : ℝ) :
    parallelGaussianSumRate (fun _ : ι ↦ g₀) σSq (fun _ ↦ P / (Fintype.card ι : ℝ)) =
      (Fintype.card ι : ℝ) * Real.logb 2 (1 + P * g₀ / ((Fintype.card ι : ℝ) * σSq)) := by
  rw [parallelGaussianSumRate_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 2
  rw [mul_div_assoc', mul_comm g₀ P, div_div]

/-- Equal-power allocation is feasible for budget `P` on any nonempty finite family, hence its
sum rate never exceeds the water-filling sum rate. -/
theorem parallelGaussianSumRate_equalPower_le_waterfill {ι : Type*} [Fintype ι] [Nonempty ι]
    {g : ι → ℝ} {σSq P : ℝ} (hσ : 0 < σSq) (hP : 0 ≤ P) (hg : ∀ i : ι, 0 ≤ g i) :
    parallelGaussianSumRate g σSq (fun _ ↦ P / (Fintype.card ι : ℝ)) ≤
      parallelGaussianSumRate g σSq (waterfillAlloc g σSq (waterfillThreshold g σSq P)) := by
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  refine parallelGaussianSumRate_le_waterfill hσ hP hg
    (fun _ ↦ div_nonneg hP hn_pos.le) ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hn_pos.ne']

/-- Exact closed-form water-filling threshold in the all-active regime: when `0 < σSq`, `0 < P`,
`∀ i, 0 < g i`, and every subchannel satisfies `σSq / g i ≤ (P + ∑ j, σSq / g j) / |ι|`, the
threshold equals `(P + ∑ j, σSq / g j) / |ι|`. -/
theorem waterfillThreshold_eq_add_div_of_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {g : ι → ℝ} {σSq P : ℝ} (hσ : 0 < σSq) (hP : 0 < P) (hg : ∀ i : ι, 0 < g i)
    (hP_act : ∀ i : ι, σSq / g i ≤ (P + ∑ j : ι, σSq / g j) / (Fintype.card ι : ℝ)) :
    waterfillThreshold g σSq P = (P + ∑ j : ι, σSq / g j) / (Fintype.card ι : ℝ) := by
  let n : ℝ := Fintype.card ι
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let S : ℝ := ∑ j : ι, σSq / g j
  let c : ℝ := (P + S) / n
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hc_pos : 0 < c := lt_of_lt_of_le (div_pos hσ (hg i₀)) (hP_act i₀)
  have hsum : waterfillPowerSum g σSq c = P := by
    rw [waterfillPowerSum_apply]
    have hterm : ∀ i : ι, waterfillAlloc g σSq c i = c - σSq / g i :=
      fun i ↦ waterfillAlloc_eq_sub (hg i) (hP_act i)
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp [c, S]
    rw [mul_div_cancel₀ _ hn_pos.ne', add_sub_cancel_right]
  exact waterfillThreshold_eq_of_eq hσ hP ⟨i₀, hg i₀⟩ hc_pos hsum

/-- Exact closed-form water-filling allocation in the all-active regime: when `0 < σSq`, `0 < P`,
`∀ i, 0 < g i`, and every subchannel satisfies `σSq / g i ≤ (P + ∑ j, σSq / g j) / |ι|`,
channel `i` receives `(P + ∑ j, σSq / g j) / |ι| - σSq / g i`. -/
theorem waterfillAlloc_waterfillThreshold_eq_of_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {g : ι → ℝ} {σSq P : ℝ} (hσ : 0 < σSq) (hP : 0 < P) (hg : ∀ i : ι, 0 < g i)
    (hP_act : ∀ i : ι, σSq / g i ≤ (P + ∑ j : ι, σSq / g j) / (Fintype.card ι : ℝ)) (i : ι) :
    waterfillAlloc g σSq (waterfillThreshold g σSq P) i =
      (P + ∑ j : ι, σSq / g j) / (Fintype.card ι : ℝ) - σSq / g i := by
  rw [waterfillThreshold_eq_add_div_of_le hσ hP hg hP_act]
  exact waterfillAlloc_eq_sub (hg i) (hP_act i)

private lemma eventually_all_active {ι : Type*} [Fintype ι] [Nonempty ι]
    (g : ι → ℝ) (σSq : ℝ) :
    ∀ᶠ P : ℝ in atTop,
      0 < P ∧ ∀ i : ι, σSq / g i ≤ (P + ∑ j : ι, σSq / g j) / (Fintype.card ι : ℝ) := by
  let n : ℝ := Fintype.card ι
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let S : ℝ := ∑ j : ι, σSq / g j
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ σSq / g i)
  refine eventually_atTop.mpr ⟨max 1 (n * M - S), fun P hP ↦ ⟨?_, fun i ↦ ?_⟩⟩
  · exact lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hP)
  · have h2 : n * M - S ≤ P := (le_max_right _ _).trans hP
    rw [le_div_iff₀ hn_pos]
    calc (σSq / g i) * n
        ≤ M * n := mul_le_mul_of_nonneg_right
            (Finset.le_sup' (fun j : ι ↦ σSq / g j) (Finset.mem_univ i)) hn_pos.le
      _ = n * M := mul_comm M n
      _ ≤ P + S := by linarith

/-- High-SNR threshold asymptotics: when `0 < σSq` and `∀ i, 0 < g i` on a nonempty finite
channel family, `waterfillThreshold g σSq P - (P + ∑ i, σSq / g i) / |ι| → 0` as `P → atTop`. -/
theorem tendsto_waterfillThreshold_sub_div_atTop {ι : Type*} [Fintype ι] [Nonempty ι]
    {g : ι → ℝ} {σSq : ℝ} (hσ : 0 < σSq) (hg : ∀ i : ι, 0 < g i) :
    Tendsto (fun P : ℝ ↦
      waterfillThreshold g σSq P - (P + ∑ i : ι, σSq / g i) / (Fintype.card ι : ℝ))
      atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_all_active g σSq] with P ⟨hP_pos, hP_act⟩
  simp [waterfillThreshold_eq_add_div_of_le hσ hP_pos hg hP_act]

/-- High-SNR power share asymptotics: when `0 < σSq` and `∀ i, 0 < g i` on a nonempty finite
channel family, each subchannel's normalized power share
`waterfillAlloc g σSq (waterfillThreshold g σSq P) i / P` converges to `|ι|⁻¹` as `P → atTop`. -/
theorem tendsto_waterfillAlloc_div_atTop {ι : Type*} [Fintype ι] [Nonempty ι]
    {g : ι → ℝ} {σSq : ℝ} (hσ : 0 < σSq) (hg : ∀ i : ι, 0 < g i) (i : ι) :
    Tendsto (fun P : ℝ ↦ waterfillAlloc g σSq (waterfillThreshold g σSq P) i / P)
      atTop (𝓝 (Fintype.card ι : ℝ)⁻¹) := by
  let n : ℝ := Fintype.card ι
  let S : ℝ := ∑ j : ι, σSq / g j
  let d : ℝ := S / n - σSq / g i
  have hlim : Tendsto (fun P : ℝ ↦ n⁻¹ + d / P) atTop (𝓝 (n⁻¹ + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_all_active g σSq] with P ⟨hP_pos, hP_act⟩
  rw [waterfillAlloc_waterfillThreshold_eq_of_le hσ hP_pos hg hP_act i]
  dsimp [n, S, d]
  field_simp [hP_pos.ne']
  ring

/-- High-SNR rate gap vanishing: when `0 < σSq` and `∀ i, 0 < g i` on a nonempty finite channel
family, the rate difference between water-filling and equal-power allocation converges to `0` as
`P → atTop`. -/
theorem tendsto_parallelGaussianSumRate_waterfill_sub_equalPower_atTop
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {g : ι → ℝ} {σSq : ℝ} (hσ : 0 < σSq) (hg : ∀ i : ι, 0 < g i) :
    Tendsto (fun P : ℝ ↦
      parallelGaussianSumRate g σSq (waterfillAlloc g σSq (waterfillThreshold g σSq P)) -
        parallelGaussianSumRate g σSq (fun _ ↦ P / (Fintype.card ι : ℝ)))
      atTop (𝓝 0) := by
  let n : ℝ := Fintype.card ι
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let S : ℝ := ∑ j : ι, σSq / g j
  have hterm : ∀ i : ι, Tendsto (fun P : ℝ ↦
      Real.logb 2 (1 + g i * waterfillAlloc g σSq (waterfillThreshold g σSq P) i / σSq) -
        Real.logb 2 (1 + g i * (P / n) / σSq))
      atTop (𝓝 0) := fun i ↦ by
    let r : ℝ := n * σSq / g i
    have hnum : Tendsto (fun P : ℝ ↦ 1 + S / P) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    have hden : Tendsto (fun P : ℝ ↦ 1 + r / P) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    have hrat : Tendsto (fun P : ℝ ↦ (1 + S / P) / (1 + r / P)) atTop (𝓝 ((1 + 0) / (1 + 0))) :=
      hnum.div hden (by norm_num)
    rw [add_zero, div_self one_ne_zero] at hrat
    have hlog : Tendsto (fun P : ℝ ↦ Real.log ((1 + S / P) / (1 + r / P)) / Real.log 2)
        atTop (𝓝 (Real.log 1 / Real.log 2)) :=
      ((Real.continuousAt_log one_ne_zero).tendsto.comp hrat).div_const (Real.log 2)
    rw [Real.log_one, zero_div] at hlog
    refine hlog.congr' ?_
    filter_upwards [eventually_all_active g σSq] with P ⟨hP_pos, hP_act⟩
    rw [waterfillAlloc_waterfillThreshold_eq_of_le hσ hP_pos hg hP_act i]
    have hA_pos : 0 < 1 + g i * ((P + S) / n - σSq / g i) / σSq := by
      have hsub : 0 ≤ (P + S) / n - σSq / g i := sub_nonneg.mpr (hP_act i)
      exact lt_of_lt_of_le zero_lt_one
        (le_add_of_nonneg_right (div_nonneg (mul_nonneg (hg i).le hsub) hσ.le))
    have hB_pos : 0 < 1 + g i * (P / n) / σSq :=
      lt_of_lt_of_le zero_lt_one
        (le_add_of_nonneg_right (div_nonneg (mul_nonneg (hg i).le (div_nonneg hP_pos.le hn_pos.le))
          hσ.le))
    have hAB : (1 + g i * ((P + S) / n - σSq / g i) / σSq) / (1 + g i * (P / n) / σSq) =
        (1 + S / P) / (1 + r / P) := by
      dsimp [r]
      field_simp [(hg i).ne', hn_pos.ne', hσ.ne', hP_pos.ne']
      ring
    change Real.log ((1 + S / P) / (1 + r / P)) / Real.log 2 =
      Real.logb 2 (1 + g i * ((P + S) / n - σSq / g i) / σSq) -
        Real.logb 2 (1 + g i * (P / n) / σSq)
    rw [Real.logb, Real.logb, ← sub_div, ← Real.log_div hA_pos.ne' hB_pos.ne', hAB]
  have hsum : Tendsto (fun P : ℝ ↦ ∑ i : ι,
      (Real.logb 2 (1 + g i * waterfillAlloc g σSq (waterfillThreshold g σSq P) i / σSq) -
        Real.logb 2 (1 + g i * (P / n) / σSq)))
      atTop (𝓝 (∑ _i : ι, (0 : ℝ))) :=
    tendsto_finsetSum Finset.univ fun i _ ↦ hterm i
  simp only [Finset.sum_const_zero] at hsum
  refine hsum.congr fun P ↦ ?_
  simp only [parallelGaussianSumRate_apply, Finset.sum_sub_distrib, n]

end EqualPowerAndAsymptotics

/-! ### 6. Non-vacuity and strict suboptimality witness on Fin 2 -/

section Witnesses

/-- Concrete two-channel witness on `Fin 2`: for channel gains `g = ![1, 4]`, noise variance
`σSq = 1`, and total power budget `P = 1 / 2`, the water-filling threshold is `3 / 4`, channel `0`
is inactive (`0` power), channel `1` receives all `1 / 2` power, and equal power `(1/4, 1/4)`
yields a strictly smaller sum rate (`log₂ (5/2) < log₂ 3`) than water-filling. -/
theorem waterfill_twoChannel_witness :
    let g : Fin 2 → ℝ := ![1, 4]
    waterfillThreshold g 1 (1 / 2) = 3 / 4 ∧
      waterfillAlloc g 1 (waterfillThreshold g 1 (1 / 2)) 0 = 0 ∧
      waterfillAlloc g 1 (waterfillThreshold g 1 (1 / 2)) 1 = 1 / 2 ∧
      parallelGaussianSumRate g 1 (fun _ ↦ (1 / 2) / (Fintype.card (Fin 2) : ℝ)) =
        Real.logb 2 (5 / 2) ∧
      parallelGaussianSumRate g 1 (waterfillAlloc g 1 (waterfillThreshold g 1 (1 / 2))) =
        Real.logb 2 3 ∧
      parallelGaussianSumRate g 1 (fun _ ↦ (1 / 2) / (Fintype.card (Fin 2) : ℝ)) <
        parallelGaussianSumRate g 1 (waterfillAlloc g 1 (waterfillThreshold g 1 (1 / 2))) := by
  intro g
  have hg_pos : ∃ i : Fin 2, 0 < g i := ⟨1, by norm_num [g]⟩
  have htot : waterfillPowerSum g 1 (3 / 4) = 1 / 2 := by
    rw [waterfillPowerSum_apply, Fin.sum_univ_two]
    have ha0 : waterfillAlloc g 1 (3 / 4) 0 = 0 :=
      waterfillAlloc_eq_zero_of_le (by norm_num [g]) (by norm_num [g])
    have ha1 : waterfillAlloc g 1 (3 / 4) 1 = 1 / 2 := by
      rw [waterfillAlloc_eq_sub (by norm_num [g]) (by norm_num [g])]
      norm_num [g]
    rw [ha0, ha1, zero_add]
  have hthr : waterfillThreshold g 1 (1 / 2) = 3 / 4 :=
    waterfillThreshold_eq_of_eq zero_lt_one (by norm_num) hg_pos (by norm_num) htot
  have ha0 : waterfillAlloc g 1 (waterfillThreshold g 1 (1 / 2)) 0 = 0 := by
    rw [hthr]
    exact waterfillAlloc_eq_zero_of_le (by norm_num [g]) (by norm_num [g])
  have ha1 : waterfillAlloc g 1 (waterfillThreshold g 1 (1 / 2)) 1 = 1 / 2 := by
    rw [hthr, waterfillAlloc_eq_sub (by norm_num [g]) (by norm_num [g])]
    norm_num [g]
  have hrate_eq : parallelGaussianSumRate g 1 (fun _ ↦ (1 / 2) / (Fintype.card (Fin 2) : ℝ)) =
      Real.logb 2 (5 / 2) := by
    rw [parallelGaussianSumRate_apply, Fin.sum_univ_two, Fintype.card_fin]
    have harg0 : (1 : ℝ) + g 0 * ((1 / 2) / ((2 : ℕ) : ℝ)) / 1 = 5 / 4 := by norm_num [g]
    have harg1 : (1 : ℝ) + g 1 * ((1 / 2) / ((2 : ℕ) : ℝ)) / 1 = 2 := by norm_num [g]
    rw [harg0, harg1, ← Real.logb_mul (by norm_num) (by norm_num)]
    norm_num
  have hrate_wf :
      parallelGaussianSumRate g 1 (waterfillAlloc g 1 (waterfillThreshold g 1 (1 / 2))) =
        Real.logb 2 3 := by
    rw [parallelGaussianSumRate_apply, Fin.sum_univ_two, ha0, ha1]
    have harg0 : (1 : ℝ) + g 0 * 0 / 1 = 1 := by norm_num [g]
    have harg1 : (1 : ℝ) + g 1 * (1 / 2) / 1 = 3 := by norm_num [g]
    rw [harg0, harg1, Real.logb_one, zero_add]
  refine ⟨hthr, ha0, ha1, hrate_eq, hrate_wf, ?_⟩
  rw [hrate_eq, hrate_wf]
  exact Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)

end Witnesses

end InformationTheory
