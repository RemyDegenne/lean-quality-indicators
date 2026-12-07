module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind Rameshwar, V. Lalitha, "An
   Analysis of RPA Decoding of Reed-Muller Codes Over the BSC", arXiv:2412.08129 (v1),
   https://arxiv.org/abs/2412.08129v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_08129.HigherOrderOneDim

import PaperLib.Combinatorics.SetFamily.SupportOrder
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Decoding Radius of One-Dimensional Reed–Muller RPA Decoding

This module formalizes the decoding-radius threshold, crossover-probability equivalence,
binary symmetric channel and fixed-Hamming-weight error-correction guarantees, and Dumer
comparison for one-dimensional Recursive Projection-Aggregation (RPA) decoding of binary
Reed–Muller codes (V. Arvind Rameshwar and V. Lalitha, *An Analysis of RPA Decoding of
Reed-Muller Codes Over the BSC*, `arXiv:2412.08129v1`, Section III), proved under standard
Lean axioms.

## Main declarations

* `gammaDecode`, `gammaDecode_def`, `gammaDecode_pos`, `gammaDecode_nonneg`,
  `tendsto_gammaDecode_zero`: decoding-radius gap sequence $\gamma_m(r, \beta)$ and its
  convergence to $0$ as $m \to \infty$.
* `eq_tempradius`: exact equivalence between the exponential threshold
  $32 N^{r + 1 + \beta} \le \exp(2^{-(r + 1)} N \eta(\overline{p})^2)$ and
  $p \le (1 - \gamma_m) / 2$.
* `cor_decodingradius_bsc_le`, `cor_decodingradius_bsc`: polynomial decay $N^{-\beta}$ and
  vanishing BSC block error probability along $p_m \le (1 - \gamma_m) / 2$.
* `rpaWeightErrorProb`, `rpaWeightErrorProb_def`, `rpaWeightErrorProb_eq_zero`,
  `rpaWeightErrorProb_zero_weight`, `cor_decodingradius`: fixed-Hamming-weight error probability,
  codeword invariance, binomial-mode conditioning bound, and high-probability correction of
  $\frac{N}{2}(1 - \gamma_m - \delta)$ errors.
* `gammaDecode_gt_dumer`, `cor_decodingradius_nonvacuous_witness`: strict comparison against
  Dumer's decoding radius parameter and a concrete finite non-vacuity witness at $m = 20$.

## Source correspondence

* `main-result.tex`: lines 41–60 (`\label{cor:decodingradius}`, `gammaDecode`,
  `tendsto_gammaDecode_zero`, `eq_tempradius`,
  `cor_decodingradius_bsc_le`, `cor_decodingradius_bsc`, `rpaWeightErrorProb`,
  `rpaWeightErrorProb_eq_zero`, `cor_decodingradius`) and lines 61–65 (`gammaDecode_gt_dumer`).

## Formalization Notes

None in the results formalized in this module.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators unitInterval

namespace Papers.arxiv_2412_08129

/-! ### 1. Decoding-radius gap sequence and crossover-probability equivalence -/

/-- Decoding-radius gap sequence
$\gamma_m(r, \beta) = \left(\frac{8 (5 + m (r + 1 + \beta))}{2^{m - r} \log_2 e}\right)^{2^{-r}}$
for $\mathrm{RM}(m, r)$. -/
def gammaDecode (r m : ℕ) (β : ℝ) : ℝ :=
  ((8 * (5 + (m : ℝ) * ((r : ℝ) + 1 + β))) /
    ((2 ^ (m - r) : ℝ) * Real.logb 2 (Real.exp 1))) ^ ((1 : ℝ) / (2 ^ r : ℝ))

/-- Definitional expansion of `gammaDecode`. -/
theorem gammaDecode_def (r m : ℕ) (β : ℝ) :
    gammaDecode r m β = ((8 * (5 + (m : ℝ) * ((r : ℝ) + 1 + β))) /
      ((2 ^ (m - r) : ℝ) * Real.logb 2 (Real.exp 1))) ^ ((1 : ℝ) / (2 ^ r : ℝ)) := by rfl

private lemma logb_two_exp_one_eq : Real.logb 2 (Real.exp 1) = 1 / Real.log 2 := by
  rw [Real.logb, Real.log_exp]

private lemma logb_two_exp_one_pos : 0 < Real.logb 2 (Real.exp 1) := by
  rw [logb_two_exp_one_eq]
  exact div_pos one_pos (Real.log_pos one_lt_two)

private lemma gammaDecode_base_pos (r m : ℕ) {β : ℝ} (hβ : 0 ≤ (r : ℝ) + 1 + β) :
    0 < (8 * (5 + (m : ℝ) * ((r : ℝ) + 1 + β))) /
      ((2 ^ (m - r) : ℝ) * Real.logb 2 (Real.exp 1)) := by
  have hlog := logb_two_exp_one_pos
  have hnum : 0 < 8 * (5 + (m : ℝ) * ((r : ℝ) + 1 + β)) := by
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have := mul_nonneg hm_nonneg hβ
    linarith
  positivity

/-- Strict positivity of `gammaDecode r m β` whenever $0 \le r + 1 + \beta$. -/
theorem gammaDecode_pos (r m : ℕ) {β : ℝ} (hβ : 0 ≤ (r : ℝ) + 1 + β) :
    0 < gammaDecode r m β := by
  rw [gammaDecode_def]
  exact Real.rpow_pos_of_pos (gammaDecode_base_pos r m hβ) _

/-- Nonnegativity of `gammaDecode r m β` whenever $0 \le r + 1 + \beta$. -/
theorem gammaDecode_nonneg (r m : ℕ) {β : ℝ} (hβ : 0 ≤ (r : ℝ) + 1 + β) :
    0 ≤ gammaDecode r m β :=
  (gammaDecode_pos r m hβ).le

/-- Convergence $\lim_{m \to \infty} \gamma_m(r, \beta) = 0$ for any fixed $r : \mathbb{N}$ and
$\beta : \mathbb{R}$. -/
theorem tendsto_gammaDecode_zero (r : ℕ) (β : ℝ) :
    Tendsto (fun m ↦ gammaDecode r m β) atTop (nhds 0) := by
  have hlog : 0 < Real.logb 2 (Real.exp 1) := logb_two_exp_one_pos
  let c : ℝ := 8 * ((2 : ℝ) ^ r) / Real.logb 2 (Real.exp 1)
  have hc : 0 < c := by positivity
  let A : ℝ := 5 + |((r : ℝ) + 1 + β)|
  have hA : 0 < A := by dsimp [A]; positivity
  have ht_lin : Tendsto (fun m : ℕ ↦ c * (A * ((m : ℝ) / (2 : ℝ) ^ m))) atTop (nhds 0) := by
    have ht1 := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
    have ht2 : Tendsto (fun m : ℕ ↦ (m : ℝ) / (2 : ℝ) ^ m) atTop (nhds 0) := by
      simpa only [pow_one] using ht1
    simpa only [mul_zero] using (ht2.const_mul A).const_mul c
  let b : ℕ → ℝ := fun m ↦ (8 * (5 + (m : ℝ) * ((r : ℝ) + 1 + β))) /
    ((2 ^ (m - r) : ℝ) * Real.logb 2 (Real.exp 1))
  have hb_abs : Tendsto (fun m ↦ |b m|) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds (x := (0 : ℝ))) ht_lin
      (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (max 1 r)] with m hm
    have hm1 : 1 ≤ m := (le_max_left 1 r).trans hm
    have hrm : r ≤ m := (le_max_right 1 r).trans hm
    have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hden_pos : 0 < (2 ^ (m - r) : ℝ) * Real.logb 2 (Real.exp 1) := by positivity
    have hnum_abs : |8 * (5 + (m : ℝ) * ((r : ℝ) + 1 + β))| ≤ 8 * (A * (m : ℝ)) := by
      have h5 : |(5 : ℝ) + (m : ℝ) * ((r : ℝ) + 1 + β)| ≤ 5 + (m : ℝ) * |((r : ℝ) + 1 + β)| := by
        calc |(5 : ℝ) + (m : ℝ) * ((r : ℝ) + 1 + β)|
            ≤ |(5 : ℝ)| + |(m : ℝ) * ((r : ℝ) + 1 + β)| := abs_add_le _ _
          _ = 5 + (m : ℝ) * |((r : ℝ) + 1 + β)| := by
              rw [abs_of_nonneg (by norm_num), abs_mul, abs_of_nonneg (by linarith)]
      have h5m : 5 + (m : ℝ) * |((r : ℝ) + 1 + β)| ≤ A * (m : ℝ) := by
        dsimp [A]; nlinarith [hm_real]
      calc |8 * (5 + (m : ℝ) * ((r : ℝ) + 1 + β))|
          = 8 * |5 + (m : ℝ) * ((r : ℝ) + 1 + β)| := by
            rw [abs_mul, abs_of_nonneg (by norm_num)]
        _ ≤ 8 * (A * (m : ℝ)) := mul_le_mul_of_nonneg_left (h5.trans h5m) (by norm_num)
    have h2m_split : ((2 : ℝ) ^ (m - r))⁻¹ = (2 : ℝ) ^ r / (2 : ℝ) ^ m := by
      rw [eq_div_iff (by positivity : (2 : ℝ) ^ m ≠ 0)]
      calc ((2 : ℝ) ^ (m - r))⁻¹ * (2 : ℝ) ^ m
          = ((2 : ℝ) ^ (m - r))⁻¹ * ((2 : ℝ) ^ (m - r) * (2 : ℝ) ^ r) := by
            rw [← pow_add, Nat.sub_add_cancel hrm]
        _ = (2 : ℝ) ^ r := by field_simp [show (2 : ℝ) ^ (m - r) ≠ 0 by positivity]
    calc |b m|
        = |8 * (5 + (m : ℝ) * ((r : ℝ) + 1 + β))| /
            ((2 ^ (m - r) : ℝ) * Real.logb 2 (Real.exp 1)) := by
          dsimp [b]; rw [abs_div, abs_of_pos hden_pos]
      _ ≤ (8 * (A * (m : ℝ))) / ((2 ^ (m - r) : ℝ) * Real.logb 2 (Real.exp 1)) :=
          div_le_div_of_nonneg_right hnum_abs hden_pos.le
      _ = c * (A * ((m : ℝ) / (2 : ℝ) ^ m)) := by
          dsimp [c]; rw [div_eq_mul_inv, mul_inv, h2m_split]; ring
  let q : ℝ := (1 : ℝ) / (2 ^ r : ℝ)
  have hq : 0 < q := by dsimp [q]; positivity
  have hrpow_abs : Tendsto (fun m ↦ |b m| ^ q) atTop (nhds 0) := by
    have hcont := (Real.continuousAt_rpow (0, q) (Or.inr hq)).tendsto
    have hzero : ((0 : ℝ) ^ q) = 0 := Real.zero_rpow hq.ne'
    rw [hzero] at hcont
    exact hcont.comp (hb_abs.prodMk_nhds tendsto_const_nhds)
  have hle_abs : ∀ m : ℕ, |gammaDecode r m β| ≤ |b m| ^ q := fun m ↦ by
    rw [gammaDecode_def]
    exact Real.abs_rpow_le_abs_rpow (b m) q
  have hnorm_tend : Tendsto (fun m ↦ ‖gammaDecode r m β‖) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds (x := (0 : ℝ))) hrpow_abs
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall hle_abs)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_tend

/-- Equivalence between the exponential decoding-radius condition
$32 N^{r + 1 + \beta} \le \exp(2^{-(r + 1)} N \eta(\overline{p})^2)$ and the crossover
probability bound $p \le (1 - \gamma_m(r, \beta)) / 2$ for $2 \le r \le m$,
$-1 \le r + \beta$, and $p \in (0, 1 / 2)$. -/
theorem eq_tempradius {m r : ℕ} (hr : 2 ≤ r) (hrm : r ≤ m) {β : ℝ}
    (hβ : 0 ≤ (r : ℝ) + 1 + β) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    32 * ((2 ^ m : ℝ) ^ ((r : ℝ) + 1 + β)) ≤
        Real.exp ((2 : ℝ) ^ (-((r : ℤ) + 1)) * (2 ^ m : ℝ) *
          (eta (pIter p (r - 2))) ^ 2) ↔
      p ≤ (1 - gammaDecode r m β) / 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogb_pos : 0 < Real.logb 2 (Real.exp 1) := logb_two_exp_one_pos
  have h12p : 0 < 1 - 2 * p := by linarith [hp.2]
  have heta_sq : (eta (pIter p (r - 2))) ^ 2 = (1 - 2 * p) ^ (2 ^ r) / 4 := by
    rw [eta_pIter_eq, show (r - 2) + 1 = r - 1 by omega, div_pow, ← pow_mul,
      show 2 ^ (r - 1) * 2 = 2 ^ r by rw [mul_comm, ← pow_succ', show (r - 1) + 1 = r by omega]]
    norm_num
  have h2m_split : (2 : ℝ) ^ (-((r : ℤ) + 1)) * (2 ^ m : ℝ) = (2 ^ (m - r) : ℝ) / 2 := by
    rw [show (2 ^ m : ℝ) = (2 ^ (m - r) : ℝ) * (2 ^ r : ℝ) by
        rw [← pow_add, Nat.sub_add_cancel hrm],
      ← zpow_natCast (2 : ℝ) r]
    calc (2 : ℝ) ^ (-((r : ℤ) + 1)) * ((2 ^ (m - r) : ℝ) * (2 : ℝ) ^ (r : ℤ))
        = (2 ^ (m - r) : ℝ) * ((2 : ℝ) ^ (-((r : ℤ) + 1)) * (2 : ℝ) ^ (r : ℤ)) := by ring
      _ = (2 ^ (m - r) : ℝ) * (2 : ℝ) ^ (-1 : ℤ) := by
          rw [← zpow_add₀ (by norm_num)]; congr 2; omega
      _ = (2 ^ (m - r) : ℝ) / 2 := by norm_num; ring
  have hL_pos : 0 < 32 * ((2 ^ m : ℝ) ^ ((r : ℝ) + 1 + β)) := by positivity
  have hL_eq : 32 * ((2 ^ m : ℝ) ^ ((r : ℝ) + 1 + β)) =
      (2 : ℝ) ^ (5 + (m : ℝ) * ((r : ℝ) + 1 + β)) := by
    have h32 : (32 : ℝ) = (2 : ℝ) ^ (5 : ℝ) := by norm_num
    have hpow : (2 ^ m : ℝ) ^ ((r : ℝ) + 1 + β) =
        (2 : ℝ) ^ ((m : ℝ) * ((r : ℝ) + 1 + β)) := by
      rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul two_pos.le]
    rw [h32, hpow, ← Real.rpow_add two_pos]
  have hR_eq : Real.exp ((2 : ℝ) ^ (-((r : ℤ) + 1)) * (2 ^ m : ℝ) *
      (eta (pIter p (r - 2))) ^ 2) =
      (2 : ℝ) ^ (((2 ^ (m - r) : ℝ) * Real.logb 2 (Real.exp 1) / 8) *
        (1 - 2 * p) ^ (2 ^ r)) := by
    have hexp2 : ∀ x : ℝ, Real.exp x = (2 : ℝ) ^ (x * Real.logb 2 (Real.exp 1)) := fun x ↦ by
      rw [Real.rpow_def_of_pos two_pos, logb_two_exp_one_eq]
      congr 1; field_simp [hlog2_pos.ne']
    rw [hexp2, h2m_split, heta_sq]
    congr 1; ring
  rw [hL_eq, hR_eq, Real.rpow_le_rpow_left_iff one_lt_two]
  have hden_pos : 0 < (2 ^ (m - r) : ℝ) * Real.logb 2 (Real.exp 1) := by positivity
  have halg : 5 + (m : ℝ) * ((r : ℝ) + 1 + β) ≤
      ((2 ^ (m - r) : ℝ) * Real.logb 2 (Real.exp 1) / 8) * (1 - 2 * p) ^ (2 ^ r) ↔
      (8 * (5 + (m : ℝ) * ((r : ℝ) + 1 + β))) /
        ((2 ^ (m - r) : ℝ) * Real.logb 2 (Real.exp 1)) ≤ (1 - 2 * p) ^ (2 ^ r) := by
    rw [div_le_iff₀ hden_pos]
    constructor <;> intro h <;> linarith
  rw [halg]
  have hbase_nonneg : 0 ≤ (8 * (5 + (m : ℝ) * ((r : ℝ) + 1 + β))) /
      ((2 ^ (m - r) : ℝ) * Real.logb 2 (Real.exp 1)) :=
    (gammaDecode_base_pos r m hβ).le
  have h2r_pos : (0 : ℝ) < (2 ^ r : ℝ) := by positivity
  have hrpow_iff : (8 * (5 + (m : ℝ) * ((r : ℝ) + 1 + β))) /
      ((2 ^ (m - r) : ℝ) * Real.logb 2 (Real.exp 1)) ≤ (1 - 2 * p) ^ (2 ^ r) ↔
      gammaDecode r m β ≤ 1 - 2 * p := by
    rw [gammaDecode_def, one_div]
    rw [show ((1 - 2 * p) ^ (2 ^ r)) = ((1 - 2 * p) ^ ((2 ^ r : ℕ) : ℝ)) from
      (Real.rpow_natCast (1 - 2 * p) (2 ^ r)).symm]
    push_cast
    exact (Real.rpow_inv_le_iff_of_pos hbase_nonneg h12p.le h2r_pos).symm
  rw [hrpow_iff]
  constructor <;> intro h <;> linarith

/-! ### 2. BSC decoding-radius guarantees -/

/-- Polynomial upper bound $P_{\mathrm{err}}(\mathrm{RM}(m, r)) \le 2^{-m \beta}$ over
$\mathrm{BSC}(p)$ whenever $2 \le r \le m$, $1 \le M_{\mathrm{iter}}$, $0 \le r + 1 + \beta$,
$p \in (0, 1 / 2)$, and $p \le (1 - \gamma_m(r, \beta)) / 2$. -/
theorem cor_decodingradius_bsc_le {m r M_iter : ℕ} (hr : 2 ≤ r) (hrm : r ≤ m)
    (hM : 1 ≤ M_iter) {β : ℝ} (hβ : 0 ≤ (r : ℝ) + 1 + β) (p : unitInterval)
    (hp : (p : ℝ) ∈ Set.Ioo 0 (1 / 2)) (hp_rad : (p : ℝ) ≤ (1 - gammaDecode r m β) / 2) :
    rpaCodeErrorProb m r 1 M_iter p ≤ (2 ^ m : ℝ) ^ (-β) := by
  have hclosed := thm_rpaerror_closed hr hrm hM p hp
  have hrad := (eq_tempradius hr hrm hβ hp).mpr hp_rad
  have h2m_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have hneg_exp : Real.exp (-(2 : ℝ) ^ (-((r : ℤ) + 1)) * (2 ^ m : ℝ) *
      (eta (pIter (p : ℝ) (r - 2))) ^ 2) =
      (Real.exp ((2 : ℝ) ^ (-((r : ℤ) + 1)) * (2 ^ m : ℝ) *
        (eta (pIter (p : ℝ) (r - 2))) ^ 2))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  have hinv_le : Real.exp (-(2 : ℝ) ^ (-((r : ℤ) + 1)) * (2 ^ m : ℝ) *
      (eta (pIter (p : ℝ) (r - 2))) ^ 2) ≤
      (32 * ((2 ^ m : ℝ) ^ ((r : ℝ) + 1 + β)))⁻¹ := by
    rw [hneg_exp]
    exact inv_anti₀ (by positivity) hrad
  refine hclosed.trans ?_
  calc 32 * ((2 ^ m : ℝ) ^ (r + 1)) *
        Real.exp (-(2 : ℝ) ^ (-((r : ℤ) + 1)) * (2 ^ m : ℝ) *
          (eta (pIter (p : ℝ) (r - 2))) ^ 2)
      ≤ 32 * ((2 ^ m : ℝ) ^ (r + 1)) * (32 * ((2 ^ m : ℝ) ^ ((r : ℝ) + 1 + β)))⁻¹ :=
        mul_le_mul_of_nonneg_left hinv_le (by positivity)
    _ = (2 ^ m : ℝ) ^ (-β) := by
        have hnat : ((2 ^ m : ℝ) ^ (r + 1)) = (2 ^ m : ℝ) ^ ((r : ℝ) + 1) := by
          rw [← Real.rpow_natCast]; push_cast; rfl
        have hadd : (2 ^ m : ℝ) ^ ((r : ℝ) + 1 + β) =
            (2 ^ m : ℝ) ^ ((r : ℝ) + 1) * (2 ^ m : ℝ) ^ β := by
          rw [← Real.rpow_add h2m_pos]
        rw [hnat, hadd, Real.rpow_neg h2m_pos.le]
        have h1 : (2 ^ m : ℝ) ^ ((r : ℝ) + 1) ≠ 0 := (Real.rpow_pos_of_pos h2m_pos _).ne'
        have h2 : (2 ^ m : ℝ) ^ β ≠ 0 := (Real.rpow_pos_of_pos h2m_pos _).ne'
        field_simp [h1, h2]

private lemma rpaCodeErrorProb_nonneg' (m r k M_iter : ℕ) (p : unitInterval) :
    0 ≤ rpaCodeErrorProb m r k M_iter p := by
  rw [rpaCodeErrorProb_def]
  exact div_nonneg (finsum_nonneg fun c ↦ by rw [rpaErrorProb_def]; exact measureReal_nonneg)
    (Nat.cast_nonneg _)

/-- Vanishing BSC block error probability $\lim_{m \to \infty} P_{\mathrm{err}}(\mathrm{RM}(m, r))
= 0$ for fixed $r \ge 2$, $1 \le M_{\mathrm{iter}}$, $\beta > 0$, and crossover probabilities
$p_m \in (0, 1 / 2)$ satisfying $p_m \le (1 - \gamma_m(r, \beta)) / 2$ eventually. -/
theorem cor_decodingradius_bsc {r M_iter : ℕ} (hr : 2 ≤ r) (hM : 1 ≤ M_iter) {β : ℝ}
    (hβ : 0 < β) (p : ℕ → unitInterval)
    (hp : ∀ᶠ m in atTop, (p m : ℝ) ∈ Set.Ioo 0 (1 / 2) ∧
      (p m : ℝ) ≤ (1 - gammaDecode r m β) / 2) :
    Tendsto (fun m ↦ rpaCodeErrorProb m r 1 M_iter (p m)) atTop (nhds 0) := by
  have hβ' : 0 ≤ (r : ℝ) + 1 + β := by positivity
  have hbound : ∀ᶠ m in atTop, rpaCodeErrorProb m r 1 M_iter (p m) ≤ (2 ^ m : ℝ) ^ (-β) := by
    filter_upwards [hp, eventually_ge_atTop r] with m ⟨hp_mem, hp_rad⟩ hrm
    exact cor_decodingradius_bsc_le hr hrm hM hβ' (p m) hp_mem hp_rad
  let q : ℝ := (2 : ℝ) ^ (-β)
  have hq0 : 0 ≤ q := (Real.rpow_pos_of_pos two_pos _).le
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hpow_eq : ∀ m : ℕ, (2 ^ m : ℝ) ^ (-β) = q ^ m := fun m ↦ by
    dsimp [q]
    rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul two_pos.le, mul_comm (m : ℝ) (-β),
      Real.rpow_mul two_pos.le, Real.rpow_natCast]
  simp_rw [hpow_eq] at hbound
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
    (Eventually.of_forall fun m ↦ rpaCodeErrorProb_nonneg' m r 1 M_iter (p m)) hbound

/-! ### 3. Fixed-Hamming-weight error probability and decoding-radius theorem -/

/-- Decoding error probability upon transmitting `c ∈ RM(m, r)` corrupted by a uniformly random
binary error vector of exact Hamming weight `w`. -/
def rpaWeightErrorProb (m r k M_iter w : ℕ) (c : (Fin m → ZMod 2) → ZMod 2) : ℝ :=
  (Nat.card {ν : (Fin m → ZMod 2) → ZMod 2 //
    hammingNorm ν = w ∧ rpaDecode m r k M_iter (c + ν) ≠ c} : ℝ) /
    (Nat.card {ν : (Fin m → ZMod 2) → ZMod 2 // hammingNorm ν = w} : ℝ)

/-- Definitional expansion of `rpaWeightErrorProb`. -/
theorem rpaWeightErrorProb_def (m r k M_iter w : ℕ) (c : (Fin m → ZMod 2) → ZMod 2) :
    rpaWeightErrorProb m r k M_iter w c =
      (Nat.card {ν : (Fin m → ZMod 2) → ZMod 2 //
        hammingNorm ν = w ∧ rpaDecode m r k M_iter (c + ν) ≠ c} : ℝ) /
        (Nat.card {ν : (Fin m → ZMod 2) → ZMod 2 // hammingNorm ν = w} : ℝ) := by rfl

/-- Codeword-invariance of fixed-weight RPA decoding error probability for any `c ∈ RM(m, r)`. -/
theorem rpaWeightErrorProb_eq_zero {m r k M_iter w : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    (hdvd : k ∣ r - 1) {c : (Fin m → ZMod 2) → ZMod 2} (hc : c ∈ rmCode m r) :
    rpaWeightErrorProb m r k M_iter w c = rpaWeightErrorProb m r k M_iter w 0 := by
  rw [rpaWeightErrorProb_def, rpaWeightErrorProb_def]
  congr 2
  refine Nat.card_congr ⟨fun ν ↦ ⟨ν.1, ν.2.1, fun h0 ↦ ν.2.2 ?_⟩,
    fun ν ↦ ⟨ν.1, ν.2.1, fun hc0 ↦ ν.2.2 ?_⟩,
    fun ν ↦ Subtype.ext rfl, fun ν ↦ Subtype.ext rfl⟩
  · rw [zero_add] at h0
    rw [add_comm c ν.1, rpaDecode_add_mem hk hr hdvd ν.1 hc, h0, zero_add]
  · rw [add_comm c ν.1, rpaDecode_add_mem hk hr hdvd ν.1 hc] at hc0
    rw [zero_add]
    exact add_eq_right.mp hc0

/-- Zero-weight errors are always decoded without error since `rpaDecode m r k M_iter 0 = 0`. -/
theorem rpaWeightErrorProb_zero_weight (m r k M_iter : ℕ) :
    rpaWeightErrorProb m r k M_iter 0 0 = 0 := by
  rw [rpaWeightErrorProb_def]
  have hzero : Nat.card {ν : (Fin m → ZMod 2) → ZMod 2 //
      hammingNorm ν = 0 ∧ rpaDecode m r k M_iter (0 + ν) ≠ 0} = 0 := by
    rw [Nat.card_eq_zero]
    refine Or.inl ⟨fun ⟨ν, hν, hne⟩ ↦ ?_⟩
    rw [hammingNorm_eq_zero] at hν
    subst hν
    simp only [add_zero, rpaDecode_zero, ne_eq, not_true_eq_false] at hne
  rw [hzero, Nat.cast_zero, zero_div]

private lemma rpaWeightErrorProb_nonneg (m r k M_iter w : ℕ)
    (c : (Fin m → ZMod 2) → ZMod 2) :
    0 ≤ rpaWeightErrorProb m r k M_iter w c := by
  rw [rpaWeightErrorProb_def]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma card_hammingNorm_eq_choose (m j : ℕ) :
    Nat.card {ν : (Fin m → ZMod 2) → ZMod 2 // hammingNorm ν = j} = (2 ^ m).choose j := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h := Finset.card_filter_hammingNorm_eq (ι := Fin m → ZMod 2) (α := ZMod 2) j
  simpa [Fintype.card_fun, Fintype.card_fin, ZMod.card] using h

private lemma bscMeasure_singleton_hammingNorm {m : ℕ} (p : unitInterval)
    (ν : (Fin m → ZMod 2) → ZMod 2) :
    (bscMeasure m p).real {ν} =
      (p : ℝ) ^ (hammingNorm ν) * (1 - (p : ℝ)) ^ (2 ^ m - hammingNorm ν) := by
  classical
  have h1 : (bernoulliMeasure (1 : ZMod 2) 0 p) {1} = ENNReal.ofReal (p : ℝ) := by
    have hp : (unitInterval.toNNReal p : ENNReal) = ENNReal.ofReal (p : ℝ) :=
      ENNReal.ofReal_coe_nnreal.symm
    rw [bernoulliMeasure_def]
    simp [Measure.dirac_apply' _ (measurableSet_singleton _), hp]
  have h0 : (bernoulliMeasure (1 : ZMod 2) 0 p) {0} = ENNReal.ofReal (1 - (p : ℝ)) := by
    have hsp : (unitInterval.toNNReal (σ p) : ENNReal) = ENNReal.ofReal (1 - (p : ℝ)) := by
      rw [← unitInterval.coe_symm_eq]; exact ENNReal.ofReal_coe_nnreal.symm
    rw [bernoulliMeasure_def]
    simp [Measure.dirac_apply' _ (measurableSet_singleton _), hsp]
  have hne (x : Fin m → ZMod 2) (hx : ν x ≠ 0) : ν x = 1 := by
    have hz : ν x = 0 ∨ ν x = 1 := (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (ν x)
    exact hz.resolve_left hx
  let S₁ : Finset (Fin m → ZMod 2) := Finset.univ.filter fun x ↦ ν x ≠ 0
  let S₀ : Finset (Fin m → ZMod 2) := Finset.univ.filter fun x ↦ ν x = 0
  have hS₁ : S₁.card = hammingNorm ν := rfl
  have hS₀_eq : (Finset.univ.filter fun x ↦ ¬ ν x ≠ 0) = S₀ := by
    ext x; simp [S₀]
  have hS₀ : S₀.card = 2 ^ m - hammingNorm ν := by
    have hadd : S₁.card + S₀.card = 2 ^ m := by
      have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun x : Fin m → ZMod 2 ↦ ν x ≠ 0)
      rw [hS₀_eq] at hpart
      have hcard := Finset.card_univ (α := Fin m → ZMod 2)
      simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card] at hcard
      linarith
    omega
  rw [Measure.real_def, bscMeasure_def, Measure.pi_singleton]
  have hprod : (∏ x : Fin m → ZMod 2, bernoulliMeasure (1 : ZMod 2) 0 p {ν x}) =
      (∏ _x ∈ S₁, ENNReal.ofReal (p : ℝ)) * (∏ _x ∈ S₀, ENNReal.ofReal (1 - (p : ℝ))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun x ↦ ν x ≠ 0), hS₀_eq]
    congr 1
    · refine Finset.prod_congr rfl fun x hx ↦ ?_
      rw [hne x (Finset.mem_filter.mp hx).2, h1]
    · refine Finset.prod_congr rfl fun x hx ↦ ?_
      have hx0 : ν x = 0 := (Finset.mem_filter.mp hx).2
      rw [hx0, h0]
  rw [hprod, Finset.prod_const, Finset.prod_const, hS₁, hS₀, ENNReal.toReal_mul,
    ← ENNReal.ofReal_pow p.2.1, ← ENNReal.ofReal_pow (by linarith [p.2.2] : 0 ≤ 1 - (p : ℝ)),
    ENNReal.toReal_ofReal (pow_nonneg p.2.1 _),
    ENNReal.toReal_ofReal (pow_nonneg (by linarith [p.2.2]) _)]

private lemma binomial_mode_step_up {N w k : ℕ} (hw : w < N) (hk : k < w) :
    let p : ℝ := (w : ℝ) / (N : ℝ)
    (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k) ≤
      (N.choose (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (N - (k + 1)) := by
  intro p
  have hN_pos : 0 < N := by omega
  have hN_real : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hp_pos : 0 < p := div_pos (by exact_mod_cast (by omega : 0 < w)) hN_real
  have h1mp_pos : 0 < 1 - p := by
    dsimp [p]; rw [sub_pos, div_lt_one hN_real]; exact_mod_cast hw
  have hrec : (N.choose (k + 1) : ℝ) * ((k : ℝ) + 1) =
      (N.choose k : ℝ) * ((N : ℝ) - k) := by
    have hkN : k ≤ N := by omega
    have hnat := Nat.choose_succ_right_eq N k
    have hcast := congrArg (Nat.cast (R := ℝ)) hnat
    rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hkN] at hcast
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hNk_eq : N - k = (N - (k + 1)) + 1 := by omega
  have h1mp_eq : (1 - p) * (N : ℝ) = (N : ℝ) - (w : ℝ) := by
    dsimp [p]; field_simp [hN_real.ne']
  have hp_eq : p * (N : ℝ) = (w : ℝ) := by
    dsimp [p]; field_simp [hN_real.ne']
  have hmul_le : ((k : ℝ) + 1) * (1 - p) ≤ ((N : ℝ) - k) * p := by
    have hk_le : (k : ℝ) + 1 ≤ (w : ℝ) := by exact_mod_cast hk
    have hN_mul : (((k : ℝ) + 1) * (1 - p)) * (N : ℝ) ≤ (((N : ℝ) - k) * p) * (N : ℝ) := by
      calc (((k : ℝ) + 1) * (1 - p)) * (N : ℝ)
          = ((k : ℝ) + 1) * ((N : ℝ) - (w : ℝ)) := by rw [mul_assoc, h1mp_eq]
        _ ≤ (w : ℝ) * ((N : ℝ) - k) := by
            have hwk : (w : ℝ) - ((k : ℝ) + 1) ≥ 0 := by linarith
            have hNk : ((N : ℝ) - (k : ℝ)) ≥ (N : ℝ) - (w : ℝ) := by linarith
            have hNw : 0 ≤ (N : ℝ) - (w : ℝ) := by
              rw [sub_nonneg]; exact_mod_cast hw.le
            nlinarith
        _ = (((N : ℝ) - k) * p) * (N : ℝ) := by
            rw [mul_assoc, hp_eq, mul_comm]
    exact le_of_mul_le_mul_right hN_mul hN_real
  have hf_le : ((N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k)) * ((k : ℝ) + 1) ≤
      ((N.choose (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (N - (k + 1))) * ((k : ℝ) + 1) := by
    calc ((N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k)) * ((k : ℝ) + 1)
        = ((N.choose k : ℝ) * ((k : ℝ) + 1)) * p ^ k * (1 - p) ^ (N - (k + 1)) * (1 - p) := by
          rw [hNk_eq, pow_succ]; ring
      _ = (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - (k + 1)) * (((k : ℝ) + 1) * (1 - p)) := by
          ring
      _ ≤ (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - (k + 1)) * (((N : ℝ) - k) * p) :=
          mul_le_mul_of_nonneg_left hmul_le (by positivity)
      _ = ((N.choose k : ℝ) * ((N : ℝ) - k)) * p ^ (k + 1) * (1 - p) ^ (N - (k + 1)) := by
          rw [pow_succ]; ring
      _ = (N.choose (k + 1) : ℝ) * ((k : ℝ) + 1) * p ^ (k + 1) * (1 - p) ^ (N - (k + 1)) := by
          rw [hrec]
      _ = ((N.choose (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (N - (k + 1))) * ((k : ℝ) + 1) := by
          ring
  exact le_of_mul_le_mul_right hf_le hk1_pos

private lemma binomial_mode_step_down {N w k : ℕ} (hw0 : 0 < w) (hwk : w ≤ k) (hkN : k < N) :
    let p : ℝ := (w : ℝ) / (N : ℝ)
    (N.choose (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (N - (k + 1)) ≤
      (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k) := by
  intro p
  have hN_pos : 0 < N := by omega
  have hN_real : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hp_pos : 0 < p := div_pos (by exact_mod_cast hw0) hN_real
  have h1mp_pos : 0 < 1 - p := by
    dsimp [p]; rw [sub_pos, div_lt_one hN_real]; exact_mod_cast (by omega : w < N)
  have hrec : (N.choose (k + 1) : ℝ) * ((k : ℝ) + 1) =
      (N.choose k : ℝ) * ((N : ℝ) - k) := by
    have hnat := Nat.choose_succ_right_eq N k
    have hcast := congrArg (Nat.cast (R := ℝ)) hnat
    rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega)] at hcast
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hNk_eq : N - k = (N - (k + 1)) + 1 := by omega
  have h1mp_eq : (1 - p) * (N : ℝ) = (N : ℝ) - (w : ℝ) := by
    dsimp [p]; field_simp [hN_real.ne']
  have hp_eq : p * (N : ℝ) = (w : ℝ) := by
    dsimp [p]; field_simp [hN_real.ne']
  have hmul_le : ((N : ℝ) - k) * p ≤ ((k : ℝ) + 1) * (1 - p) := by
    have hN_mul : (((N : ℝ) - k) * p) * (N : ℝ) ≤ (((k : ℝ) + 1) * (1 - p)) * (N : ℝ) := by
      calc (((N : ℝ) - k) * p) * (N : ℝ)
          = ((N : ℝ) - k) * (w : ℝ) := by rw [mul_assoc, hp_eq]
        _ ≤ ((k : ℝ) + 1) * ((N : ℝ) - (w : ℝ)) := by
            have hwk_r : (w : ℝ) ≤ (k : ℝ) := by exact_mod_cast hwk
            have hNk_nonneg : 0 ≤ (N : ℝ) - (k : ℝ) := by
              rw [sub_nonneg]; exact_mod_cast (by omega : k ≤ N)
            nlinarith
        _ = (((k : ℝ) + 1) * (1 - p)) * (N : ℝ) := by rw [mul_assoc, h1mp_eq]
    exact le_of_mul_le_mul_right hN_mul hN_real
  have hf_le : ((N.choose (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (N - (k + 1))) *
        ((k : ℝ) + 1) ≤
      ((N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k)) * ((k : ℝ) + 1) := by
    calc ((N.choose (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (N - (k + 1))) * ((k : ℝ) + 1)
        = ((N.choose (k + 1) : ℝ) * ((k : ℝ) + 1)) * p ^ (k + 1) * (1 - p) ^ (N - (k + 1)) := by
          ring
      _ = (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - (k + 1)) * (((N : ℝ) - k) * p) := by
          rw [hrec, pow_succ]; ring
      _ ≤ (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - (k + 1)) * (((k : ℝ) + 1) * (1 - p)) :=
          mul_le_mul_of_nonneg_left hmul_le (by positivity)
      _ = ((N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k)) * ((k : ℝ) + 1) := by
          rw [hNk_eq, pow_succ]; ring
  exact le_of_mul_le_mul_right hf_le hk1_pos

private lemma binomial_mode_le {N w j : ℕ} (hw : w ≤ N) (hj : j ≤ N) :
    let p : ℝ := (w : ℝ) / (N : ℝ)
    (N.choose j : ℝ) * p ^ j * (1 - p) ^ (N - j) ≤
      (N.choose w : ℝ) * p ^ w * (1 - p) ^ (N - w) := by
  intro p
  rcases eq_or_lt_of_le (Nat.zero_le N) with rfl | hN_pos
  · have hw0 : w = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hw0; subst hj0; simp
  have hN_real : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  rcases eq_or_lt_of_le (Nat.zero_le w) with rfl | hw_pos
  · have hp0 : p = 0 := by dsimp [p]; simp
    rw [hp0]; by_cases hj0 : j = 0
    · subst hj0; simp
    · simp [zero_pow hj0]
  rcases eq_or_lt_of_le hw with rfl | hw_lt
  · have hp1 : p = 1 := by dsimp [p]; field_simp [hN_real.ne']
    rw [hp1, sub_self]; by_cases hjw : j = w
    · subst hjw; simp
    · have hwj_pos : w - j ≠ 0 := by omega
      simp [zero_pow hwj_pos]
  let f : ℕ → ℝ := fun k ↦ (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k)
  change f j ≤ f w
  rcases le_or_gt j w with hjw | hwj
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hjw
    have hd_le : ∀ t : ℕ, t ≤ d → f j ≤ f (j + t) := by
      intro t; induction t with
      | zero => intro _; exact le_rfl
      | succ t ih =>
        intro ht
        have hlt : j + t < w := by omega
        exact (ih (by omega)).trans (binomial_mode_step_up hw_lt hlt)
    simpa [hd] using hd_le d le_rfl
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hwj.le
    have hd_le : ∀ t : ℕ, t ≤ d → f (w + t) ≤ f w := by
      intro t; induction t with
      | zero => intro _; exact le_rfl
      | succ t ih =>
        intro ht
        have hlt : w + t < N := by omega
        exact (binomial_mode_step_down hw_pos (Nat.le_add_right w t) hlt).trans (ih (by omega))
    simpa [hd] using hd_le d le_rfl

private lemma binomial_mode_prob_ge {N w : ℕ} (hw : w ≤ N) :
    let p : ℝ := (w : ℝ) / (N : ℝ)
    (1 : ℝ) ≤ ((N : ℝ) + 1) * ((N.choose w : ℝ) * p ^ w * (1 - p) ^ (N - w)) := by
  intro p
  have hsum_one : ∑ j ∈ Finset.range (N + 1),
      (N.choose j : ℝ) * p ^ j * (1 - p) ^ (N - j) = 1 := by
    have hadd := add_pow p (1 - p) N
    rw [add_sub_cancel, one_pow] at hadd
    calc ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * p ^ j * (1 - p) ^ (N - j)
        = ∑ j ∈ Finset.range (N + 1), p ^ j * (1 - p) ^ (N - j) * (N.choose j : ℝ) := by
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 1 := hadd.symm
  calc (1 : ℝ)
      = ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * p ^ j * (1 - p) ^ (N - j) :=
        hsum_one.symm
    _ ≤ ∑ _j ∈ Finset.range (N + 1), (N.choose w : ℝ) * p ^ w * (1 - p) ^ (N - w) :=
        Finset.sum_le_sum fun j hj ↦
          binomial_mode_le hw (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    _ = ((N : ℝ) + 1) * ((N.choose w : ℝ) * p ^ w * (1 - p) ^ (N - w)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

private lemma bscMeasure_real_set_of_le {m r M_iter w : ℕ} (p : unitInterval)
    (hconst : ∀ ν : (Fin m → ZMod 2) → ZMod 2, hammingNorm ν = w →
      (bscMeasure m p).real {ν} = (p : ℝ) ^ w * (1 - (p : ℝ)) ^ (2 ^ m - w)) :
    let S := Finset.univ.filter fun ν : (Fin m → ZMod 2) → ZMod 2 ↦
      hammingNorm ν = w ∧ rpaDecode m r 1 M_iter ν ≠ 0
    (S.card : ℝ) * ((p : ℝ) ^ w * (1 - (p : ℝ)) ^ (2 ^ m - w)) ≤
      (bscMeasure m p).real {ν | rpaDecode m r 1 M_iter ν ≠ 0} := by
  classical
  intro S
  let E : Finset ((Fin m → ZMod 2) → ZMod 2) :=
    Finset.univ.filter fun ν ↦ rpaDecode m r 1 M_iter ν ≠ 0
  have hsub : S ⊆ E := fun ν hν ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ ν, (Finset.mem_filter.mp hν).2.2⟩
  have hsum_le : ∑ ν ∈ S, (bscMeasure m p).real {ν} ≤ ∑ ν ∈ E, (bscMeasure m p).real {ν} :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ measureReal_nonneg
  have hE_eq : (∑ ν ∈ E, (bscMeasure m p).real {ν}) =
      (bscMeasure m p).real {ν | rpaDecode m r 1 M_iter ν ≠ 0} := by
    rw [MeasureTheory.sum_measureReal_singleton]
    congr 1; ext ν; simp [E]
  calc (S.card : ℝ) * ((p : ℝ) ^ w * (1 - (p : ℝ)) ^ (2 ^ m - w))
      = ∑ _ν ∈ S, ((p : ℝ) ^ w * (1 - (p : ℝ)) ^ (2 ^ m - w)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ ν ∈ S, (bscMeasure m p).real {ν} := by
        refine Finset.sum_congr rfl fun ν hν ↦ ?_
        exact (hconst ν (Finset.mem_filter.mp hν).2.1).symm
    _ ≤ ∑ ν ∈ E, (bscMeasure m p).real {ν} := hsum_le
    _ = (bscMeasure m p).real {ν | rpaDecode m r 1 M_iter ν ≠ 0} := hE_eq

private lemma rpaWeightErrorProb_zero_le_bsc_aux {m r M_iter w : ℕ} (hr : 1 ≤ r) (hw_le : w ≤ 2 ^ m)
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hp_eq : (p : ℝ) = (w : ℝ) / (2 ^ m : ℝ)) :
    rpaWeightErrorProb m r 1 M_iter w 0 ≤
      ((2 ^ m : ℝ) + 1) * rpaCodeErrorProb m r 1 M_iter p := by
  classical
  let S : Finset ((Fin m → ZMod 2) → ZMod 2) :=
    Finset.univ.filter fun ν ↦ hammingNorm ν = w ∧ rpaDecode m r 1 M_iter ν ≠ 0
  let W : Finset ((Fin m → ZMod 2) → ZMod 2) :=
    Finset.univ.filter fun ν ↦ hammingNorm ν = w
  have hS_card : (S.card : ℝ) = (Nat.card {ν : (Fin m → ZMod 2) → ZMod 2 //
      hammingNorm ν = w ∧ rpaDecode m r 1 M_iter (0 + ν) ≠ 0} : ℝ) := by
    congr 1; simp only [zero_add, Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl
  have hW_card : (W.card : ℝ) = ((2 ^ m).choose w : ℝ) := by
    have hcard := card_hammingNorm_eq_choose m w
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard
    exact_mod_cast hcard
  have hW_pos : (0 : ℝ) < (W.card : ℝ) := by
    rw [hW_card]; exact_mod_cast Nat.choose_pos hw_le
  have hmode := binomial_mode_prob_ge (N := 2 ^ m) hw_le
  have hmode' : (1 : ℝ) ≤ ((2 ^ m : ℝ) + 1) *
      ((W.card : ℝ) * (p : ℝ) ^ w * (1 - (p : ℝ)) ^ (2 ^ m - w)) := by
    have hp_nat : (w : ℝ) / ((2 ^ m : ℕ) : ℝ) = (p : ℝ) := by
      rw [hp_eq]; push_cast; rfl
    change (1 : ℝ) ≤ (((2 ^ m : ℕ) : ℝ) + 1) *
      (((2 ^ m).choose w : ℝ) * ((w : ℝ) / ((2 ^ m : ℕ) : ℝ)) ^ w *
        (1 - (w : ℝ) / ((2 ^ m : ℕ) : ℝ)) ^ (2 ^ m - w)) at hmode
    rw [hp_nat, Nat.cast_pow, Nat.cast_ofNat, ← hW_card] at hmode
    exact hmode
  have hbsc_ge : (S.card : ℝ) * ((p : ℝ) ^ w * (1 - (p : ℝ)) ^ (2 ^ m - w)) ≤
      rpaCodeErrorProb m r 1 M_iter p := by
    rw [rpaCodeErrorProb_eq_zero le_rfl hr (one_dvd _) p, rpaErrorProb_def]
    simp only [zero_add]
    exact bscMeasure_real_set_of_le p fun ν hν ↦ by
      rw [bscMeasure_singleton_hammingNorm, hν]
  have h1mp : 0 < 1 - (p : ℝ) := by linarith
  have hprod_pos : 0 < (W.card : ℝ) * ((p : ℝ) ^ w * (1 - (p : ℝ)) ^ (2 ^ m - w)) := by positivity
  rw [rpaWeightErrorProb_def, ← hS_card]
  have hW_eq : (Nat.card {ν : (Fin m → ZMod 2) → ZMod 2 // hammingNorm ν = w} : ℝ) = W.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hW_eq]
  calc (S.card : ℝ) / (W.card : ℝ)
      = ((S.card : ℝ) * ((p : ℝ) ^ w * (1 - (p : ℝ)) ^ (2 ^ m - w))) /
          ((W.card : ℝ) * ((p : ℝ) ^ w * (1 - (p : ℝ)) ^ (2 ^ m - w))) := by
        have hne : (p : ℝ) ^ w * (1 - (p : ℝ)) ^ (2 ^ m - w) ≠ 0 := by positivity
        field_simp [hne, hW_pos.ne']
    _ ≤ rpaCodeErrorProb m r 1 M_iter p /
          ((W.card : ℝ) * ((p : ℝ) ^ w * (1 - (p : ℝ)) ^ (2 ^ m - w))) :=
        div_le_div_of_nonneg_right hbsc_ge hprod_pos.le
    _ = rpaCodeErrorProb m r 1 M_iter p *
          ((W.card : ℝ) * ((p : ℝ) ^ w * (1 - (p : ℝ)) ^ (2 ^ m - w)))⁻¹ := by
        rw [div_eq_mul_inv]
    _ ≤ rpaCodeErrorProb m r 1 M_iter p * ((2 ^ m : ℝ) + 1) := by
        refine mul_le_mul_of_nonneg_left ?_ (rpaCodeErrorProb_nonneg' m r 1 M_iter p)
        rw [inv_eq_one_div, div_le_iff₀ hprod_pos]
        linarith
    _ = ((2 ^ m : ℝ) + 1) * rpaCodeErrorProb m r 1 M_iter p := by ring

/-- Fixed-Hamming-weight decoding-radius guarantee (`main-result.tex:42-48`): for fixed $r \ge 2$,
$1 \le M_{\mathrm{iter}}$, any $\delta, \beta \in (0, 1)$, and any weight sequence $w_m \le
\frac{2^m}{2}(1 - \gamma_m(r, \beta) - \delta)$ eventually, one-dimensional RPA decoding corrects
$w_m$ errors with probability tending to $1$ as $m \to \infty$ uniformly over codewords
$c_m \in \mathrm{RM}(m, r)$. -/
theorem cor_decodingradius {r M_iter : ℕ} (hr : 2 ≤ r) (hM : 1 ≤ M_iter)
    {δ β : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    {w : ℕ → ℕ} (hw : ∀ᶠ m in atTop, (w m : ℝ) ≤
      ((2 ^ m : ℝ) / 2) * (1 - gammaDecode r m β - δ))
    (c : ∀ m : ℕ, (Fin m → ZMod 2) → ZMod 2) (hc : ∀ m : ℕ, c m ∈ rmCode m r) :
    Tendsto (fun m ↦ rpaWeightErrorProb m r 1 M_iter (w m) (c m)) atTop (nhds 0) := by
  have hγ_tend := tendsto_gammaDecode_zero r β
  have hγ2_tend := tendsto_gammaDecode_zero r (2 : ℝ)
  have hev_γ : ∀ᶠ m : ℕ in atTop, gammaDecode r m β + δ < 1 :=
    (hγ_tend.add_const δ).eventually (gt_mem_nhds (by linarith [hδ.2] : 0 + δ < 1))
  have hev_γ2 : ∀ᶠ m : ℕ in atTop, gammaDecode r m (2 : ℝ) ≤ δ :=
    (hγ2_tend.eventually (gt_mem_nhds hδ.1)).mono fun _ h ↦ h.le
  have hev_r : ∀ᶠ m : ℕ in atTop, r ≤ m := eventually_ge_atTop r
  have hbound : ∀ᶠ m : ℕ in atTop,
      rpaWeightErrorProb m r 1 M_iter (w m) (c m) ≤ (2 : ℝ) / (2 ^ m : ℝ) := by
    filter_upwards [hw, hev_γ, hev_γ2, hev_r] with m hwm hγ_lt hγ2_le hrm
    rw [rpaWeightErrorProb_eq_zero le_rfl (by omega) (one_dvd _) (hc m)]
    rcases eq_or_lt_of_le (Nat.zero_le (w m)) with hw0 | hw1
    · rw [← hw0, rpaWeightErrorProb_zero_weight]
      positivity
    · have hN_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
      have hγ_nonneg : 0 ≤ gammaDecode r m β :=
        gammaDecode_nonneg r m (by linarith [hβ.1] : 0 ≤ (r : ℝ) + 1 + β)
      have hw_lt_real : (w m : ℝ) < (2 ^ m : ℝ) / 2 := by
        have hlt : 1 - gammaDecode r m β - δ < 1 := by linarith [hδ.1]
        exact hwm.trans_lt (mul_lt_of_lt_one_right (by positivity) hlt)
      have hw_le : w m ≤ 2 ^ m := by
        have : (w m : ℝ) ≤ (2 ^ m : ℝ) := by linarith
        exact_mod_cast this
      let p : unitInterval := ⟨(w m : ℝ) / (2 ^ m : ℝ),
        div_nonneg (Nat.cast_nonneg _) hN_pos.le,
        (div_le_one hN_pos).mpr (by exact_mod_cast hw_le)⟩
      have hp0 : 0 < (p : ℝ) := div_pos (by exact_mod_cast hw1) hN_pos
      have hp_half : (p : ℝ) < 1 / 2 := by
        change (w m : ℝ) / (2 ^ m : ℝ) < 1 / 2
        rw [div_lt_iff₀ hN_pos]; linarith
      have hp_mem : (p : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨hp0, hp_half⟩
      have hw_err_le := rpaWeightErrorProb_zero_le_bsc_aux (m := m) (r := r) (M_iter := M_iter)
        (by omega) hw_le p hp0 (by linarith) rfl
      have hp_rad : (p : ℝ) ≤ (1 - gammaDecode r m (2 : ℝ)) / 2 := by
        change (w m : ℝ) / (2 ^ m : ℝ) ≤ (1 - gammaDecode r m (2 : ℝ)) / 2
        rw [div_le_iff₀ hN_pos]
        have hgap : 1 - gammaDecode r m β - δ ≤ 1 - gammaDecode r m (2 : ℝ) := by linarith
        calc (w m : ℝ)
            ≤ ((2 ^ m : ℝ) / 2) * (1 - gammaDecode r m β - δ) := hwm
          _ ≤ ((2 ^ m : ℝ) / 2) * (1 - gammaDecode r m (2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hgap (by positivity)
          _ = (1 - gammaDecode r m (2 : ℝ)) / 2 * (2 ^ m : ℝ) := by ring
      have hbsc_le : rpaCodeErrorProb m r 1 M_iter p ≤ (2 ^ m : ℝ) ^ (-(2 : ℝ)) :=
        cor_decodingradius_bsc_le hr hrm hM (by positivity) p hp_mem hp_rad
      have h2m_ge1 : (1 : ℝ) ≤ (2 ^ m : ℝ) := one_le_pow₀ (by norm_num)
      have hpow2 : (2 ^ m : ℝ) ^ (-(2 : ℝ)) = ((2 ^ m : ℝ) ^ 2)⁻¹ := by
        rw [Real.rpow_neg hN_pos.le]; norm_cast
      calc rpaWeightErrorProb m r 1 M_iter (w m) 0
          ≤ ((2 ^ m : ℝ) + 1) * rpaCodeErrorProb m r 1 M_iter p := hw_err_le
        _ ≤ ((2 ^ m : ℝ) + 1) * ((2 ^ m : ℝ) ^ (-(2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hbsc_le (by positivity)
        _ ≤ (2 * (2 ^ m : ℝ)) * ((2 ^ m : ℝ) ^ 2)⁻¹ := by
            rw [hpow2]
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (2 : ℝ) / (2 ^ m : ℝ) := by
            field_simp [hN_pos.ne']
  have htend_rhs : Tendsto (fun m : ℕ ↦ (2 : ℝ) / (2 ^ m : ℝ)) atTop (nhds 0) := by
    have hpow : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [div_eq_mul_inv, one_div, inv_pow] using hpow.const_mul (2 : ℝ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
    (Eventually.of_forall fun m ↦ rpaWeightErrorProb_nonneg m r 1 M_iter (w m) (c m)) hbound

/-! ### 4. Comparison with Dumer's decoding radius and non-vacuity witness -/

/-- Comparison with Dumer's recursive decoder (`main-result.tex:62-64`): for $2 \le r \le m$,
$1 \le m$, and $0 < \beta$,
$\left(\frac{2 m \ln 4}{2^{m - r}}\right)^{2^{-r}} <
\left(\frac{24 m}{2^{m - r} \log_2 e}\right)^{2^{-r}} \le \gamma_m(r, \beta)$. -/
theorem gammaDecode_gt_dumer {m r : ℕ} (hr : 2 ≤ r) (_hrm : r ≤ m) (hm : 1 ≤ m)
    {β : ℝ} (hβ : 0 < β) :
    ((2 * (m : ℝ) * Real.log 4) / (2 ^ (m - r) : ℝ)) ^ ((1 : ℝ) / (2 ^ r : ℝ)) <
        ((24 * (m : ℝ)) / ((2 ^ (m - r) : ℝ) * Real.logb 2 (Real.exp 1))) ^
          ((1 : ℝ) / (2 ^ r : ℝ)) ∧
      ((24 * (m : ℝ)) / ((2 ^ (m - r) : ℝ) * Real.logb 2 (Real.exp 1))) ^
          ((1 : ℝ) / (2 ^ r : ℝ)) ≤
        gammaDecode r m β := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast; ring
  have hden_pos : 0 < (2 ^ (m - r) : ℝ) * Real.logb 2 (Real.exp 1) := by
    have := logb_two_exp_one_pos; positivity
  have hlt_base : (2 * (m : ℝ) * Real.log 4) / (2 ^ (m - r) : ℝ) <
      (24 * (m : ℝ)) / ((2 ^ (m - r) : ℝ) * Real.logb 2 (Real.exp 1)) := by
    have h1 : (2 * (m : ℝ) * Real.log 4) / (2 ^ (m - r) : ℝ) =
        (4 * (m : ℝ) * Real.log 2) / (2 ^ (m - r) : ℝ) := by
      rw [hlog4]; ring
    have h2 : (24 * (m : ℝ)) / ((2 ^ (m - r) : ℝ) * Real.logb 2 (Real.exp 1)) =
        (24 * (m : ℝ) * Real.log 2) / (2 ^ (m - r) : ℝ) := by
      rw [logb_two_exp_one_eq]
      have h2m_ne : (2 ^ (m - r) : ℝ) ≠ 0 := by positivity
      field_simp [h2m_ne, hlog2_pos.ne']
    rw [h1, h2]
    exact div_lt_div_of_pos_right (by nlinarith) (by positivity)
  have hle_base : (24 * (m : ℝ)) / ((2 ^ (m - r) : ℝ) * Real.logb 2 (Real.exp 1)) ≤
      (8 * (5 + (m : ℝ) * ((r : ℝ) + 1 + β))) /
        ((2 ^ (m - r) : ℝ) * Real.logb 2 (Real.exp 1)) := by
    refine div_le_div_of_nonneg_right ?_ hden_pos.le
    have hr_real : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    nlinarith
  have hpow_pos : (0 : ℝ) < (1 : ℝ) / (2 ^ r : ℝ) := by positivity
  refine ⟨Real.rpow_lt_rpow (by positivity) hlt_base hpow_pos, ?_⟩
  rw [gammaDecode_def]
  exact Real.rpow_le_rpow (by positivity) hle_base hpow_pos.le

/-- Concrete non-vacuity witness for `cor_decodingradius` and `cor_decodingradius_bsc_le` at
$m = 20$, $r = 2$, $\beta = 1 / 2$, and $\delta = 1 / 4$: all hypotheses hold simultaneously,
$\gamma_{20}(2, 1/2) + 1/4 < 1$, and $P_{\mathrm{err}}(\mathrm{RM}(20, 2)) < 1$. -/
theorem cor_decodingradius_nonvacuous_witness :
    let r := 2
    let m := 20
    let β : ℝ := 1 / 2
    let δ : ℝ := 1 / 4
    let pVal : ℝ := (1 - gammaDecode r m β - δ) / 2
    gammaDecode r m β + δ < 1 ∧
      pVal ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      ∃ p : unitInterval, (p : ℝ) = pVal ∧
        (p : ℝ) ≤ (1 - gammaDecode r m β) / 2 ∧
        rpaCodeErrorProb m r 1 1 p ≤ (2 ^ m : ℝ) ^ (-β) ∧
        rpaCodeErrorProb m r 1 1 p < 1 := by
  dsimp only
  have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hbase_lt : (8 * (5 + ((20 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) + 1 + (1 / 2 : ℝ)))) /
      ((2 ^ (20 - 2) : ℝ) * Real.logb 2 (Real.exp 1)) < (3 / 4 : ℝ) ^ (4 : ℝ) := by
    rw [logb_two_exp_one_eq]
    have hrew : (8 * (5 + ((20 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) + 1 + (1 / 2 : ℝ)))) /
        ((2 ^ (20 - 2) : ℝ) * (1 / Real.log 2)) = (600 * Real.log 2) / 262144 := by
      field_simp [hlog2_pos.ne']
      norm_num
    rw [hrew]
    have hnum_le : 600 * Real.log 2 ≤ 600 := by linarith
    have hfrac : (600 : ℝ) / 262144 < (3 / 4 : ℝ) ^ (4 : ℝ) := by norm_num
    exact (div_le_div_of_nonneg_right hnum_le (by norm_num)).trans_lt hfrac
  have hbase_nonneg : 0 ≤ (8 * (5 + ((20 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) + 1 + (1 / 2 : ℝ)))) /
      ((2 ^ (20 - 2) : ℝ) * Real.logb 2 (Real.exp 1)) := by
    have := logb_two_exp_one_pos; positivity
  have hγ_lt : gammaDecode 2 20 (1 / 2) < 3 / 4 := by
    rw [gammaDecode_def]
    have hexp : (1 : ℝ) / (2 ^ 2 : ℝ) = (4 : ℝ)⁻¹ := by norm_num
    rw [hexp, Real.rpow_inv_lt_iff_of_pos hbase_nonneg (by norm_num) (by norm_num)]
    exact hbase_lt
  have hγ_pos : 0 < gammaDecode 2 20 (1 / 2) := gammaDecode_pos 2 20 (by norm_num)
  have hp_mem : ((1 - gammaDecode 2 20 (1 / 2) - 1 / 4) / 2) ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    ⟨by linarith, by linarith⟩
  let p : unitInterval := ⟨(1 - gammaDecode 2 20 (1 / 2) - 1 / 4) / 2,
    hp_mem.1.le, hp_mem.2.le.trans (by norm_num)⟩
  have hp_rad : (p : ℝ) ≤ (1 - gammaDecode 2 20 (1 / 2)) / 2 := by
    change (1 - gammaDecode 2 20 (1 / 2) - 1 / 4) / 2 ≤ _; linarith
  have hle := cor_decodingradius_bsc_le (by norm_num : 2 ≤ 2) (by norm_num : 2 ≤ 20)
    (by norm_num : 1 ≤ 1) (by norm_num : 0 ≤ ((2 : ℕ) : ℝ) + 1 + (1 / 2 : ℝ)) p hp_mem hp_rad
  have hpow_lt : ((2 ^ 20 : ℝ) ^ (-(1 / 2 : ℝ))) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  exact ⟨by linarith, hp_mem, p, rfl, hp_rad, hle, hle.trans_lt hpow_lt⟩

end Papers.arxiv_2412_08129

end
