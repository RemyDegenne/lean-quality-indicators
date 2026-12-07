module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Pittel, "On Constrained Matchings,
   Stable Under Random Preferences", arXiv:2406.10319, https://arxiv.org/abs/2406.10319, DOI:
   https://doi.org/10.1002/rsa.70036. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_10319.Model
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Order.Basic

import Papers.arxiv_2406_10319.ExpectedCountBounds
import Papers.arxiv_2406_10319.IntegralFormulas
import Papers.arxiv_2406_10319.MatchingBounds
import Papers.arxiv_2406_10319.SpacingSecondMoment
import Papers.arxiv_2406_10319.SupercriticalBounds
import Papers.arxiv_2406_10319.UniformSpacings
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Critical Edge-Admissibility Threshold for Complete Stable Matchings

Formalizes the critical threshold theorem (`\label{thm1}` in `arXiv:2406.10319`, Section 1.3) for
the expected count `E[S_n]` of complete stable matchings:

1. `expectedCompleteStableCount_tendsto_zero`,
   `HasConstrainedModelLaw.expectedCompleteStableCount_tendsto_zero`:
   Theorem 1(i) (`p ≤ (log^2 n / n)(1 - α log log n / log n)`, `α > 2` implies `E[S_n] → 0`).
2. `expectedCompleteStableCount_tendsto_atTop`,
   `HasConstrainedModelLaw.expectedCompleteStableCount_tendsto_atTop`:
   Theorem 1(ii) (`p ≥ log^2 n / n` implies `E[S_n] → ∞`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2406_10319

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped BigOperators ENNReal

/-! ### 1. Theorem 1(i): Subcritical Decay (`E[S_n] → 0`) -/

private lemma tendsto_log_div_id :
    Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
  have hbound : ∀ᶠ x : ℝ in atTop,
      0 ≤ Real.log x / x ∧ Real.log x / x ≤ 2 / Real.sqrt x := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
    refine ⟨div_nonneg (Real.log_nonneg hx) hx_pos.le, ?_⟩
    have hlog_eq : Real.log x = 2 * Real.log (Real.sqrt x) := by
      nth_rw 1 [← Real.sq_sqrt hx_pos.le, Real.log_pow]
      ring
    have hlog_le : Real.log x ≤ 2 * Real.sqrt x := by
      rw [hlog_eq]
      linarith [Real.log_le_sub_one_of_pos hs_pos]
    calc Real.log x / x
        ≤ (2 * Real.sqrt x) / (Real.sqrt x * Real.sqrt x) := by
          rw [Real.mul_self_sqrt hx_pos.le]
          exact div_le_div_of_nonneg_right hlog_le hx_pos.le
      _ = 2 / Real.sqrt x := by field_simp [hs_pos.ne']
  have htop : Tendsto (fun x : ℝ ↦ 2 / Real.sqrt x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_id)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

/-- **Theorem 1(i)** (`\label{thm1}`): if `α > 2` and eventually
`p(n) ≤ (log^2 n / n) (1 - α log log n / log n)`, then `expectedCompleteStableCount n (p n) → 0`. -/
theorem expectedCompleteStableCount_tendsto_zero {α : ℝ} (hα : 2 < α) {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop,
      (p n : ℝ) ≤ (Real.log n) ^ 2 / (n : ℝ) * (1 - α * Real.log (Real.log n) / Real.log n)) :
    Tendsto (fun n ↦ expectedCompleteStableCount n (p n)) atTop (𝓝 0) := by
  let β : ℝ := α / 2
  have hβ1 : 1 < β := by dsimp only [β]; linarith
  let p₀ : ℕ → ℝ := fun n ↦
    (Real.log n) ^ 2 / (n : ℝ) * (1 - α * Real.log (Real.log n) / Real.log n)
  let p' : ℕ → unitInterval := fun n ↦
    ⟨max 0 (min 1 (p₀ n)), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog_top : Tendsto (fun n : ℕ ↦ Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_top
  have hratio_log : Tendsto (fun n : ℕ ↦ Real.log (Real.log n) / Real.log n) atTop (𝓝 0) :=
    tendsto_log_div_id.comp hlog_top
  have hrpow_neg_β : Tendsto (fun n : ℕ ↦ (Real.log n) ^ (-β)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by positivity : 0 < β)).comp hlog_top
  have hrpow_β_top : Tendsto (fun n : ℕ ↦ (Real.log n) ^ β) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < β)).comp hlog_top
  have hrpow_sub_top : Tendsto (fun n : ℕ ↦ (Real.log n) ^ (β - 1)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hβ1)).comp hlog_top
  have hterm1_tend : Tendsto (fun n : ℕ ↦ Real.exp 2 * (n : ℝ) * Real.exp (-(Real.log n) ^ β))
      atTop (𝓝 0) := by
    have hexp_bot : Tendsto (fun n : ℕ ↦ Real.log n - (Real.log n) ^ β) atTop atBot := by
      have hfac : ∀ᶠ n : ℕ in atTop,
          Real.log n - (Real.log n) ^ β = Real.log n * (1 - (Real.log n) ^ (β - 1)) := by
        filter_upwards [eventually_ge_atTop 3] with n hn
        have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
        have hmul : Real.log n * (Real.log n) ^ (β - 1) = (Real.log n) ^ β := by
          nth_rw 1 [← Real.rpow_one (Real.log n)]
          rw [← Real.rpow_add hlog_pos]
          congr 1; ring
        linarith
      refine (Tendsto.atTop_mul_atBot₀ hlog_top ?_).congr' (EventuallyEq.symm hfac)
      refine tendsto_atBot.mpr fun B ↦ ?_
      filter_upwards [hrpow_sub_top.eventually_ge_atTop (1 - B)] with n hn
      linarith
    have h1 : ∀ᶠ n : ℕ in atTop,
        Real.exp 2 * (n : ℝ) * Real.exp (-(Real.log n) ^ β) =
          Real.exp 2 * Real.exp (Real.log n - (Real.log n) ^ β) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [Real.exp_sub, Real.exp_log (by positivity), Real.exp_neg]; ring
    simpa using ((Real.tendsto_exp_atBot.comp hexp_bot).const_mul (Real.exp 2)).congr'
      (EventuallyEq.symm h1)
  obtain ⟨C₀, _, hbigO⟩ := (maxSpacing_lowerTail_isBigO (ρ := Real.log 4) (d := 2)
    (Real.log_pos (by norm_num)) (by rw [Real.exp_log (by norm_num)]; norm_num)).exists_pos
  have hbound_O := hbigO.bound
  have hterm2_tend :
      Tendsto (fun n : ℕ ↦ Real.exp 2 * C₀ * (Real.log n / (n : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_log_pow_div_nat 1).const_mul (Real.exp 2 * C₀)
  have hsum_tend : Tendsto (fun n : ℕ ↦
      Real.exp 2 * (n : ℝ) * Real.exp (-(Real.log n) ^ β) +
        Real.exp 2 * C₀ * (Real.log n / (n : ℝ))) atTop (𝓝 0) := by
    simpa using hterm1_tend.add hterm2_tend
  have hbound_ev : ∀ᶠ n : ℕ in atTop,
      0 ≤ expectedCompleteStableCount n (p n) ∧
        expectedCompleteStableCount n (p n) ≤
          Real.exp 2 * (n : ℝ) * Real.exp (-(Real.log n) ^ β) +
            Real.exp 2 * C₀ * (Real.log n / (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 4, hp, hlog_top.eventually_ge_atTop 4,
      hloglog_top.eventually_ge_atTop ((Real.log 4) / (α / 2 - 1)),
      hloglog_top.eventually_ge_atTop 0,
      hratio_log.eventually_le_const (by positivity : (0 : ℝ) < 1 / (2 * α)),
      (tendsto_log_pow_div_nat 1).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4),
      hrpow_neg_β.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4),
      hrpow_β_top.eventually_ge_atTop 4, hbound_O] with
      n hn4 hpn hlog4 hll_big hll_nn hrat hlog_div hpow_neg hpow_ge hbo
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlog_pos : 0 < Real.log n := by linarith
    have hsub_ge : 1 / 2 ≤ 1 - α * Real.log (Real.log n) / Real.log n := by
      have hm := mul_le_mul_of_nonneg_left hrat (by positivity : 0 ≤ α)
      have ha_ne : α ≠ 0 := by linarith
      have : α * (1 / (2 * α)) = 1 / 2 := by field_simp [ha_ne]
      linarith [show α * Real.log (Real.log n) / Real.log n =
        α * (Real.log (Real.log n) / Real.log n) by ring]
    have hp0_pos : 0 < p₀ n := by
      dsimp only [p₀]
      exact mul_pos (div_pos (sq_pos_of_pos hlog_pos) hn_pos) (by linarith)
    have hp0_le1 : p₀ n ≤ 1 := by
      dsimp only [p₀]
      have h1 : 1 - α * Real.log (Real.log n) / Real.log n ≤ 1 := by
        have : 0 ≤ α * Real.log (Real.log n) / Real.log n := by positivity
        linarith
      exact (mul_le_of_le_one_right (div_nonneg (sq_nonneg _) hn_pos.le) h1).trans
        (log_sq_div_le_one (by omega))
    have hp'_eq : (p' n : ℝ) = p₀ n := by
      dsimp only [p']
      rw [min_eq_right hp0_le1, max_eq_right hp0_pos.le]
    have hmono : expectedCompleteStableCount n (p n) ≤ expectedCompleteStableCount n (p' n) := by
      apply expectedCompleteStableCount_mono n
      change (p n : ℝ) ≤ (p' n : ℝ)
      rw [hp'_eq]; exact hpn
    let b : ℝ := Real.log n - β * Real.log (Real.log n)
    have hll_le_log : β * Real.log (Real.log n) ≤ Real.log n / 2 := by
      have hrat' : Real.log (Real.log n) / Real.log n ≤ 1 / (2 * α) := hrat
      have hdiv : β * (Real.log (Real.log n) / Real.log n) ≤ β * (1 / (2 * α)) :=
        mul_le_mul_of_nonneg_left hrat' (by positivity)
      have hle_half : β * (1 / (2 * α)) ≤ 1 / 2 := by
        dsimp only [β]
        have ha_pos : 0 < α := by linarith
        field_simp [ha_pos.ne']
        norm_num
      have hmul : β * Real.log (Real.log n) / Real.log n ≤ 1 / 2 := by
        rw [mul_div_assoc]; exact hdiv.trans hle_half
      exact (div_le_iff₀ hlog_pos).mp hmul |>.trans_eq (by ring)
    have hb_ge : Real.log n / 2 ≤ b := by dsimp only [b]; linarith
    have hb_le : b ≤ Real.log n := by
      dsimp only [b]
      have : 0 ≤ β * Real.log (Real.log n) := mul_nonneg (by positivity) hll_nn
      linarith
    let s₀ : ℝ := b / (p' n : ℝ)
    have hbs : (p' n : ℝ) * s₀ = b := mul_div_cancel₀ b (hp'_eq ▸ hp0_pos.ne')
    have hs0_ge : 2 ≤ s₀ := by
      have hp_ub : (p' n : ℝ) ≤ (Real.log n) ^ 2 / (n : ℝ) := by
        rw [hp'_eq]; dsimp only [p₀]
        exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))
      have hdiv1 : (n : ℝ) / (2 * Real.log n) ≤ b / (p' n : ℝ) := by
        rw [le_div_iff₀ (hp'_eq ▸ hp0_pos)]
        calc (n : ℝ) / (2 * Real.log n) * (p' n : ℝ)
            ≤ (n : ℝ) / (2 * Real.log n) * ((Real.log n) ^ 2 / (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hp_ub (by positivity)
          _ = Real.log n / 2 := by field_simp [hn_pos.ne', hlog_pos.ne']
          _ ≤ b := hb_ge
      have hdiv2 : 2 ≤ (n : ℝ) / (2 * Real.log n) := by
        rw [le_div_iff₀ (by positivity)]
        have : Real.log n / (n : ℝ) ≤ 1 / 4 := by simpa using hlog_div
        rw [div_le_iff₀ hn_pos] at this
        linarith
      exact hdiv2.trans hdiv1
    have hs0_le : s₀ ≤ (n : ℝ) := by
      have hp_lb : (Real.log n) ^ 2 / (2 * (n : ℝ)) ≤ (p' n : ℝ) := by
        rw [hp'_eq]; dsimp only [p₀]
        calc (Real.log n) ^ 2 / (2 * (n : ℝ))
            = (Real.log n) ^ 2 / (n : ℝ) * (1 / 2) := by ring
          _ ≤ (Real.log n) ^ 2 / (n : ℝ) * (1 - α * Real.log (Real.log n) / Real.log n) :=
              mul_le_mul_of_nonneg_left hsub_ge (by positivity)
      dsimp only [s₀]
      rw [div_le_iff₀ (hp'_eq ▸ hp0_pos)]
      calc b ≤ Real.log n := hb_le
        _ ≤ Real.log n * (Real.log n / 2) := le_mul_of_one_le_right hlog_pos.le (by linarith)
        _ = (n : ℝ) * ((Real.log n) ^ 2 / (2 * (n : ℝ))) := by field_simp [hn_pos.ne']
        _ ≤ (n : ℝ) * (p' n : ℝ) := mul_le_mul_of_nonneg_left hp_lb hn_pos.le
    have hexp_b : Real.exp b = (n : ℝ) * (Real.log n) ^ (-β) := by
      dsimp only [b]
      rw [Real.exp_sub, Real.exp_log hn_pos, Real.rpow_def_of_pos hlog_pos,
        div_eq_mul_inv, ← Real.exp_neg]
      congr 2; ring
    have hexp_le : Real.exp ((p' n : ℝ) * s₀) ≤ (n : ℝ) / 2 := by
      rw [hbs, hexp_b]
      calc (n : ℝ) * (Real.log n) ^ (-β) ≤ (n : ℝ) * (1 / 4) :=
            mul_le_mul_of_nonneg_left hpow_neg hn_pos.le
        _ ≤ (n : ℝ) / 2 := by linarith
    have hsplit := expectedCompleteStableCount_le_split hn4 (p' n) (hp'_eq ▸ hp0_pos) hs0_ge hs0_le
      hexp_le
    rw [hbs] at hsplit
    have hterm1_bd :
        Real.exp 2 * (n : ℝ) *
          (((1 - Real.exp (-b)) ^ n / b) /
            ((n : ℝ) / (Real.exp b - 1) - 1 / b)) ≤
          Real.exp 2 * (n : ℝ) * Real.exp (-(Real.log n) ^ β) := by
      have hexp_pos_b : 0 < Real.exp b - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
      have hpow_n : (1 - Real.exp (-b)) ^ n ≤ Real.exp (-(Real.log n) ^ β) := by
        have h1e_nn : 0 ≤ 1 - Real.exp (-b) :=
          sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
        calc (1 - Real.exp (-b)) ^ n
            ≤ (Real.exp (-Real.exp (-b))) ^ n :=
              pow_le_pow_left₀ h1e_nn (Real.one_sub_le_exp_neg _) n
          _ = Real.exp (-(n : ℝ) * Real.exp (-b)) := by rw [← Real.exp_nat_mul]; congr 1; ring
          _ = Real.exp (-(Real.log n) ^ β) := by
              congr 1
              rw [Real.exp_neg, hexp_b, Real.rpow_neg hlog_pos.le]
              field_simp [hn_pos.ne']
      have hden_ge1 : 1 ≤ (n : ℝ) / (Real.exp b - 1) - 1 / b := by
        have h1 : (Real.log n) ^ β ≤ (n : ℝ) / (Real.exp b - 1) := by
          rw [le_div_iff₀ hexp_pos_b]
          calc (Real.log n) ^ β * (Real.exp b - 1)
              ≤ (Real.log n) ^ β * Real.exp b :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = (Real.log n) ^ β * ((n : ℝ) * (Real.log n) ^ (-β)) := by rw [hexp_b]
            _ = (n : ℝ) := by
                rw [mul_left_comm, Real.rpow_neg hlog_pos.le, mul_inv_cancel₀
                  (Real.rpow_pos_of_pos hlog_pos β).ne', mul_one]
        have h2 : 1 / b ≤ 1 / 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
        linarith
      have hnum_le : (1 - Real.exp (-b)) ^ n / b ≤ Real.exp (-(Real.log n) ^ β) :=
        (div_le_self (pow_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) _)
          (by linarith)).trans hpow_n
      have hdiv_le : ((1 - Real.exp (-b)) ^ n / b) /
            ((n : ℝ) / (Real.exp b - 1) - 1 / b) ≤ Real.exp (-(Real.log n) ^ β) :=
        div_le_of_le_mul₀ (by linarith) (Real.exp_pos _).le
          (hnum_le.trans (le_mul_of_one_le_right (Real.exp_pos _).le hden_ge1))
      exact mul_le_mul_of_nonneg_left hdiv_le (by positivity)
    have hs0_inv_le : s₀⁻¹ ≤ (n : ℝ)⁻¹ * (Real.log ((n : ℝ) / Real.log n) - Real.log 4) := by
      have hs0_inv_eq : s₀⁻¹ = (n : ℝ)⁻¹ *
          (Real.log n * (Real.log n - α * Real.log (Real.log n)) / b) := by
        dsimp only [s₀]
        rw [inv_div, hp'_eq]; dsimp only [p₀]
        field_simp [hn_pos.ne', hlog_pos.ne', (by linarith : b ≠ 0)]
      have hnum_alg : Real.log n * (Real.log n - α * Real.log (Real.log n)) ≤
          (Real.log n - (α - β) * Real.log (Real.log n)) * b := by
        dsimp only [b]
        have hsq : 0 ≤ β * (α - β) * (Real.log (Real.log n)) ^ 2 := by
          have : 0 ≤ α - β := by dsimp only [β]; linarith
          positivity
        linarith [show (Real.log n - (α - β) * Real.log (Real.log n)) *
            (Real.log n - β * Real.log (Real.log n)) -
            Real.log n * (Real.log n - α * Real.log (Real.log n)) =
            β * (α - β) * (Real.log (Real.log n)) ^ 2 by ring]
      have hrat_le : Real.log n * (Real.log n - α * Real.log (Real.log n)) / b ≤
          Real.log n - (α - β) * Real.log (Real.log n) :=
        (div_le_iff₀ (by linarith)).mpr hnum_alg
      have hlog_cmp : Real.log n - (α - β) * Real.log (Real.log n) ≤
          Real.log ((n : ℝ) / Real.log n) - Real.log 4 := by
        rw [Real.log_div hn_pos.ne' hlog_pos.ne']
        have hαβ : Real.log 4 ≤ (α / 2 - 1) * Real.log (Real.log n) :=
          (div_le_iff₀' (by linarith : 0 < α / 2 - 1)).mp hll_big
        dsimp only [β]; linarith
      rw [hs0_inv_eq]
      exact mul_le_mul_of_nonneg_left (hrat_le.trans hlog_cmp) (inv_nonneg.mpr hn_pos.le)
    have hprob_le : (uniformSpacingsLaw n).real {v | maxSpacing v ≤ s₀⁻¹} ≤
        C₀ * (n : ℝ) ^ (-2 : ℝ) := by
      have _ := isProbabilityMeasure_uniformSpacingsLaw (by omega : 1 ≤ n)
      have hmono_ev : (uniformSpacingsLaw n).real {v | maxSpacing v ≤ s₀⁻¹} ≤
          (uniformSpacingsLaw n).real
            {v | maxSpacing v ≤ (n : ℝ)⁻¹ * (Real.log ((n : ℝ) / Real.log n) - Real.log 4)} :=
        measureReal_mono (fun _ hv ↦ hv.trans hs0_inv_le) (measure_ne_top _ _)
      rw [Real.norm_of_nonneg measureReal_nonneg,
        Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le (-2 : ℝ))] at hbo
      exact hmono_ev.trans hbo
    have hterm2_bd : Real.exp 2 * (n : ℝ) * Real.log ((n : ℝ) / s₀) *
          (uniformSpacingsLaw n).real {v | maxSpacing v ≤ s₀⁻¹} ≤
        Real.exp 2 * C₀ * (Real.log n / (n : ℝ)) := by
      have hlog_div_le : Real.log ((n : ℝ) / s₀) ≤ Real.log n := by
        refine Real.log_le_log (div_pos hn_pos (by linarith)) ?_
        exact div_le_self hn_pos.le (by linarith)
      have hpow2 : (n : ℝ) * (n : ℝ) ^ (-2 : ℝ) = (n : ℝ)⁻¹ := by
        rw [show (-2 : ℝ) = (-1 : ℝ) - 1 by norm_num, Real.rpow_sub hn_pos, Real.rpow_one,
          Real.rpow_neg_one]
        field_simp [hn_pos.ne']
      calc Real.exp 2 * (n : ℝ) * Real.log ((n : ℝ) / s₀) *
            (uniformSpacingsLaw n).real {v | maxSpacing v ≤ s₀⁻¹}
          ≤ Real.exp 2 * (n : ℝ) * Real.log n * (C₀ * (n : ℝ) ^ (-2 : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hlog_div_le (by positivity)) hprob_le
              measureReal_nonneg (by positivity)
        _ = Real.exp 2 * C₀ * (Real.log n * ((n : ℝ) * (n : ℝ) ^ (-2 : ℝ))) := by ring
        _ = Real.exp 2 * C₀ * (Real.log n / (n : ℝ)) := by rw [hpow2, div_eq_mul_inv]
    refine ⟨expectedCompleteStableCount_nonneg n (p n), ?_⟩
    exact hmono.trans (hsplit.trans (add_le_add hterm1_bd hterm2_bd))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tend
    (hbound_ev.mono fun _ h ↦ h.1) (hbound_ev.mono fun _ h ↦ h.2)

/-- Transfer of Theorem 1(i) to any sequence of probability spaces satisfying
`HasConstrainedModelLaw`. -/
theorem HasConstrainedModelLaw.expectedCompleteStableCount_tendsto_zero {α : ℝ} (hα : 2 < α)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {X Y : ∀ n, Fin n → Fin n → Ω n → ℝ} {A : ∀ n, Fin n → Fin n → Ω n → Bool}
    {p : ℕ → unitInterval}
    (hmodel : ∀ n, HasConstrainedModelLaw (P n) (X n) (Y n) (A n) (p n))
    (hp : ∀ᶠ n : ℕ in atTop,
      (p n : ℝ) ≤ (Real.log n) ^ 2 / (n : ℝ) * (1 - α * Real.log (Real.log n) / Real.log n)) :
    Tendsto (fun n ↦ ∫ ω, (completeStableCount (fun i j ↦ X n i j ω) (fun i j ↦ Y n i j ω)
      (fun i j ↦ A n i j ω) : ℝ) ∂P n) atTop (𝓝 0) := by
  refine (Papers.arxiv_2406_10319.expectedCompleteStableCount_tendsto_zero hα hp).congr
    fun n ↦ ((hmodel n).integral_completeStableCount_eq).symm

/-! ### 2. Theorem 1(ii): Supercritical Growth (`E[S_n] → ∞`) -/

/-- **Theorem 1(ii)** (`\label{thm1}`): if eventually `p(n) ≥ log^2 n / n`, then
`expectedCompleteStableCount n (p n) → ∞`. -/
theorem expectedCompleteStableCount_tendsto_atTop {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, (Real.log n) ^ 2 / (n : ℝ) ≤ (p n : ℝ)) :
    Tendsto (fun n ↦ expectedCompleteStableCount n (p n)) atTop atTop := by
  let p₀ : ℕ → unitInterval := fun n ↦
    ⟨max 0 (min 1 ((Real.log n) ^ 2 / (n : ℝ))), le_max_left _ _,
      max_le zero_le_one (min_le_left _ _)⟩
  let ω₁ : ℕ → ℝ := fun n ↦ Real.log (Real.log n)
  let ω₂ : ℕ → ℝ := fun n ↦ ω₁ n / 2
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hω₁_top : Tendsto ω₁ atTop atTop := Real.tendsto_log_atTop.comp hlog_top
  have hω₂_top : Tendsto ω₂ atTop atTop :=
    (Tendsto.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2) hω₁_top).congr
      (fun _ ↦ by dsimp only [ω₂]; ring)
  have hmax_tend : Tendsto (fun n ↦ (uniformSpacingsLaw n).real
      {v | maxSpacing v ≤ (n : ℝ)⁻¹ * Real.log ((n : ℝ) * ω₂ n)}) atTop (𝓝 1) :=
    (maxSpacing_upperTail_tendsto_one hω₂_top).1
  have hssq_tend : Tendsto (fun n ↦ (uniformSpacingsLaw n).real
      {v | sumSqSpacing v ≤ 3 / (n : ℝ)}) atTop (𝓝 1) :=
    prob_sumSqSpacing_le_three_div_tendsto_one
  have hinter_prob_ge : ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) ≤ (uniformSpacingsLaw n).real
        {v | maxSpacing v ≤ (n : ℝ)⁻¹ * Real.log ((n : ℝ) * ω₂ n) ∧
          sumSqSpacing v ≤ 3 / (n : ℝ)} := by
    have hsum1 : Tendsto (fun n ↦
        (1 - (uniformSpacingsLaw n).real
          {v | maxSpacing v ≤ (n : ℝ)⁻¹ * Real.log ((n : ℝ) * ω₂ n)}) +
        (1 - (uniformSpacingsLaw n).real {v | sumSqSpacing v ≤ 3 / (n : ℝ)})) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hmax_tend).add
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hssq_tend)
    filter_upwards [eventually_ge_atTop 1,
      hsum1.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with n hn hsub
    have _ := isProbabilityMeasure_uniformSpacingsLaw hn
    let A : Set (Fin n → ℝ) := {v | maxSpacing v ≤ (n : ℝ)⁻¹ * Real.log ((n : ℝ) * ω₂ n)}
    let B : Set (Fin n → ℝ) := {v | sumSqSpacing v ≤ 3 / (n : ℝ)}
    have hmA : MeasurableSet A := measurableSet_le measurable_maxSpacing measurable_const
    have hmB : MeasurableSet B := measurableSet_le measurable_sumSqSpacing measurable_const
    have hcompl_AB : (uniformSpacingsLaw n).real (A ∩ B)ᶜ ≤
        (1 - (uniformSpacingsLaw n).real A) + (1 - (uniformSpacingsLaw n).real B) := by
      calc (uniformSpacingsLaw n).real (A ∩ B)ᶜ
          = (uniformSpacingsLaw n).real (Aᶜ ∪ Bᶜ) := by rw [Set.compl_inter]
        _ ≤ (uniformSpacingsLaw n).real Aᶜ + (uniformSpacingsLaw n).real Bᶜ :=
            measureReal_union_le Aᶜ Bᶜ
        _ = (1 - (uniformSpacingsLaw n).real A) + (1 - (uniformSpacingsLaw n).real B) := by
            rw [measureReal_compl hmA, measureReal_compl hmB, probReal_univ]
    have hcompl_eq : 1 - (uniformSpacingsLaw n).real (A ∩ B) =
        (uniformSpacingsLaw n).real (A ∩ B)ᶜ := by
      rw [measureReal_compl (hmA.inter hmB), probReal_univ]
    have hAB_eq : {v | maxSpacing v ≤ (n : ℝ)⁻¹ * Real.log ((n : ℝ) * ω₂ n) ∧
        sumSqSpacing v ≤ 3 / (n : ℝ)} = A ∩ B := rfl
    rw [hAB_eq]; linarith
  have hlogω_div : Tendsto (fun n : ℕ ↦ Real.log (ω₁ n) / Real.log n) atTop (𝓝 0) := by
    have h0 : ∀ᶠ n : ℕ in atTop, 0 ≤ Real.log (ω₁ n) / Real.log n ∧
        Real.log (ω₁ n) / Real.log n ≤ Real.log (Real.log n) / Real.log n := by
      filter_upwards [eventually_ge_atTop 4, hω₁_top.eventually_ge_atTop 1,
        hlog_top.eventually_ge_atTop 2] with n _ hω1 hlog2
      have hll_pos : 0 < Real.log n := by linarith
      refine ⟨div_nonneg (Real.log_nonneg hω1) hll_pos.le, ?_⟩
      exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) (Real.log_le_self hll_pos.le))
        hll_pos.le
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_log_div_id.comp hlog_top) (h0.mono fun _ h ↦ h.1) (h0.mono fun _ h ↦ h.2)
  have hconst_c : 0 < Real.exp (-8) * Real.log 2 / 4 := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  have hgrow : Tendsto (fun n : ℕ ↦
      (Real.exp (-8) * Real.log 2 / 4) * ((n : ℝ) / (Real.log n) ^ 3)) atTop atTop := by
    refine Tendsto.const_mul_atTop hconst_c ?_
    have hinv : Tendsto (fun n : ℕ ↦ ((Real.log n) ^ 3 / (n : ℝ))⁻¹) atTop atTop := by
      refine Tendsto.inv_tendsto_nhdsGT_zero ?_
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_log_pow_div_nat 3, ?_⟩
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
      exact div_pos (pow_pos (Real.log_pos hn1) 3) (by positivity)
    exact hinv.congr fun n ↦ inv_div ((Real.log n) ^ 3) (n : ℝ)
  have hlb_ev : ∀ᶠ n : ℕ in atTop,
      (Real.exp (-8) * Real.log 2 / 4) * ((n : ℝ) / (Real.log n) ^ 3) ≤
        expectedCompleteStableCount n (p n) := by
    filter_upwards [eventually_ge_atTop 4, hp, hω₂_top.eventually_ge_atTop 2,
      hlog_top.eventually_ge_atTop 2,
      (tendsto_log_pow_div_nat 2).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 6),
      hlogω_div.eventually_le_const (by norm_num : (0 : ℝ) < 1),
      hinter_prob_ge] with
      n hn4 hpn hω2 hlog2 hp_sixth hlogω1 hinter_p
    have hn1 : 1 ≤ n := by omega
    have hlog_pos : 0 < Real.log n := by linarith
    have hp0_eq : (p₀ n : ℝ) = (Real.log n) ^ 2 / (n : ℝ) := by
      dsimp only [p₀]
      rw [min_eq_right (log_sq_div_le_one hn1), max_eq_right (by positivity)]
    have hmono : expectedCompleteStableCount n (p₀ n) ≤ expectedCompleteStableCount n (p n) := by
      apply expectedCompleteStableCount_mono n
      change (p₀ n : ℝ) ≤ (p n : ℝ)
      rw [hp0_eq]; exact hpn
    have hω₁_eq : 2 * ω₂ n = Real.log (Real.log n) := by dsimp only [ω₂, ω₁]; ring
    have hlog_ω1_le : Real.log (2 * ω₂ n) ≤ Real.log n := by
      rw [hω₁_eq]
      exact (div_le_one hlog_pos).mp hlogω1
    have hdiag_lb := diagStabilityProb_supercritical_step hn4 (p₀ n) hp0_eq
      (hp0_eq ▸ hp_sixth) hω2 hlog_pos hω₁_eq hlog_ω1_le hinter_p
    have hfac_eq : (n.factorial : ℝ) * (((n - 1).factorial : ℝ)⁻¹) = (n : ℝ) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
      rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, mul_assoc,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), mul_one, Nat.cast_add,
        Nat.cast_one]
    calc (Real.exp (-8) * Real.log 2 / 4) * ((n : ℝ) / (Real.log n) ^ 3)
        = (n.factorial : ℝ) * (((n - 1).factorial : ℝ)⁻¹ *
            ((Real.exp (-8) * Real.log 2 / 4) / (Real.log n) ^ 3)) := by
            rw [← mul_assoc, hfac_eq]; ring
      _ ≤ (n.factorial : ℝ) * diagStabilityProb n (p₀ n : ℝ) := by gcongr
      _ = expectedCompleteStableCount n (p₀ n) := (expectedCompleteStableCount_eq n (p₀ n)).symm
      _ ≤ expectedCompleteStableCount n (p n) := hmono
  exact tendsto_atTop_mono' atTop hlb_ev hgrow

/-- Transfer of Theorem 1(ii) to any sequence of probability spaces satisfying
`HasConstrainedModelLaw`. -/
theorem HasConstrainedModelLaw.expectedCompleteStableCount_tendsto_atTop
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {X Y : ∀ n, Fin n → Fin n → Ω n → ℝ} {A : ∀ n, Fin n → Fin n → Ω n → Bool}
    {p : ℕ → unitInterval}
    (hmodel : ∀ n, HasConstrainedModelLaw (P n) (X n) (Y n) (A n) (p n))
    (hp : ∀ᶠ n : ℕ in atTop, (Real.log n) ^ 2 / (n : ℝ) ≤ (p n : ℝ)) :
    Tendsto (fun n ↦ ∫ ω, (completeStableCount (fun i j ↦ X n i j ω) (fun i j ↦ Y n i j ω)
      (fun i j ↦ A n i j ω) : ℝ) ∂P n) atTop atTop := by
  refine (Papers.arxiv_2406_10319.expectedCompleteStableCount_tendsto_atTop hp).congr
    fun n ↦ ((hmodel n).integral_completeStableCount_eq).symm

end Papers.arxiv_2406_10319
