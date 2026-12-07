module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziqing Xie, Li-Lian Wang, Xiaodan Zhao, "On
   Exponential Convergence of Gegenbauer Interpolation and Spectral Differentiation",
   arXiv:1109.5509, https://arxiv.org/abs/1109.5509. Original paper copyright (c) 2011 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1109_5509.Defs
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Gegenbauer Polynomial Expansions on the Bernstein Ellipse and Uniform Bounds

Formalizes the Gegenbauer polynomial identities on the Joukowsky image of circles, special
parameter identities, uniform bounds on `[-1, 1]`, and Bernstein ellipse geometry from Sections 2
and 3.1 (plus Appendix B) of Xie, Wang, and Zhao (`arXiv:1109.5509`).

## Main declarations

* `Papers.arxiv_1109_5509.eval_gegenbauerPoly_joukowsky`,
  `Papers.arxiv_1109_5509.eval_gegenbauerPoly_ofReal_joukowsky`.
* `Papers.arxiv_1109_5509.coeff_gegenbauerPoly_self_eq`,
  `Papers.arxiv_1109_5509.gegenbauerCoeff_eq_sin_gamma`,
  `Papers.arxiv_1109_5509.gegenbauerCoeff_half_eq`,
  `Papers.arxiv_1109_5509.tendsto_inv_mul_gegenbauerPoly_zero`,
  `Papers.arxiv_1109_5509.eval_gegenbauerPoly_one_joukowsky`.
* `Papers.arxiv_1109_5509.abs_gegenbauerPoly_eval_le_of_pos`,
  `Papers.arxiv_1109_5509.abs_gegenbauerPoly_eval_le_of_neg`,
  `Papers.arxiv_1109_5509.exists_const_abs_gegenbauerPoly_eval_le`.
* `Papers.arxiv_1109_5509.norm_joukowsky_sub_ge_bernsteinDist`,
  `Papers.arxiv_1109_5509.norm_joukowsky_sq_sub_one_bounds`,
  `Papers.arxiv_1109_5509.bernsteinPerimeter_le`.

## Source correspondence

* `ExpConv-arXiv-Sept2011.tex` (`arXiv:1109.5509`):
  - Eq. `(2.2)` (`ExpConv-arXiv-Sept2011.tex:237`): `tendsto_inv_mul_gegenbauerPoly_zero`.
  - Eq. `(2.7)` (`ExpConv-arXiv-Sept2011.tex:269`): `abs_gegenbauerPoly_eval_le_of_pos`,
    `abs_gegenbauerPoly_eval_le_of_neg`, `exists_const_abs_gegenbauerPoly_eval_le`.
  - Eqs. `(2.16)–(2.18)` (`ExpConv-arXiv-Sept2011.tex:347–368`):
    `norm_joukowsky_sub_ge_bernsteinDist`,
    `norm_joukowsky_sq_sub_one_bounds`, `bernsteinPerimeter_le`.
  - Lemma 3.1 and Appendix B (`eqs. (3.1)–(3.2)`, `ExpConv-arXiv-Sept2011.tex:408–418,1365`):
    `eval_gegenbauerPoly_joukowsky`,
    `eval_gegenbauerPoly_ofReal_joukowsky`.
  - Remark 3.1 (`eqs. (3.3)–(3.6)`, `ExpConv-arXiv-Sept2011.tex:424–454`):
    `coeff_gegenbauerPoly_self_eq`, `gegenbauerCoeff_eq_sin_gamma`,
    `gegenbauerCoeff_half_eq`, `eval_gegenbauerPoly_one_joukowsky`.

-/

public section

noncomputable section

open Finset Polynomial Filter Topology
open scoped Nat

namespace Papers.arxiv_1109_5509

section JoukowskyExpansion

private noncomputable def joukowskyCoeffSum (lam w : ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ range (n + 1),
    gegenbauerCoeffC lam k * gegenbauerCoeffC lam (n - k) * w ^ ((n : ℤ) - 2 * (k : ℤ))

private lemma joukowskyCoeffSum_mid_identity (lam : ℂ) (j r : ℕ) :
    ((j : ℂ) + (r : ℂ) + 2) * gegenbauerCoeffC lam (j + 1) * gegenbauerCoeffC lam (r + 1) =
      ((j : ℂ) + (r : ℂ) + 1 + lam) *
        (gegenbauerCoeffC lam (j + 1) * gegenbauerCoeffC lam r +
          gegenbauerCoeffC lam j * gegenbauerCoeffC lam (r + 1)) -
      ((j : ℂ) + (r : ℂ) + 2 * lam) *
        (gegenbauerCoeffC lam j * gegenbauerCoeffC lam r) := by
  have hj := gegenbauerCoeffC_succ lam j
  have hr := gegenbauerCoeffC_succ lam r
  linear_combination
    gegenbauerCoeffC lam (r + 1) * hj + gegenbauerCoeffC lam (j + 1) * hr -
    gegenbauerCoeffC lam r * hj - gegenbauerCoeffC lam j * hr

private lemma joukowskyCoeffSum_recurrence (lam : ℂ) {w : ℂ} (hw : w ≠ 0) (m : ℕ) :
    ((m : ℂ) + 2) * joukowskyCoeffSum lam w (m + 2) =
      2 * ((m : ℂ) + 1 + lam) * Complex.joukowsky w * joukowskyCoeffSum lam w (m + 1) -
        ((m : ℂ) + 2 * lam) * joukowskyCoeffSum lam w m := by
  have hL : ((m : ℂ) + 2) * joukowskyCoeffSum lam w (m + 2) =
      ((m : ℂ) + 2) * gegenbauerCoeffC lam (m + 2) * w ^ (((m + 2 : ℕ) : ℤ)) +
      (∑ j ∈ range (m + 1),
        ((m : ℂ) + 2) * gegenbauerCoeffC lam (j + 1) * gegenbauerCoeffC lam (m + 1 - j) *
          w ^ (((m + 2 : ℕ) : ℤ) - 2 * ((j + 1 : ℕ) : ℤ))) +
      ((m : ℂ) + 2) * gegenbauerCoeffC lam (m + 2) *
        w ^ (((m + 2 : ℕ) : ℤ) - 2 * ((m + 2 : ℕ) : ℤ)) := by
    rw [joukowskyCoeffSum, sum_range_succ', sum_range_succ, mul_add, mul_add, mul_sum]
    simp only [gegenbauerCoeffC_zero, one_mul, mul_one, Nat.sub_zero, Nat.sub_self,
      Nat.cast_zero, mul_zero, sub_zero, Nat.succ_sub_succ_eq_sub, mul_assoc]
    ring
  have hW1 : w * joukowskyCoeffSum lam w (m + 1) =
      gegenbauerCoeffC lam (m + 1) * w ^ (((m + 2 : ℕ) : ℤ)) +
      ∑ j ∈ range (m + 1),
        gegenbauerCoeffC lam (j + 1) * gegenbauerCoeffC lam (m - j) *
          w ^ (((m + 2 : ℕ) : ℤ) - 2 * ((j + 1 : ℕ) : ℤ)) := by
    rw [joukowskyCoeffSum, sum_range_succ', mul_add, mul_sum, add_comm]
    congr 1
    · simp only [gegenbauerCoeffC_zero, one_mul, Nat.sub_zero, Nat.cast_zero, mul_zero, sub_zero]
      rw [mul_left_comm, ← zpow_one_add₀ hw]
      congr 2; push_cast; ring
    · refine sum_congr rfl fun j _ ↦ ?_
      simp only [Nat.succ_sub_succ_eq_sub]
      rw [mul_left_comm, ← zpow_one_add₀ hw]
      congr 2; push_cast; ring
  have hW2 : w⁻¹ * joukowskyCoeffSum lam w (m + 1) =
      (∑ j ∈ range (m + 1),
        gegenbauerCoeffC lam j * gegenbauerCoeffC lam (m + 1 - j) *
          w ^ (((m + 2 : ℕ) : ℤ) - 2 * ((j + 1 : ℕ) : ℤ))) +
      gegenbauerCoeffC lam (m + 1) *
        w ^ (((m + 2 : ℕ) : ℤ) - 2 * ((m + 2 : ℕ) : ℤ)) := by
    rw [joukowskyCoeffSum, sum_range_succ, mul_add, mul_sum]
    congr 1
    · refine sum_congr rfl fun j _ ↦ ?_
      rw [mul_left_comm, ← zpow_neg_one, ← zpow_add₀ hw]
      congr 2; push_cast; ring
    · simp only [gegenbauerCoeffC_zero, mul_one, Nat.sub_self]
      rw [mul_left_comm, ← zpow_neg_one, ← zpow_add₀ hw]
      congr 2; push_cast; ring
  have hW0 : joukowskyCoeffSum lam w m =
      ∑ j ∈ range (m + 1),
        gegenbauerCoeffC lam j * gegenbauerCoeffC lam (m - j) *
          w ^ (((m + 2 : ℕ) : ℤ) - 2 * ((j + 1 : ℕ) : ℤ)) := by
    rw [joukowskyCoeffSum]
    refine sum_congr rfl fun j _ ↦ ?_
    congr 2; push_cast; ring
  have hJ : 2 * ((m : ℂ) + 1 + lam) * Complex.joukowsky w * joukowskyCoeffSum lam w (m + 1) =
      ((m : ℂ) + 1 + lam) * (w * joukowskyCoeffSum lam w (m + 1) +
        w⁻¹ * joukowskyCoeffSum lam w (m + 1)) := by
    rw [Complex.joukowsky_def]; ring
  rw [hL, hJ, hW1, hW2, hW0]
  have h_edge : ((m : ℂ) + 2) * gegenbauerCoeffC lam (m + 2) =
      ((m : ℂ) + 1 + lam) * gegenbauerCoeffC lam (m + 1) := by
    have h := gegenbauerCoeffC_succ lam (m + 1)
    push_cast at h
    linear_combination h
  have h_mid :
      (∑ j ∈ range (m + 1),
        ((m : ℂ) + 2) * gegenbauerCoeffC lam (j + 1) * gegenbauerCoeffC lam (m + 1 - j) *
          w ^ (((m + 2 : ℕ) : ℤ) - 2 * ((j + 1 : ℕ) : ℤ))) =
      ((m : ℂ) + 1 + lam) *
        ((∑ j ∈ range (m + 1),
          gegenbauerCoeffC lam (j + 1) * gegenbauerCoeffC lam (m - j) *
            w ^ (((m + 2 : ℕ) : ℤ) - 2 * ((j + 1 : ℕ) : ℤ))) +
        (∑ j ∈ range (m + 1),
          gegenbauerCoeffC lam j * gegenbauerCoeffC lam (m + 1 - j) *
            w ^ (((m + 2 : ℕ) : ℤ) - 2 * ((j + 1 : ℕ) : ℤ)))) -
      ((m : ℂ) + 2 * lam) *
        (∑ j ∈ range (m + 1),
          gegenbauerCoeffC lam j * gegenbauerCoeffC lam (m - j) *
            w ^ (((m + 2 : ℕ) : ℤ) - 2 * ((j + 1 : ℕ) : ℤ))) := by
    rw [← sum_add_distrib, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
    set r := m - j
    have hmr : m = j + r := (Nat.add_sub_of_le hjm).symm
    have hmr1 : m + 1 - j = r + 1 := by omega
    rw [hmr1, hmr]
    have hid := joukowskyCoeffSum_mid_identity lam j r
    push_cast at hid ⊢
    linear_combination w ^ ((j : ℤ) + (r : ℤ) + 2 - 2 * ((j : ℤ) + 1)) * hid
  rw [h_edge, h_mid]
  ring

/-- **Lemma 3.1** (eqs. `(3.1)–(3.2)`, `ExpConv-arXiv-Sept2011.tex:408–418`, Appendix B):
Joukowsky-circle expansion of `C_n^λ(z)` for `z = (w + w⁻¹) / 2` and
`w ≠ 0`. -/
theorem eval_gegenbauerPoly_joukowsky (lam : ℂ) (n : ℕ) {w : ℂ} (hw : w ≠ 0) :
    (gegenbauerPoly ℂ lam n).eval (Complex.joukowsky w) =
      ∑ k ∈ range (n + 1),
        gegenbauerCoeffC lam k * gegenbauerCoeffC lam (n - k) * w ^ ((n : ℤ) - 2 * (k : ℤ)) := by
  change (gegenbauerPoly ℂ lam n).eval (Complex.joukowsky w) = joukowskyCoeffSum lam w n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [joukowskyCoeffSum]
    | 1 =>
      rw [joukowskyCoeffSum, sum_range_succ, sum_range_one]
      simp only [gegenbauerPoly_one, eval_mul, eval_C, eval_X, Complex.joukowsky_def,
        gegenbauerCoeffC_zero, gegenbauerCoeffC_one, one_mul, mul_one, Nat.sub_zero, Nat.sub_self,
        Nat.cast_one, Nat.cast_zero, mul_zero, sub_zero, zpow_one, zpow_neg,
        show (1 : ℤ) - 2 = -1 by omega]
      ring
    | m + 2 =>
      have hm2 : ((m : ℂ) + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
      have hrec := eval_gegenbauerPoly_recurrence ℂ lam m (Complex.joukowsky w)
      have hsrec := joukowskyCoeffSum_recurrence lam hw m
      rw [ih (m + 1) (by omega), ih m (by omega)] at hrec
      apply mul_left_cancel₀ hm2
      linear_combination -hrec - hsrec

/-- Real-parameter Joukowsky-circle expansion of `C_n^λ(z)` (Lemma 3.1, eq. `(3.1)`,
`ExpConv-arXiv-Sept2011.tex:408–418`). -/
theorem eval_gegenbauerPoly_ofReal_joukowsky (lam : ℝ) (n : ℕ) {w : ℂ} (hw : w ≠ 0) :
    (gegenbauerPoly ℂ (lam : ℂ) n).eval (Complex.joukowsky w) =
      ∑ k ∈ range (n + 1),
        (gegenbauerCoeff lam k : ℂ) * (gegenbauerCoeff lam (n - k) : ℂ) *
          w ^ ((n : ℤ) - 2 * (k : ℤ)) := by
  rw [eval_gegenbauerPoly_joukowsky (lam : ℂ) n hw]
  simp only [gegenbauerCoeffC_ofReal]

end JoukowskyExpansion

section SpecialParameters

/-- **Remark 3.1(a)** (`ExpConv-arXiv-Sept2011.tex:424–431`): leading coefficient identity
`[X^n] C_n^λ(X) = 2^n g_n^λ`. -/
theorem coeff_gegenbauerPoly_self_eq (lam : ℝ) (n : ℕ) :
    (gegenbauerPoly ℝ lam n).coeff n = 2 ^ n * gegenbauerCoeff lam n := by
  rw [coeff_gegenbauerPoly_self ℝ lam n, gegenbauerCoeff_def]

/-- **Remark 3.1(b)** (eq. `(3.3)`, `ExpConv-arXiv-Sept2011.tex:424–436`): reflection
formula and strict negativity for `g_k^λ` when `-1/2 < λ < 0` and `1 ≤ k`. -/
theorem gegenbauerCoeff_eq_sin_gamma {lam : ℝ} (hlam1 : -1 / 2 < lam) (hlam2 : lam < 0)
    {k : ℕ} (hk : 1 ≤ k) :
    gegenbauerCoeff lam k =
        (Real.sin (Real.pi * lam) / Real.pi) *
          (Real.Gamma ((k : ℝ) + lam) * Real.Gamma (1 - lam) / (k ! : ℝ)) ∧
      gegenbauerCoeff lam k < 0 := by
  refine ⟨?_, gegenbauerCoeff_neg hlam1 hlam2 hk⟩
  rw [gegenbauerCoeff_eq_gamma hlam1 hlam2.ne k]
  have hrefl := Real.Gamma_mul_Gamma_one_sub lam
  have hΓ1 : Real.Gamma (1 - lam) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hsin : Real.sin (Real.pi * lam) < 0 := by
    have hpos : 0 < Real.sin (-(Real.pi * lam)) :=
      Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    rw [Real.sin_neg] at hpos
    linarith
  have hΓlam : Real.Gamma lam ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hrefl
    have hdiv : Real.pi / Real.sin (Real.pi * lam) < 0 := div_neg_of_pos_of_neg Real.pi_pos hsin
    linarith
  have hinv : (Real.Gamma lam)⁻¹ = (Real.sin (Real.pi * lam) / Real.pi) * Real.Gamma (1 - lam) := by
    have h1 : Real.Gamma lam * (Real.Gamma (1 - lam) * Real.sin (Real.pi * lam)) = Real.pi := by
      have hmul := congrArg (· * Real.sin (Real.pi * lam)) hrefl
      rw [div_mul_cancel₀ _ hsin.ne] at hmul
      linarith
    field_simp [hΓlam, hΓ1, hpi]
    linarith [h1]
  calc
    Real.Gamma ((k : ℝ) + lam) / ((k ! : ℝ) * Real.Gamma lam)
        = (Real.Gamma ((k : ℝ) + lam) / (k ! : ℝ)) * (Real.Gamma lam)⁻¹ := by ring
    _ = (Real.sin (Real.pi * lam) / Real.pi) *
          (Real.Gamma ((k : ℝ) + lam) * Real.Gamma (1 - lam) / (k ! : ℝ)) := by
        rw [hinv]; ring

/-- **Remark 3.1(c)** (eq. `(3.4)`, `ExpConv-arXiv-Sept2011.tex:424–443`): closed-form
Legendre coefficient `g_k^{1/2} = (2k)! / ((k!)^2 2^{2k})`. -/
theorem gegenbauerCoeff_half_eq (k : ℕ) :
    gegenbauerCoeff (1 / 2) k = ((2 * k).factorial : ℝ) / ((k ! : ℝ) ^ 2 * (2 : ℝ) ^ (2 * k)) := by
  rw [gegenbauerCoeff_eq_gamma (by norm_num) (by norm_num) k,
    Real.Gamma_nat_add_half_eq_factorial k, Real.Gamma_one_half_eq]
  have hsqrt : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ (2 * k) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
  field_simp [hsqrt, hkf]
  exact h4.symm

/-- **Remark 3.1(d)** (eqs. `(2.2)`, `(3.5)`, `ExpConv-arXiv-Sept2011.tex:237,424–448`): Chebyshev
limit `lim_{λ → 0} λ⁻¹ C_n^λ(x) = (2 / n) T_n(x)` for `1 ≤ n`. -/
theorem tendsto_inv_mul_gegenbauerPoly_zero {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    Tendsto (fun lam : ℝ ↦ lam⁻¹ * (gegenbauerPoly ℝ lam n).eval x)
      (nhdsWithin 0 {0}ᶜ) (nhds ((2 / (n : ℝ)) * (Polynomial.Chebyshev.T ℝ n).eval x)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 =>
      have hev : ∀ᶠ lam : ℝ in nhdsWithin 0 {0}ᶜ,
          lam⁻¹ * (gegenbauerPoly ℝ lam 1).eval x =
            (2 / ((1 : ℕ) : ℝ)) * (Polynomial.Chebyshev.T ℝ (1 : ℕ)).eval x := by
        filter_upwards [self_mem_nhdsWithin] with lam hlam
        have hlam0 : lam ≠ 0 := hlam
        simp only [gegenbauerPoly_one, eval_mul, eval_C, eval_X, Nat.cast_one,
          Polynomial.Chebyshev.T_one, div_one]
        field_simp [hlam0]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    | 2 =>
      have hev : (fun lam : ℝ ↦ lam⁻¹ * (gegenbauerPoly ℝ lam 2).eval x) =ᶠ[nhdsWithin 0 {0}ᶜ]
          (fun lam : ℝ ↦ 2 * (1 + lam) * x ^ 2 - 1) := by
        filter_upwards [self_mem_nhdsWithin] with lam hlam
        have hlam0 : lam ≠ 0 := hlam
        have hrec := eval_gegenbauerPoly_recurrence ℝ lam 0 x
        simp only [gegenbauerPoly_zero, gegenbauerPoly_one, eval_one, eval_mul, eval_C, eval_X,
          Nat.cast_zero, zero_add, mul_one] at hrec
        have h2 : (gegenbauerPoly ℝ lam 2).eval x = lam * (2 * (1 + lam) * x ^ 2 - 1) := by
          linarith
        rw [h2, inv_mul_cancel_left₀ hlam0]
      refine Tendsto.congr' hev.symm ?_
      have hcont : Continuous (fun lam : ℝ ↦ 2 * (1 + lam) * x ^ 2 - 1) := by fun_prop
      have hlim := hcont.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : nhdsWithin (0 : ℝ) {0}ᶜ ≤ nhds 0)
      convert hlim using 1
      simp only [Nat.cast_ofNat, Polynomial.Chebyshev.T_two, eval_sub, eval_mul, eval_ofNat,
        eval_pow, eval_X, eval_one]
      ring_nf
    | m + 3 =>
      have hm1 : 1 ≤ m + 1 := by omega
      have hm2 : 1 ≤ m + 2 := by omega
      have ih1 := ih (m + 1) (by omega) hm1
      have ih2 := ih (m + 2) (by omega) hm2
      have hstep :
          (fun lam : ℝ ↦ lam⁻¹ * (gegenbauerPoly ℝ lam (m + 3)).eval x) =ᶠ[nhdsWithin 0 {0}ᶜ]
            (fun lam : ℝ ↦
              ((m : ℝ) + 3)⁻¹ *
                (2 * ((m : ℝ) + 2 + lam) * x * (lam⁻¹ * (gegenbauerPoly ℝ lam (m + 2)).eval x) -
                  ((m : ℝ) + 1 + 2 * lam) * (lam⁻¹ * (gegenbauerPoly ℝ lam (m + 1)).eval x))) := by
        filter_upwards [self_mem_nhdsWithin] with lam hlam
        have hlam0 : lam ≠ 0 := hlam
        have hm3 : ((m : ℝ) + 3) ≠ 0 := by positivity
        have hrec := eval_gegenbauerPoly_recurrence ℝ lam (m + 1) x
        push_cast at hrec
        have hrel : ((m : ℝ) + 3) * (gegenbauerPoly ℝ lam (m + 3)).eval x =
            2 * ((m : ℝ) + 2 + lam) * x * (gegenbauerPoly ℝ lam (m + 2)).eval x -
              ((m : ℝ) + 1 + 2 * lam) * (gegenbauerPoly ℝ lam (m + 1)).eval x := by
          linarith
        calc
          lam⁻¹ * (gegenbauerPoly ℝ lam (m + 3)).eval x
              = ((m : ℝ) + 3)⁻¹ * (lam⁻¹ * (((m : ℝ) + 3) *
                  (gegenbauerPoly ℝ lam (m + 3)).eval x)) := by
                field_simp [hm3]
          _ = ((m : ℝ) + 3)⁻¹ *
                (2 * ((m : ℝ) + 2 + lam) * x * (lam⁻¹ * (gegenbauerPoly ℝ lam (m + 2)).eval x) -
                  ((m : ℝ) + 1 + 2 * lam) * (lam⁻¹ * (gegenbauerPoly ℝ lam (m + 1)).eval x)) := by
                rw [hrel]; ring
      refine Tendsto.congr' hstep.symm ?_
      have hA_cont : Continuous (fun lam : ℝ ↦ 2 * ((m : ℝ) + 2 + lam) * x) := by fun_prop
      have hB_cont : Continuous (fun lam : ℝ ↦ ((m : ℝ) + 1 + 2 * lam)) := by fun_prop
      have hA := hA_cont.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : nhdsWithin (0 : ℝ) {0}ᶜ ≤ nhds 0)
      have hB := hB_cont.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : nhdsWithin (0 : ℝ) {0}ᶜ ≤ nhds 0)
      have hcomb := ((hA.mul ih2).sub (hB.mul ih1)).const_mul (((m : ℝ) + 3)⁻¹)
      have hm1_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
      have hm2_ne : ((m : ℝ) + 2) ≠ 0 := by positivity
      have hT := congrArg (eval x) (Polynomial.Chebyshev.T_add_two ℝ (m + 1))
      simp only [eval_sub, eval_mul, eval_ofNat, eval_X] at hT
      push_cast at hT hcomb ⊢
      rw [show (m : ℤ) + 1 + 2 = (m : ℤ) + 3 by omega,
        show (m : ℤ) + 1 + 1 = (m : ℤ) + 2 by omega] at hT
      have hrhs :
          ((m : ℝ) + 3)⁻¹ *
            (2 * ((m : ℝ) + 2 + 0) * x *
              (2 / ((m : ℝ) + 2) * (Polynomial.Chebyshev.T ℝ ((m : ℤ) + 2)).eval x) -
            ((m : ℝ) + 1 + 2 * 0) *
              (2 / ((m : ℝ) + 1) * (Polynomial.Chebyshev.T ℝ ((m : ℤ) + 1)).eval x)) =
          2 / ((m : ℝ) + 3) * (Polynomial.Chebyshev.T ℝ ((m : ℤ) + 3)).eval x := by
        rw [hT]
        field_simp [hm1_ne, hm2_ne]
        ring
      rwa [hrhs] at hcomb

/-- **Remark 3.1(e)** (eq. `(3.6)`, `ExpConv-arXiv-Sept2011.tex:424–454`): Joukowsky
expansion at `λ = 1` and agreement with Chebyshev polynomials of the second kind. -/
theorem eval_gegenbauerPoly_one_joukowsky (n : ℕ) {w : ℂ} (hw : w ≠ 0) :
    (gegenbauerPoly ℂ 1 n).eval (Complex.joukowsky w) =
      w ^ n * ∑ k ∈ range (n + 1), w ^ (-(2 * (k : ℤ))) ∧
    (gegenbauerPoly ℂ 1 n).eval (Complex.joukowsky w) =
      (Polynomial.Chebyshev.U ℂ (n : ℤ)).eval (Complex.joukowsky w) := by
  refine ⟨?_, ?_⟩
  · rw [eval_gegenbauerPoly_joukowsky 1 n hw, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    have h1 : gegenbauerCoeffC 1 k = 1 := by
      rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, gegenbauerCoeffC_ofReal,
        gegenbauerCoeff_one_param, Complex.ofReal_one]
    have h2 : gegenbauerCoeffC 1 (n - k) = 1 := by
      rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, gegenbauerCoeffC_ofReal,
        gegenbauerCoeff_one_param, Complex.ofReal_one]
    rw [h1, h2, one_mul, one_mul, sub_eq_add_neg, zpow_add₀ hw, zpow_natCast]
  · rw [Polynomial.gegenbauerPoly_one_eq_chebyshevU ℂ n]

end SpecialParameters

section UniformBounds

/-- Uniform bound `|C_n^λ(x)| ≤ C_n^λ(1)` on `[-1, 1]` for `0 < λ`
(eq. `(2.7)`, `ExpConv-arXiv-Sept2011.tex:269`). -/
theorem abs_gegenbauerPoly_eval_le_of_pos {lam : ℝ} (hlam : 0 < lam) (n : ℕ)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(gegenbauerPoly ℝ lam n).eval x| ≤ (gegenbauerPoly ℝ lam n).eval 1 :=
  Polynomial.abs_gegenbauerPoly_eval_le_eval_one hlam n hx

/-- Explicit bound on `|C_n^λ(x)|` on `[-1, 1]` for `-1/2 < λ < 0` and `1 ≤ n`. -/
theorem abs_gegenbauerPoly_eval_le_of_neg {lam : ℝ} (hlam1 : -1 / 2 < lam) (hlam2 : lam < 0)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(gegenbauerPoly ℝ lam n).eval x| ≤
      (gegenbauerPoly ℝ lam n).eval 1 + 4 * |gegenbauerCoeff lam n| := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  set θ := Real.arccos x
  have hcos : Real.cos θ = x := Real.cos_arccos hx.1 hx.2
  have hexp : ∀ t : ℝ, (gegenbauerPoly ℝ lam (m + 1)).eval (Real.cos t) =
      2 * gegenbauerCoeff lam (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * t) +
      ∑ k ∈ range m,
        gegenbauerCoeff lam (k + 1) * gegenbauerCoeff lam (m - k) *
          Real.cos ((((m + 1 : ℕ) : ℤ) - 2 * ((k + 1 : ℕ) : ℤ)) * t) := fun t ↦ by
    rw [Polynomial.gegenbauerPoly_eval_cos_eq_sum lam (m + 1) t,
      sum_range_succ', sum_range_succ]
    simp only [← gegenbauerCoeff_def]
    simp only [gegenbauerCoeff_zero, one_mul, mul_one, Nat.sub_zero, Nat.sub_self,
      Nat.cast_zero, Int.cast_zero, mul_zero, sub_zero, Nat.succ_sub_succ_eq_sub]
    have hcos_neg : Real.cos ((((m + 1 : ℕ) : ℤ) - 2 * ((m + 1 : ℕ) : ℤ)) * t) =
        Real.cos (((m + 1 : ℕ) : ℝ) * t) := by
      have harg : ((((m + 1 : ℕ) : ℤ) - 2 * ((m + 1 : ℕ) : ℤ)) : ℝ) * t =
          -(((m + 1 : ℕ) : ℝ) * t) := by push_cast; ring
      rw [harg, Real.cos_neg]
    rw [hcos_neg]
    push_cast
    ring
  have h1 := hexp 0
  simp only [mul_zero, Real.cos_zero, mul_one] at h1
  have hx_eq := hexp θ
  rw [hcos] at hx_eq
  have hpos_term : ∀ k ∈ range m,
      0 ≤ gegenbauerCoeff lam (k + 1) * gegenbauerCoeff lam (m - k) := by
    intro k hk
    have hkm : k < m := mem_range.mp hk
    have h1_neg : gegenbauerCoeff lam (k + 1) < 0 := gegenbauerCoeff_neg hlam1 hlam2 (by omega)
    have h2_neg : gegenbauerCoeff lam (m - k) < 0 := gegenbauerCoeff_neg hlam1 hlam2 (by omega)
    exact mul_nonneg_of_nonpos_of_nonpos h1_neg.le h2_neg.le
  have hsum_tri :
      |∑ k ∈ range m,
        gegenbauerCoeff lam (k + 1) * gegenbauerCoeff lam (m - k) *
          Real.cos ((((m + 1 : ℕ) : ℤ) - 2 * ((k + 1 : ℕ) : ℤ)) * θ)| ≤
      ∑ k ∈ range m, gegenbauerCoeff lam (k + 1) * gegenbauerCoeff lam (m - k) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk ↦ ?_)
    rw [abs_mul, abs_of_nonneg (hpos_term k hk)]
    exact mul_le_of_le_one_right (hpos_term k hk) (Real.abs_cos_le_one _)
  have hmain_neg : gegenbauerCoeff lam (m + 1) < 0 := gegenbauerCoeff_neg hlam1 hlam2 (by omega)
  have habs_main :
      |2 * gegenbauerCoeff lam (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ)| ≤
        2 * |gegenbauerCoeff lam (m + 1)| := by
    rw [abs_mul, abs_mul, abs_of_pos two_pos]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have hneg_abs : -gegenbauerCoeff lam (m + 1) = |gegenbauerCoeff lam (m + 1)| :=
    (abs_of_neg hmain_neg).symm
  calc
    |(gegenbauerPoly ℝ lam (m + 1)).eval x|
        ≤ |2 * gegenbauerCoeff lam (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ)| +
          |∑ k ∈ range m,
            gegenbauerCoeff lam (k + 1) * gegenbauerCoeff lam (m - k) *
              Real.cos ((((m + 1 : ℕ) : ℤ) - 2 * ((k + 1 : ℕ) : ℤ)) * θ)| := by
          rw [hx_eq]; exact abs_add_le _ _
    _ ≤ 2 * |gegenbauerCoeff lam (m + 1)| +
          ∑ k ∈ range m, gegenbauerCoeff lam (k + 1) * gegenbauerCoeff lam (m - k) := by
          linarith
    _ = (gegenbauerPoly ℝ lam (m + 1)).eval 1 + 4 * |gegenbauerCoeff lam (m + 1)| := by
          linarith [h1, hneg_abs]

private lemma exists_bound_gamma_add_div_factorial {s : ℝ} (hs : s < 0) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      |Real.Gamma ((n : ℝ) + s) / (n ! : ℝ)| ≤ C * (n : ℝ) ^ (s - 1) := by
  have heq := Real.isEquivalent_Gamma_natCast_add_one_add s
  have hlim : Tendsto (fun m : ℕ ↦ Real.Gamma ((m : ℝ) + 1 + s) / ((m : ℝ) ^ s * (m ! : ℝ)))
      atTop (nhds 1) := by
    refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp heq
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    exact (mul_pos (Real.rpow_pos_of_pos hm_pos s) (Nat.cast_pos.mpr m.factorial_pos)).ne'
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨N, hN⟩ := hlim 1 zero_lt_one
  set S0 : ℝ := ∑ m ∈ range (N + 1), |Real.Gamma ((m : ℝ) + 1 + s) / ((m : ℝ) ^ s * (m ! : ℝ))|
  have hS0 : 0 ≤ S0 := sum_nonneg fun _ _ ↦ abs_nonneg _
  set M0 : ℝ := 2 + S0
  have hratio : ∀ m : ℕ, 1 ≤ m →
      |Real.Gamma ((m : ℝ) + 1 + s) / ((m : ℝ) ^ s * (m ! : ℝ))| ≤ M0 := by
    intro m _
    by_cases hmN : N ≤ m
    · have hd := hN m hmN
      rw [Real.dist_eq] at hd
      linarith [(abs_sub_abs_le_abs_sub _ _).trans hd.le, show |(1 : ℝ)| = 1 by norm_num]
    · have hle : |Real.Gamma ((m : ℝ) + 1 + s) / ((m : ℝ) ^ s * (m ! : ℝ))| ≤ S0 :=
        single_le_sum (f := fun k : ℕ ↦
          |Real.Gamma ((k : ℝ) + 1 + s) / ((k : ℝ) ^ s * (k ! : ℝ))|)
          (fun _ _ ↦ abs_nonneg _) (mem_range.mpr (by omega))
      linarith
  refine ⟨max (|Real.Gamma (1 + s)| + 1) (M0 * (2 : ℝ) ^ (-s)), by positivity, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [Nat.cast_one, Nat.factorial_one, div_one, Real.one_rpow, mul_one]
    exact le_trans (by linarith [abs_nonneg (Real.Gamma (1 + s))]) (le_max_left _ _)
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hn_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsplit : Real.Gamma (((m + 1 : ℕ) : ℝ) + s) / (((m + 1)! : ℕ) : ℝ) =
        (Real.Gamma ((m : ℝ) + 1 + s) / ((m : ℝ) ^ s * (m ! : ℝ))) *
          ((m : ℝ) ^ s / ((m + 1 : ℕ) : ℝ)) := by
      rw [Nat.factorial_succ, Nat.cast_mul,
        show ((m + 1 : ℕ) : ℝ) + s = (m : ℝ) + 1 + s by push_cast; ring]
      field_simp [(Real.rpow_pos_of_pos hm_pos s).ne',
        (Nat.cast_ne_zero.mpr m.factorial_ne_zero), hn_pos.ne']
    have hhalf : ((m + 1 : ℕ) : ℝ) / 2 ≤ (m : ℝ) := by
      have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
      push_cast; linarith
    have hrpow_le : (m : ℝ) ^ s ≤ (((m + 1 : ℕ) : ℝ) / 2) ^ s :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hhalf hs.le
    have hdiv_rpow : (((m + 1 : ℕ) : ℝ) / 2) ^ s / ((m + 1 : ℕ) : ℝ) =
        (2 : ℝ) ^ (-s) * ((m + 1 : ℕ) : ℝ) ^ (s - 1) := by
      rw [Real.div_rpow hn_pos.le zero_le_two, Real.rpow_sub hn_pos, Real.rpow_one,
        Real.rpow_neg zero_le_two]
      ring
    rw [hsplit, abs_mul, abs_of_pos (div_pos (Real.rpow_pos_of_pos hm_pos s) hn_pos)]
    have hstep1 : |Real.Gamma ((m : ℝ) + 1 + s) / ((m : ℝ) ^ s * (m ! : ℝ))| *
        ((m : ℝ) ^ s / ((m + 1 : ℕ) : ℝ)) ≤
        M0 * ((2 : ℝ) ^ (-s) * ((m + 1 : ℕ) : ℝ) ^ (s - 1)) :=
      mul_le_mul (hratio m hm1)
        ((div_le_div_of_nonneg_right hrpow_le hn_pos.le).trans_eq hdiv_rpow)
        (by positivity) (by dsimp [M0]; linarith)
    exact hstep1.trans ((le_of_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hn_pos.le _)))

private lemma gamma_ne_zero_of_neg_one_lt {s : ℝ} (hs1 : -1 < s) (hs2 : s < 0) :
    Real.Gamma s ≠ 0 := by
  intro h0
  have h := Real.Gamma_add_one hs2.ne
  have hpos : 0 < Real.Gamma (s + 1) := Real.Gamma_pos_of_pos (by linarith)
  rw [h0, mul_zero] at h
  linarith

/-- Asymptotic decay bound `|C_n^λ(x)| ≤ D n^{λ - 1}` on `[-1, 1]` for `-1/2 < λ < 0`
(eq. `(2.7)`, `ExpConv-arXiv-Sept2011.tex:269`). -/
theorem exists_const_abs_gegenbauerPoly_eval_le {lam : ℝ} (hlam1 : -1 / 2 < lam) (hlam2 : lam < 0) :
    ∃ D > 0, ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |(gegenbauerPoly ℝ lam n).eval x| ≤ D * (n : ℝ) ^ (lam - 1) := by
  obtain ⟨C1, hC1, hbound1⟩ := exists_bound_gamma_add_div_factorial hlam2
  obtain ⟨C2, hC2, hbound2⟩ := exists_bound_gamma_add_div_factorial (show 2 * lam < 0 by linarith)
  have hΓlam := gamma_ne_zero_of_neg_one_lt (by linarith) hlam2
  have hΓ2lam := gamma_ne_zero_of_neg_one_lt (by linarith) (show 2 * lam < 0 by linarith)
  have hΓlam_inv : 0 < (|Real.Gamma lam|)⁻¹ := inv_pos.mpr (abs_pos.mpr hΓlam)
  have hΓ2lam_inv : 0 < (|Real.Gamma (2 * lam)|)⁻¹ := inv_pos.mpr (abs_pos.mpr hΓ2lam)
  set D : ℝ := 4 * (|Real.Gamma lam|)⁻¹ * C1 + (|Real.Gamma (2 * lam)|)⁻¹ * C2
  refine ⟨D, by dsimp [D]; positivity, ?_⟩
  intro n hn x hx
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hc_le : |gegenbauerCoeff lam n| ≤ (|Real.Gamma lam|)⁻¹ * C1 * (n : ℝ) ^ (lam - 1) := by
    rw [gegenbauerCoeff_eq_gamma hlam1 hlam2.ne n,
      show Real.Gamma ((n : ℝ) + lam) / ((n ! : ℝ) * Real.Gamma lam) =
        (Real.Gamma lam)⁻¹ * (Real.Gamma ((n : ℝ) + lam) / (n ! : ℝ)) by ring,
      abs_mul, abs_inv]
    exact (mul_le_mul_of_nonneg_left (hbound1 n hn) hΓlam_inv.le).trans_eq (by ring)
  have he1_eq : (gegenbauerPoly ℝ lam n).eval 1 =
      (Real.Gamma (2 * lam))⁻¹ * (Real.Gamma ((n : ℝ) + 2 * lam) / (n ! : ℝ)) := by
    rw [eval_one_gegenbauerPoly]
    have hpoch : (n ! : ℝ) * Ring.choose ((n : ℝ) + 2 * lam - 1) n =
        (ascPochhammer ℝ n).eval (2 * lam) := by
      have h : (n ! : ℝ) * Ring.multichoose (2 * lam) n = (ascPochhammer ℕ n).smeval (2 * lam) := by
        simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer (2 * lam) n
      rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval, add_comm] at h
    have hne_nat : ∀ k : ℕ, 2 * lam ≠ -(k : ℝ) := by
      intro k hk
      rcases k with _ | k
      · simp only [Nat.cast_zero, neg_zero] at hk; linarith
      · push_cast at hk; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hgam := Real.Gamma_add_nat_div_Gamma_eq (2 * lam) hne_nat (n := n)
    rw [add_comm (2 * lam) (n : ℝ), ← hpoch] at hgam
    have hkf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    field_simp [hkf, hΓ2lam] at hgam ⊢
    linarith
  have he1_le : (gegenbauerPoly ℝ lam n).eval 1 ≤
      (|Real.Gamma (2 * lam)|)⁻¹ * C2 * (n : ℝ) ^ (lam - 1) := by
    calc
      (gegenbauerPoly ℝ lam n).eval 1
          ≤ |(gegenbauerPoly ℝ lam n).eval 1| := le_abs_self _
      _ = (|Real.Gamma (2 * lam)|)⁻¹ * |Real.Gamma ((n : ℝ) + 2 * lam) / (n ! : ℝ)| := by
          rw [he1_eq, abs_mul, abs_inv]
      _ ≤ (|Real.Gamma (2 * lam)|)⁻¹ * (C2 * (n : ℝ) ^ (2 * lam - 1)) :=
          mul_le_mul_of_nonneg_left (hbound2 n hn) (by positivity)
      _ ≤ (|Real.Gamma (2 * lam)|)⁻¹ * (C2 * (n : ℝ) ^ (lam - 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) hC2.le)
            (by positivity)
      _ = (|Real.Gamma (2 * lam)|)⁻¹ * C2 * (n : ℝ) ^ (lam - 1) := by ring
  calc
    |(gegenbauerPoly ℝ lam n).eval x|
        ≤ (gegenbauerPoly ℝ lam n).eval 1 + 4 * |gegenbauerCoeff lam n| :=
          abs_gegenbauerPoly_eval_le_of_neg hlam1 hlam2 hn hx
    _ ≤ (|Real.Gamma (2 * lam)|)⁻¹ * C2 * (n : ℝ) ^ (lam - 1) +
          4 * ((|Real.Gamma lam|)⁻¹ * C1 * (n : ℝ) ^ (lam - 1)) := by linarith
    _ = D * (n : ℝ) ^ (lam - 1) := by simp only [D]; ring

end UniformBounds

section BernsteinEllipseGeometry

/-- Distance lower bound `δ_ρ ≤ ‖J(w) - x‖` (eq. `(2.18)`, `ExpConv-arXiv-Sept2011.tex:368`)
for `‖w‖ = ρ > 1` and
`x ∈ [-1, 1]`. -/
theorem norm_joukowsky_sub_ge_bernsteinDist {ρ : ℝ} (hρ : 1 < ρ) {w : ℂ} (hw : ‖w‖ = ρ)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    bernsteinDist ρ ≤ ‖Complex.joukowsky w - (x : ℂ)‖ := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ
  have hw_circ : circleMap 0 ρ w.arg = w := by
    rw [circleMap_zero, ← hw, Complex.norm_mul_exp_arg_mul_I]
  set a := Complex.bernsteinSemiMajor ρ
  set b := Complex.bernsteinSemiMinor ρ
  set c := Real.cos w.arg
  set s := Real.sin w.arg
  have hz : Complex.joukowsky w - (x : ℂ) =
      ((a * c - x : ℝ) : ℂ) + ((b * s : ℝ) : ℂ) * Complex.I := by
    rw [← hw_circ, Complex.joukowsky_circleMap_eq]
    dsimp [a, b, c, s]
    push_cast
    ring
  have hsq : ‖Complex.joukowsky w - (x : ℂ)‖ ^ 2 = (a * c - x) ^ 2 + (b * s) ^ 2 := by
    rw [hz, Complex.sq_norm, Complex.normSq_add_mul_I]
  have hab : a ^ 2 - b ^ 2 = 1 := Complex.bernsteinSemiMajor_sq_sub_bernsteinSemiMinor_sq hρ_pos.ne'
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq w.arg
  have ha1 : 1 < a := Complex.one_lt_bernsteinSemiMajor hρ
  have hcx : c * x ≤ 1 := by
    nlinarith [Real.neg_one_le_cos w.arg, Real.cos_le_one w.arg, hx.1, hx.2]
  have hdecomp : (a * c - x) ^ 2 + (b * s) ^ 2 =
      (a - 1) ^ 2 + (c - x) ^ 2 + 2 * (a - 1) * (1 - c * x) := by
    have hb2 : b ^ 2 = a ^ 2 - 1 := by linarith
    have hs2 : s ^ 2 = 1 - c ^ 2 := by linarith
    calc
      (a * c - x) ^ 2 + (b * s) ^ 2 = (a * c - x) ^ 2 + b ^ 2 * s ^ 2 := by ring
      _ = (a * c - x) ^ 2 + (a ^ 2 - 1) * (1 - c ^ 2) := by rw [hb2, hs2]
      _ = (a - 1) ^ 2 + (c - x) ^ 2 + 2 * (a - 1) * (1 - c * x) := by ring
  have hdist_eq : bernsteinDist ρ = a - 1 := by
    dsimp [a]
    rw [bernsteinDist_def, Complex.bernsteinSemiMajor_def]
  have hsq_ge : (bernsteinDist ρ) ^ 2 ≤ ‖Complex.joukowsky w - (x : ℂ)‖ ^ 2 := by
    rw [hdist_eq, hsq, hdecomp]
    nlinarith [sq_nonneg (c - x)]
  nlinarith [bernsteinDist_pos hρ, norm_nonneg (Complex.joukowsky w - (x : ℂ))]

/-- Two-sided modulus bounds `(ρ - ρ⁻¹)^2 / 4 ≤ ‖J(w)^2 - 1‖ ≤ (ρ + ρ⁻¹)^2 / 4`
(eq. `(2.16)`, `ExpConv-arXiv-Sept2011.tex:347`) on `|w| = ρ > 1`. -/
theorem norm_joukowsky_sq_sub_one_bounds {ρ : ℝ} (hρ : 1 < ρ) {w : ℂ} (hw : ‖w‖ = ρ) :
    (ρ - ρ⁻¹) ^ 2 / 4 ≤ ‖Complex.joukowsky w ^ 2 - 1‖ ∧
      ‖Complex.joukowsky w ^ 2 - 1‖ ≤ (ρ + ρ⁻¹) ^ 2 / 4 := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ
  have hw0 : w ≠ 0 := by
    intro h; rw [h, norm_zero] at hw; linarith
  have hfac : Complex.joukowsky w ^ 2 - 1 = (w - w⁻¹) ^ 2 / 4 := by
    rw [Complex.joukowsky_def]
    field_simp [hw0]
    ring
  have hnorm_eq : ‖Complex.joukowsky w ^ 2 - 1‖ = ‖w - w⁻¹‖ ^ 2 / 4 := by
    rw [hfac, norm_div, norm_pow, show ‖(4 : ℂ)‖ = 4 by norm_num]
  have hwinv : ‖w⁻¹‖ = ρ⁻¹ := by rw [norm_inv, hw]
  have hlow : ρ - ρ⁻¹ ≤ ‖w - w⁻¹‖ := by
    calc
      ρ - ρ⁻¹ = ‖w‖ - ‖w⁻¹‖ := by rw [hw, hwinv]
      _ ≤ ‖w - w⁻¹‖ := norm_sub_norm_le w w⁻¹
  have hhigh : ‖w - w⁻¹‖ ≤ ρ + ρ⁻¹ := by
    calc
      ‖w - w⁻¹‖ ≤ ‖w‖ + ‖w⁻¹‖ := norm_sub_le w w⁻¹
      _ = ρ + ρ⁻¹ := by rw [hw, hwinv]
  have hρ_sub_nonneg : 0 ≤ ρ - ρ⁻¹ := by
    have : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
    linarith
  rw [hnorm_eq]
  refine ⟨?_, ?_⟩
  · exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ hρ_sub_nonneg hlow 2) (by norm_num)
  · exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hhigh 2) (by norm_num)

private lemma hasDerivAt_joukowsky_circleMap (ρ θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.joukowsky (circleMap 0 ρ t))
      (((-Complex.bernsteinSemiMajor ρ * Real.sin θ : ℝ) : ℂ) +
        ((Complex.bernsteinSemiMinor ρ * Real.cos θ : ℝ) : ℂ) * Complex.I) θ := by
  have heq : (fun t : ℝ ↦ Complex.joukowsky (circleMap 0 ρ t)) =
      (fun t : ℝ ↦
        ((Complex.bernsteinSemiMajor ρ * Real.cos t : ℝ) : ℂ) +
          ((Complex.bernsteinSemiMinor ρ * Real.sin t : ℝ) : ℂ) * Complex.I) :=
    funext (Complex.joukowsky_circleMap_eq ρ)
  rw [heq]
  have hd1 : HasDerivAt (fun t : ℝ ↦ ((Complex.bernsteinSemiMajor ρ * Real.cos t : ℝ) : ℂ))
      ((-Complex.bernsteinSemiMajor ρ * Real.sin θ : ℝ) : ℂ) θ := by
    simpa [mul_comm, neg_mul] using
      (((Real.hasDerivAt_cos θ).const_mul (Complex.bernsteinSemiMajor ρ)).ofReal_comp)
  have hd2 : HasDerivAt
      (fun t : ℝ ↦ ((Complex.bernsteinSemiMinor ρ * Real.sin t : ℝ) : ℂ) * Complex.I)
      (((Complex.bernsteinSemiMinor ρ * Real.cos θ : ℝ) : ℂ) * Complex.I) θ := by
    simpa using
      ((((Real.hasDerivAt_sin θ).const_mul (Complex.bernsteinSemiMinor ρ)).ofReal_comp).mul_const
        Complex.I)
  exact hd1.add hd2

/-- Perimeter bound `L(E_ρ) ≤ π √(ρ^2 + ρ^{-2})` (eq. `(2.17)`, `ExpConv-arXiv-Sept2011.tex:364`)
for the
Bernstein ellipse (`1 < ρ`). -/
theorem bernsteinPerimeter_le {ρ : ℝ} (hρ : 1 < ρ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖deriv (fun t : ℝ ↦ Complex.joukowsky (circleMap 0 ρ t)) θ‖ ≤
        bernsteinPerimeterBound ρ := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ
  set a := Complex.bernsteinSemiMajor ρ
  set b := Complex.bernsteinSemiMinor ρ
  have hderiv : ∀ θ : ℝ,
      deriv (fun t : ℝ ↦ Complex.joukowsky (circleMap 0 ρ t)) θ =
        ((-a * Real.sin θ : ℝ) : ℂ) + ((b * Real.cos θ : ℝ) : ℂ) * Complex.I :=
    fun θ ↦ (hasDerivAt_joukowsky_circleMap ρ θ).deriv
  set g : ℝ → ℝ := fun θ ↦ ‖deriv (fun t : ℝ ↦ Complex.joukowsky (circleMap 0 ρ t)) θ‖
  have hcont : Continuous g := by
    have heq : g = fun θ : ℝ ↦
        ‖((-a * Real.sin θ : ℝ) : ℂ) + ((b * Real.cos θ : ℝ) : ℂ) * Complex.I‖ :=
      funext fun θ ↦ by dsimp [g]; rw [hderiv θ]
    rw [heq]; fun_prop
  have hnorm_sq : ∀ θ : ℝ,
      g θ ^ 2 = (a ^ 2 + b ^ 2) / 2 - ((a ^ 2 - b ^ 2) / 2) * Real.cos (2 * θ) := by
    intro θ
    dsimp [g]
    rw [hderiv θ, Complex.sq_norm, Complex.normSq_add_mul_I]
    have hcos2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
    have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    nlinarith
  have hint_cos : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * θ) = 0 := by
    have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ ↦ Real.sin (2 * t) / 2) (Real.cos (2 * θ)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 θ := by
        simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)
      simpa [mul_comm] using ((Real.hasDerivAt_sin (2 * θ)).comp θ h1).div_const (2 : ℝ)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun x : ℝ ↦ Real.cos (2 * x)).intervalIntegrable
        0 (2 * Real.pi))]
    simp only [mul_zero, Real.sin_zero, zero_div, sub_zero, div_eq_zero_iff, OfNat.ofNat_ne_zero,
      or_false]
    simpa [show 2 * (2 * Real.pi) = (4 : ℕ) * Real.pi by push_cast; ring] using
      Real.sin_nat_mul_pi 4
  have hint_sq :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ ^ 2 = Real.pi * ((ρ ^ 2 + ρ⁻¹ ^ 2) / 2) := by
    have hci2 : IntervalIntegrable (fun θ : ℝ ↦ ((a ^ 2 - b ^ 2) / 2) * Real.cos (2 * θ))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous fun θ : ℝ ↦
        ((a ^ 2 - b ^ 2) / 2) * Real.cos (2 * θ)).intervalIntegrable 0 (2 * Real.pi)
    rw [funext hnorm_sq, intervalIntegral.integral_sub intervalIntegrable_const hci2,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hint_cos]
    simp only [sub_zero, smul_eq_mul, mul_zero]
    have hab2 : a ^ 2 + b ^ 2 = (ρ ^ 2 + ρ⁻¹ ^ 2) / 2 := by
      simp only [a, b, Complex.bernsteinSemiMajor_def, Complex.bernsteinSemiMinor_def]; ring
    rw [hab2]; ring
  set R := Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2)
  set c := R / 2
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : R ^ 2 = ρ ^ 2 + ρ⁻¹ ^ 2 := Real.sq_sqrt (by positivity)
  have hcs_int := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    (hcont.intervalIntegrable 0 (2 * Real.pi) |>.const_mul (2 * c))
    ((hcont.pow 2).intervalIntegrable 0 (2 * Real.pi) |>.add
      (intervalIntegrable_const (c := c ^ 2) (μ := MeasureTheory.volume)))
    (fun θ _ ↦ by simp only [Pi.pow_apply]; nlinarith [sq_nonneg (g θ - c)])
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((hcont.pow 2).intervalIntegrable 0 (2 * Real.pi))
      intervalIntegrable_const] at hcs_int
  simp only [Pi.pow_apply, hint_sq, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul] at hcs_int
  have hc_sq : c ^ 2 = (ρ ^ 2 + ρ⁻¹ ^ 2) / 4 := by dsimp [c]; rw [div_pow, hR_sq]; norm_num
  have hL_eq : 2 * c * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ =
      R * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by dsimp [c]; ring
  rw [hc_sq, hL_eq] at hcs_int
  rw [bernsteinPerimeterBound_def]
  exact le_of_mul_le_mul_left (by nlinarith [Real.pi_pos] :
    R * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ ≤ R * (Real.pi * R)) hR_pos

end BernsteinEllipseGeometry

end Papers.arxiv_1109_5509
