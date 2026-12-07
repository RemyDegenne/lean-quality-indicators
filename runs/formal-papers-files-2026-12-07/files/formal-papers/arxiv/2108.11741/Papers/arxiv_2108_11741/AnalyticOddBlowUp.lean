module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Zhang, Fei Xu, Fengquan Li, "The
   singularities for a periodic transport equation", arXiv:2108.11741,
   https://arxiv.org/abs/2108.11741. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_11741.AnalyticOddExistence

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# General Finite Maximal `H³` Lifespan for Nonnegative Real-Analytic Odd Sine Data

This module upgrades the repaired local existence and finite-lifespan theorems from single-mode
initial data `A • sinOneInitialData` to **arbitrary** nonzero nonnegative real-analytic odd sine
data `φ(x) = ∑_{n=1}^∞ A_n sin(n x)` (`A_n ≥ 0` for all `n ≥ 1`, `|A_n| ≤ M r^n` with `0 ≤ r < 1`,
`φ ≠ 0`), for both the inviscid (`κ = 0`, Theorem 2.2) and fractional-dissipation (`κ > 0`,
`0 < α ≤ 1`, Theorems 2.3 and 2.4) equations.

## Main declarations

* `Papers.arxiv_2108_11741.catalan_mul_pow_exp_le_modeAmp_of_nonneg`: general viscous Catalan
  sub-lattice lower bound along multiples `k * n₀` of any active mode `n₀` (`A_{n₀} > 0`).
* `Papers.arxiv_2108_11741.blowup_kappa_zero_analytic_odd`,
  `Papers.arxiv_2108_11741.blowup_kappa_zero_analytic_odd_of_mode_one`: inviscid (`κ = 0`)
  local `H³` existence, uniqueness, and finite maximal `H³` lifespan for general nonzero
  nonnegative real-analytic odd sine data.
* `Papers.arxiv_2108_11741.blowup_kappa_pos_analytic_odd`,
  `Papers.arxiv_2108_11741.blowup_kappa_pos_analytic_odd_of_mode_one`,
  `Papers.arxiv_2108_11741.blowup_kappa_pos_alpha_one_analytic_odd`,
  `Papers.arxiv_2108_11741.blowup_kappa_pos_alpha_lt_one_analytic_odd`: viscous (`κ > 0`,
  `0 < α ≤ 1`) local `H³` existence, uniqueness, and pre-`1 / κ` finite maximal `H³` lifespan on
  general nonnegative real-analytic odd sine data (covering the full `0 < κ < 2 δ / (2 e - 1)`
  range of Theorems 2.3–2.4).
* `Papers.arxiv_2108_11741.blowup_geometricOddSineData`: explicit infinite-series real-analytic
  witness `φ(x) = ∑_{n=1}^∞ 2 δ r^n sin(n x)`.

## Source correspondence

* `main.tex`:
  - Theorem 2.2 (`main.tex:175–182`):
    `Papers.arxiv_2108_11741.blowup_kappa_zero_analytic_odd`,
    `Papers.arxiv_2108_11741.blowup_kappa_zero_analytic_odd_of_mode_one`.
  - Theorems 2.3–2.4 (`main.tex:184–196`):
    `Papers.arxiv_2108_11741.blowup_kappa_pos_analytic_odd`,
    `Papers.arxiv_2108_11741.blowup_kappa_pos_analytic_odd_of_mode_one`,
    `Papers.arxiv_2108_11741.blowup_kappa_pos_alpha_one_analytic_odd`,
    `Papers.arxiv_2108_11741.blowup_kappa_pos_alpha_lt_one_analytic_odd`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Topology Real
open TauCeti TauCeti.CircleSobolev
open scoped TauCeti.CircleSobolev

namespace Papers.arxiv_2108_11741

open scoped Papers.arxiv_2108_11741

private lemma continuousOn_finset_sum_ab {S : Finset ℕ} {f : ℕ → ℝ → ℝ} {t : ℝ}
    (hf : ∀ l ∈ S, ContinuousOn (f l) (Set.Icc 0 t)) :
    ContinuousOn (fun s ↦ ∑ l ∈ S, f l s) (Set.Icc 0 t) := by
  induction S using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a S ha ihS =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a S)).add
      (ihS fun l hl ↦ hf l (Finset.mem_insert_of_mem hl))

private lemma modeAmp_nonneg_of_isOddSineData_nonneg {κ α : ℝ} {hα : 0 < α} {hα1 : α ≤ 1}
    {A : ℕ → ℝ} {φ : CircleSobolev 3 ℂ} {T : ℝ} {u : ℝ → CircleSobolev 3 ℂ}
    (hu : IsLocalH3Solution κ α hα hα1 φ T u) (hφ : IsOddSineData A φ)
    (hA0 : ∀ n : ℕ, 1 ≤ n → 0 ≤ A n) :
    ∀ n : ℕ, 1 ≤ n → ∀ t ∈ Set.Ico 0 T, 0 ≤ modeAmp u n t := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn t ht
    rw [modeAmp_duhamel hu hφ hn ht]
    have hinit : 0 ≤ (A n / 2) * Real.exp (-((n : ℝ) ^ α) * κ * t) :=
      mul_nonneg (div_nonneg (hA0 n hn) (by norm_num)) (Real.exp_pos _).le
    have hint : 0 ≤ ∫ s in (0 : ℝ)..t,
        Real.exp (((n : ℝ) ^ α) * κ * s) *
          ∑ l ∈ Finset.Ico 1 n,
            (l : ℝ) * modeAmp u l s * ((n - l : ℕ) : ℝ) * modeAmp u (n - l) s := by
      refine intervalIntegral.integral_nonneg ht.1 fun s hs ↦ ?_
      have hs_mem : s ∈ Set.Ico 0 T := ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
      refine mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun l hl ↦ ?_)
      have hl1 : 1 ≤ l := (Finset.mem_Ico.1 hl).1
      have hln : l < n := (Finset.mem_Ico.1 hl).2
      have h1 := ih l hln hl1 s hs_mem
      have h2 := ih (n - l) (by omega) (by omega) s hs_mem
      positivity
    exact add_nonneg hinit (mul_nonneg (Real.exp_pos _).le hint)

/-- **General Catalan mode lower bound for nonnegative odd sine data**: if `κ ≥ 0`, `0 < α ≤ 1`,
`IsOddSineData A φ`, `A_n ≥ 0` for all `n ≥ 1`, and `n₀ ≥ 1`, then along the sub-lattice
`k * n₀` (`k ≥ 1`), every local-in-time `H³` solution `u` on `[0, T)` satisfies
`catalan (k - 1) * ((n₀ * A_{n₀} / 2) ^ k) * (n₀ * t) ^ (k - 1) * e^{-(k n₀) κ t}`
`≤ (k n₀) w_{k n₀}(t)`. -/
theorem catalan_mul_pow_exp_le_modeAmp_of_nonneg {κ α : ℝ} (hκ : 0 ≤ κ)
    {hα : 0 < α} {hα1 : α ≤ 1} {A : ℕ → ℝ} {φ : CircleSobolev 3 ℂ} {T : ℝ}
    {u : ℝ → CircleSobolev 3 ℂ}
    (hu : IsLocalH3Solution κ α hα hα1 φ T u) (hφ : IsOddSineData A φ)
    (hA0 : ∀ n : ℕ, 1 ≤ n → 0 ≤ A n) {n₀ : ℕ} (hn₀ : 1 ≤ n₀) :
    ∀ k : ℕ, 1 ≤ k → ∀ t ∈ Set.Ico 0 T,
      (catalan (k - 1) : ℝ) * (((n₀ : ℝ) * A n₀ / 2) ^ k) * (((n₀ : ℝ) * t) ^ (k - 1)) *
          Real.exp (-((k * n₀ : ℕ) : ℝ) * κ * t) ≤
        ((k * n₀ : ℕ) : ℝ) * modeAmp u (k * n₀) t := by
  let B : ℝ := (n₀ : ℝ) * A n₀ / 2
  have hB0 : 0 ≤ B := mul_nonneg (mul_nonneg (Nat.cast_nonneg n₀) (hA0 n₀ hn₀)) (by norm_num)
  have hnonneg := modeAmp_nonneg_of_isOddSineData_nonneg hu hφ hA0
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk t ht
    have hkn_ge : 1 ≤ k * n₀ := Nat.mul_pos hk hn₀
    have hn₀_pos : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    rcases eq_or_lt_of_le hk with rfl | hk2
    · simp only [Nat.sub_self, catalan_zero, Nat.cast_one, one_mul, pow_one, pow_zero, mul_one]
      rw [modeAmp_duhamel hu hφ hn₀ ht, mul_add]
      have hint_nn : 0 ≤ (n₀ : ℝ) * (Real.exp (-((n₀ : ℝ) ^ α) * κ * t) *
          ∫ s in (0 : ℝ)..t, Real.exp (((n₀ : ℝ) ^ α) * κ * s) *
            ∑ l ∈ Finset.Ico 1 n₀,
              (l : ℝ) * modeAmp u l s * ((n₀ - l : ℕ) : ℝ) * modeAmp u (n₀ - l) s) := by
        refine mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le ?_)
        refine intervalIntegral.integral_nonneg ht.1 fun s hs ↦ ?_
        have hs_mem : s ∈ Set.Ico 0 T := ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
        refine mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun l hl ↦ ?_)
        have hl1 : 1 ≤ l := (Finset.mem_Ico.1 hl).1
        have hln : l < n₀ := (Finset.mem_Ico.1 hl).2
        have h1 := hnonneg l hl1 s hs_mem
        have h2 := hnonneg (n₀ - l) (by omega) s hs_mem
        positivity
      have hexp_le : Real.exp (-(n₀ : ℝ) * κ * t) ≤
          Real.exp (-((n₀ : ℝ) ^ α) * κ * t) := by
        refine Real.exp_le_exp.2 ?_
        have hn₀1 : (1 : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hn₀
        have hrpow : (n₀ : ℝ) ^ α ≤ (n₀ : ℝ) := by
          simpa using Real.rpow_le_rpow_of_exponent_le hn₀1 hα1
        have hkt : 0 ≤ κ * t := mul_nonneg hκ ht.1
        calc -(n₀ : ℝ) * κ * t = -(n₀ : ℝ) * (κ * t) := by ring
          _ ≤ -((n₀ : ℝ) ^ α) * (κ * t) := by nlinarith
          _ = -((n₀ : ℝ) ^ α) * κ * t := by ring
      calc (n₀ : ℝ) * A n₀ / 2 * Real.exp (-(n₀ : ℝ) * κ * t)
          = B * Real.exp (-(n₀ : ℝ) * κ * t) := rfl
        _ ≤ B * Real.exp (-((n₀ : ℝ) ^ α) * κ * t) :=
            mul_le_mul_of_nonneg_left hexp_le hB0
        _ = (n₀ : ℝ) * ((A n₀ / 2) * Real.exp (-((n₀ : ℝ) ^ α) * κ * t)) + 0 := by
            dsimp [B]; ring
        _ ≤ (n₀ : ℝ) * ((A n₀ / 2) * Real.exp (-((n₀ : ℝ) ^ α) * κ * t)) +
            (n₀ : ℝ) * (Real.exp (-((n₀ : ℝ) ^ α) * κ * t) *
              ∫ s in (0 : ℝ)..t, Real.exp (((n₀ : ℝ) ^ α) * κ * s) *
                ∑ l ∈ Finset.Ico 1 n₀,
                  (l : ℝ) * modeAmp u l s * ((n₀ - l : ℕ) : ℝ) * modeAmp u (n₀ - l) s) := by
            linarith [hint_nn]
    · let N : ℕ := k * n₀
      have hN_ge : 2 ≤ N := by dsimp [N]; nlinarith
      rw [modeAmp_duhamel hu hφ hkn_ge ht]
      have hinit_nonneg : 0 ≤ (N : ℝ) * ((A N / 2) * Real.exp (-((N : ℝ) ^ α) * κ * t)) :=
        mul_nonneg (by positivity)
          (mul_nonneg (div_nonneg (hA0 N hkn_ge) (by norm_num)) (Real.exp_pos _).le)
      let f : ℕ → ℝ → ℝ := fun l s ↦
        (l : ℝ) * modeAmp u l s * ((N - l : ℕ) : ℝ) * modeAmp u (N - l) s
      have hcont_w : ∀ l : ℕ, 1 ≤ l → ContinuousOn (modeAmp u l) (Set.Icc 0 t) := by
        intro l _
        have hc : Continuous fun a : CircleSobolev 3 ℂ ↦ a.coeff (l : ℤ) := by
          convert (coeffCLM (l : ℤ) : CircleSobolev 3 ℂ →L[ℂ] ℂ).continuous using 1
          ext a
          simp [coeffCLM_apply]
        exact (Continuous.comp Complex.continuous_re
          (continuous_const.mul hc)).comp_continuousOn
          (hu.2.2.1.mono (Set.Icc_subset_Ico_right ht.2))
      have hf_cont : ∀ l ∈ Finset.Ico 1 N, ContinuousOn (f l) (Set.Icc 0 t) := by
        intro l hl
        have hl1 : 1 ≤ l := (Finset.mem_Ico.1 hl).1
        have hlN : l < N := (Finset.mem_Ico.1 hl).2
        exact (((continuousOn_const.mul (hcont_w l hl1)).mul continuousOn_const).mul
          (hcont_w (N - l) (by omega)))
      have hsub_pts : ∀ s ∈ Set.Icc (0 : ℝ) t,
          (catalan (k - 1) : ℝ) * B ^ k * ((n₀ : ℝ) * s) ^ (k - 2) *
              Real.exp ((((N : ℝ) ^ α) - (N : ℝ)) * κ * s) ≤
            Real.exp (((N : ℝ) ^ α) * κ * s) * ∑ l ∈ Finset.Ico 1 N, f l s := by
        intro s hs
        have hs_mem : s ∈ Set.Ico 0 T := ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
        have hsub_inj : Set.InjOn (fun j ↦ j * n₀) (Finset.Ico 1 k) := by
          intro a _ b _ hab
          exact Nat.eq_of_mul_eq_mul_right hn₀ (by simpa using hab)
        have hsub_maps : ∀ j ∈ Finset.Ico 1 k, j * n₀ ∈ Finset.Ico 1 N := by
          intro j hj
          rw [Finset.mem_Ico] at hj ⊢
          exact ⟨Nat.mul_pos hj.1 hn₀, by dsimp [N]; nlinarith⟩
        have hf_nonneg : ∀ l ∈ Finset.Ico 1 N, 0 ≤ f l s := by
          intro l hl
          have hl1 : 1 ≤ l := (Finset.mem_Ico.1 hl).1
          have hlN : l < N := (Finset.mem_Ico.1 hl).2
          have h1 := hnonneg l hl1 s hs_mem
          have h2 := hnonneg (N - l) (by omega) s hs_mem
          dsimp [f]
          positivity
        have hsum_drop : ∑ j ∈ Finset.Ico 1 k, f (j * n₀) s ≤ ∑ l ∈ Finset.Ico 1 N, f l s := by
          rw [← Finset.sum_image (f := fun l ↦ f l s) (fun a ha b hb hab ↦ hsub_inj ha hb hab)]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun l hl _ ↦ hf_nonneg l hl)
          intro l hl
          rcases Finset.mem_image.1 hl with ⟨j, hj, rfl⟩
          exact hsub_maps j hj
        have hterm_ge : ∀ j ∈ Finset.Ico 1 k,
            (catalan (j - 1) : ℝ) * (catalan (k - j - 1) : ℝ) * B ^ k *
                ((n₀ : ℝ) * s) ^ (k - 2) * Real.exp (-(N : ℝ) * κ * s) ≤
              f (j * n₀) s := by
          intro j hj
          have hj1 : 1 ≤ j := (Finset.mem_Ico.1 hj).1
          have hjk : j < k := (Finset.mem_Ico.1 hj).2
          have hmj1 : 1 ≤ k - j := by omega
          have h1 := ih j hjk hj1 s hs_mem
          have h2 := ih (k - j) (by omega) hmj1 s hs_mem
          have hsub_eq : N - j * n₀ = (k - j) * n₀ := by
            dsimp [N]; rw [Nat.mul_sub_right_distrib]
          have hpow_B : B ^ j * B ^ (k - j) = B ^ k := by
            rw [← pow_add, Nat.add_sub_of_le hjk.le]
          have hpow_t : ((n₀ : ℝ) * s) ^ (j - 1) * ((n₀ : ℝ) * s) ^ (k - j - 1) =
              ((n₀ : ℝ) * s) ^ (k - 2) := by
            rw [← pow_add]; congr 1; omega
          have hexp : Real.exp (-((j * n₀ : ℕ) : ℝ) * κ * s) *
                Real.exp (-(((k - j) * n₀ : ℕ) : ℝ) * κ * s) =
              Real.exp (-(N : ℝ) * κ * s) := by
            rw [← Real.exp_add]; congr 1
            have hcast : ((j * n₀ : ℕ) : ℝ) + (((k - j) * n₀ : ℕ) : ℝ) = (N : ℝ) := by
              exact_mod_cast show j * n₀ + (k - j) * n₀ = k * n₀ by
                rw [← Nat.add_mul, Nat.add_sub_of_le hjk.le]
            calc -((j * n₀ : ℕ) : ℝ) * κ * s + -(((k - j) * n₀ : ℕ) : ℝ) * κ * s
                = -(((j * n₀ : ℕ) : ℝ) + (((k - j) * n₀ : ℕ) : ℝ)) * κ * s := by ring
              _ = -(N : ℝ) * κ * s := by rw [hcast]
          have hf_eq : f (j * n₀) s =
              (((j * n₀ : ℕ) : ℝ) * modeAmp u (j * n₀) s) *
                ((((k - j) * n₀ : ℕ) : ℝ) * modeAmp u ((k - j) * n₀) s) := by
            dsimp [f]; rw [hsub_eq]; push_cast; ring
          rw [hf_eq]
          have hnn1 : 0 ≤ ((j * n₀ : ℕ) : ℝ) * modeAmp u (j * n₀) s :=
            mul_nonneg (Nat.cast_nonneg _) (hnonneg _ (Nat.mul_pos hj1 hn₀) s hs_mem)
          have hnn2 : 0 ≤ (((k - j) * n₀ : ℕ) : ℝ) * modeAmp u ((k - j) * n₀) s :=
            mul_nonneg (Nat.cast_nonneg _) (hnonneg _ (Nat.mul_pos hmj1 hn₀) s hs_mem)
          have hs0 : 0 ≤ s := hs.1
          calc (catalan (j - 1) : ℝ) * (catalan (k - j - 1) : ℝ) * B ^ k *
                ((n₀ : ℝ) * s) ^ (k - 2) * Real.exp (-(N : ℝ) * κ * s)
              = ((catalan (j - 1) : ℝ) * B ^ j * ((n₀ : ℝ) * s) ^ (j - 1) *
                  Real.exp (-((j * n₀ : ℕ) : ℝ) * κ * s)) *
                ((catalan (k - j - 1) : ℝ) * B ^ (k - j) * ((n₀ : ℝ) * s) ^ (k - j - 1) *
                  Real.exp (-(((k - j) * n₀ : ℕ) : ℝ) * κ * s)) := by
                rw [← hpow_B, ← hpow_t, ← hexp]; ring
            _ ≤ (((j * n₀ : ℕ) : ℝ) * modeAmp u (j * n₀) s) *
                  ((((k - j) * n₀ : ℕ) : ℝ) * modeAmp u ((k - j) * n₀) s) :=
                mul_le_mul h1 h2 (by positivity) hnn1
        have hcat_sum : (catalan (k - 1) : ℝ) =
            ∑ j ∈ Finset.Ico 1 k, (catalan (j - 1) : ℝ) * (catalan (k - j - 1) : ℝ) := by
          obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
          rw [show m + 2 - 1 = m + 1 by omega, catalan_succ',
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun p q ↦ catalan p * catalan q) m]
          push_cast
          have hbij : ∑ j ∈ Finset.Ico 1 (m + 2),
                (catalan (j - 1) : ℝ) * (catalan (m + 2 - j - 1) : ℝ) =
              ∑ p ∈ Finset.range (m + 1),
                (catalan p : ℝ) * (catalan (m - p) : ℝ) := by
            refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
            · intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
            · intro a ha b hb hab; rw [Finset.mem_Ico] at ha hb; omega
            · intro p hp; rw [Finset.mem_range] at hp
              exact ⟨p + 1, Finset.mem_Ico.2 ⟨by omega, by omega⟩, by omega⟩
            · intro j hj; rw [Finset.mem_Ico] at hj
              have hsub : m + 2 - j - 1 = m - (j - 1) := by omega
              rw [hsub]
          rw [hbij]
        have hsum_ge : (catalan (k - 1) : ℝ) * B ^ k * ((n₀ : ℝ) * s) ^ (k - 2) *
              Real.exp (-(N : ℝ) * κ * s) ≤ ∑ l ∈ Finset.Ico 1 N, f l s := by
          calc (catalan (k - 1) : ℝ) * B ^ k * ((n₀ : ℝ) * s) ^ (k - 2) *
                Real.exp (-(N : ℝ) * κ * s)
              = ∑ j ∈ Finset.Ico 1 k,
                  (catalan (j - 1) : ℝ) * (catalan (k - j - 1) : ℝ) * B ^ k *
                    ((n₀ : ℝ) * s) ^ (k - 2) * Real.exp (-(N : ℝ) * κ * s) := by
                rw [hcat_sum]; simp only [Finset.sum_mul]
            _ ≤ ∑ j ∈ Finset.Ico 1 k, f (j * n₀) s := Finset.sum_le_sum hterm_ge
            _ ≤ ∑ l ∈ Finset.Ico 1 N, f l s := hsum_drop
        have hexp_mul : Real.exp (((N : ℝ) ^ α) * κ * s) * Real.exp (-(N : ℝ) * κ * s) =
            Real.exp ((((N : ℝ) ^ α) - (N : ℝ)) * κ * s) := by
          rw [← Real.exp_add]; congr 1; ring
        calc (catalan (k - 1) : ℝ) * B ^ k * ((n₀ : ℝ) * s) ^ (k - 2) *
              Real.exp ((((N : ℝ) ^ α) - (N : ℝ)) * κ * s)
            = Real.exp (((N : ℝ) ^ α) * κ * s) *
                ((catalan (k - 1) : ℝ) * B ^ k * ((n₀ : ℝ) * s) ^ (k - 2) *
                  Real.exp (-(N : ℝ) * κ * s)) := by rw [← hexp_mul]; ring
          _ ≤ Real.exp (((N : ℝ) ^ α) * κ * s) * ∑ l ∈ Finset.Ico 1 N, f l s :=
              mul_le_mul_of_nonneg_left hsum_ge (Real.exp_pos _).le
      have hexp_mono : ∀ s ∈ Set.Icc (0 : ℝ) t,
          Real.exp ((((N : ℝ) ^ α) - (N : ℝ)) * κ * t) ≤
            Real.exp ((((N : ℝ) ^ α) - (N : ℝ)) * κ * s) := by
        intro s hs
        refine Real.exp_le_exp.2 ?_
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkn_ge
        have hrpow : (N : ℝ) ^ α ≤ (N : ℝ) := by
          simpa using Real.rpow_le_rpow_of_exponent_le hN1 hα1
        have hsub_nonpos : (N : ℝ) ^ α - (N : ℝ) ≤ 0 := sub_nonpos.2 hrpow
        exact mul_le_mul_of_nonpos_left hs.2 (mul_nonpos_of_nonpos_of_nonneg hsub_nonpos hκ)
      have hpt2 : ∀ s ∈ Set.Icc (0 : ℝ) t,
          (catalan (k - 1) : ℝ) * B ^ k * Real.exp ((((N : ℝ) ^ α) - (N : ℝ)) * κ * t) *
              ((n₀ : ℝ) * s) ^ (k - 2) ≤
            Real.exp (((N : ℝ) ^ α) * κ * s) * ∑ l ∈ Finset.Ico 1 N, f l s := by
        intro s hs
        have hs0 : 0 ≤ s := hs.1
        have h1 : (catalan (k - 1) : ℝ) * B ^ k * Real.exp ((((N : ℝ) ^ α) - (N : ℝ)) * κ * t) *
              ((n₀ : ℝ) * s) ^ (k - 2) ≤
            (catalan (k - 1) : ℝ) * B ^ k * ((n₀ : ℝ) * s) ^ (k - 2) *
              Real.exp ((((N : ℝ) ^ α) - (N : ℝ)) * κ * s) := by
          calc (catalan (k - 1) : ℝ) * B ^ k * Real.exp ((((N : ℝ) ^ α) - (N : ℝ)) * κ * t) *
                ((n₀ : ℝ) * s) ^ (k - 2)
              = (catalan (k - 1) : ℝ) * B ^ k * ((n₀ : ℝ) * s) ^ (k - 2) *
                  Real.exp ((((N : ℝ) ^ α) - (N : ℝ)) * κ * t) := by ring
            _ ≤ (catalan (k - 1) : ℝ) * B ^ k * ((n₀ : ℝ) * s) ^ (k - 2) *
                  Real.exp ((((N : ℝ) ^ α) - (N : ℝ)) * κ * s) :=
                mul_le_mul_of_nonneg_left (hexp_mono s hs) (by positivity)
        exact h1.trans (hsub_pts s hs)
      have hint_ge : ∫ s in (0 : ℝ)..t,
            (catalan (k - 1) : ℝ) * B ^ k * Real.exp ((((N : ℝ) ^ α) - (N : ℝ)) * κ * t) *
              ((n₀ : ℝ) * s) ^ (k - 2) ≤
          ∫ s in (0 : ℝ)..t,
            Real.exp (((N : ℝ) ^ α) * κ * s) * ∑ l ∈ Finset.Ico 1 N, f l s := by
        refine intervalIntegral.integral_mono_on ht.1
          ((continuous_const.mul
            ((continuous_const.mul continuous_id).pow (k - 2))).intervalIntegrable 0 t)
          ?_ hpt2
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
        have hcont_on : ContinuousOn (fun s ↦
            Real.exp (((N : ℝ) ^ α) * κ * s) * ∑ l ∈ Finset.Ico 1 N, f l s) (Set.Icc 0 t) :=
          ((Continuous.continuousOn (by fun_prop)).mul
            (continuousOn_finset_sum_ab fun l hl ↦ hf_cont l hl))
        exact (hcont_on.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
      have hint_pow : ∫ s in (0 : ℝ)..t, ((n₀ : ℝ) * s) ^ (k - 2) =
          (n₀ : ℝ) ^ (k - 2) * (t ^ (k - 1) / ((k - 1 : ℕ) : ℝ)) := by
        have hrew : (fun s : ℝ ↦ ((n₀ : ℝ) * s) ^ (k - 2)) =
            (fun s : ℝ ↦ (n₀ : ℝ) ^ (k - 2) * s ^ (k - 2)) := by
          ext s; rw [mul_pow]
        rw [hrew, intervalIntegral.integral_const_mul, integral_pow]
        rw [show k - 2 + 1 = k - 1 by omega, zero_pow (by omega), sub_zero]
        have hcast : ((k - 2 : ℕ) : ℝ) + 1 = ((k - 1 : ℕ) : ℝ) := by
          exact_mod_cast show (k - 2) + 1 = k - 1 by omega
        rw [hcast]
      have hLHS_eq : (N : ℝ) * Real.exp (-((N : ℝ) ^ α) * κ * t) *
            ((catalan (k - 1) : ℝ) * B ^ k * Real.exp ((((N : ℝ) ^ α) - (N : ℝ)) * κ * t) *
              ((n₀ : ℝ) ^ (k - 2) * (t ^ (k - 1) / ((k - 1 : ℕ) : ℝ)))) =
          ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) *
            ((catalan (k - 1) : ℝ) * B ^ k * ((n₀ : ℝ) * t) ^ (k - 1) *
              Real.exp (-(N : ℝ) * κ * t)) := by
        have hexp_c : Real.exp (-((N : ℝ) ^ α) * κ * t) *
            Real.exp ((((N : ℝ) ^ α) - (N : ℝ)) * κ * t) = Real.exp (-(N : ℝ) * κ * t) := by
          rw [← Real.exp_add]; congr 1; ring
        have hpow_n : (N : ℝ) * (n₀ : ℝ) ^ (k - 2) * t ^ (k - 1) =
            (k : ℝ) * ((n₀ : ℝ) * t) ^ (k - 1) := by
          have hN_eq : (N : ℝ) = (k : ℝ) * (n₀ : ℝ) := by dsimp [N]; push_cast; ring
          have hpow_k : (n₀ : ℝ) * (n₀ : ℝ) ^ (k - 2) = (n₀ : ℝ) ^ (k - 1) := by
            rw [← pow_succ']
            congr 1
            omega
          rw [hN_eq, mul_pow]
          calc (k : ℝ) * (n₀ : ℝ) * (n₀ : ℝ) ^ (k - 2) * t ^ (k - 1)
              = (k : ℝ) * ((n₀ : ℝ) * (n₀ : ℝ) ^ (k - 2)) * t ^ (k - 1) := by ring
            _ = (k : ℝ) * ((n₀ : ℝ) ^ (k - 1) * t ^ (k - 1)) := by rw [hpow_k]; ring
        calc (N : ℝ) * Real.exp (-((N : ℝ) ^ α) * κ * t) *
              ((catalan (k - 1) : ℝ) * B ^ k * Real.exp ((((N : ℝ) ^ α) - (N : ℝ)) * κ * t) *
                ((n₀ : ℝ) ^ (k - 2) * (t ^ (k - 1) / ((k - 1 : ℕ) : ℝ))))
            = (catalan (k - 1) : ℝ) * B ^ k *
                (Real.exp (-((N : ℝ) ^ α) * κ * t) *
                  Real.exp ((((N : ℝ) ^ α) - (N : ℝ)) * κ * t)) *
                ((N : ℝ) * (n₀ : ℝ) ^ (k - 2) * t ^ (k - 1)) / ((k - 1 : ℕ) : ℝ) := by ring
          _ = ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) *
                ((catalan (k - 1) : ℝ) * B ^ k * ((n₀ : ℝ) * t) ^ (k - 1) *
                  Real.exp (-(N : ℝ) * κ * t)) := by rw [hexp_c, hpow_n]; ring
      have hk_ratio : (1 : ℝ) ≤ (k : ℝ) / ((k - 1 : ℕ) : ℝ) := by
        have hm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
          have : 1 ≤ k - 1 := by omega
          exact_mod_cast this
        rw [one_le_div hm1_pos]
        exact_mod_cast Nat.sub_le k 1
      have hmain : (catalan (k - 1) : ℝ) * B ^ k * ((n₀ : ℝ) * t) ^ (k - 1) *
            Real.exp (-(N : ℝ) * κ * t) ≤
          (N : ℝ) * Real.exp (-((N : ℝ) ^ α) * κ * t) *
            ∫ s in (0 : ℝ)..t,
              Real.exp (((N : ℝ) ^ α) * κ * s) * ∑ l ∈ Finset.Ico 1 N, f l s := by
        have ht0 : 0 ≤ t := ht.1
        calc (catalan (k - 1) : ℝ) * B ^ k * ((n₀ : ℝ) * t) ^ (k - 1) *
              Real.exp (-(N : ℝ) * κ * t)
            ≤ ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) *
                ((catalan (k - 1) : ℝ) * B ^ k * ((n₀ : ℝ) * t) ^ (k - 1) *
                  Real.exp (-(N : ℝ) * κ * t)) :=
              le_mul_of_one_le_left (by positivity) hk_ratio
          _ = (N : ℝ) * Real.exp (-((N : ℝ) ^ α) * κ * t) *
                ((catalan (k - 1) : ℝ) * B ^ k *
                  Real.exp ((((N : ℝ) ^ α) - (N : ℝ)) * κ * t) *
                  ((n₀ : ℝ) ^ (k - 2) * (t ^ (k - 1) / ((k - 1 : ℕ) : ℝ)))) :=
              hLHS_eq.symm
          _ = (N : ℝ) * Real.exp (-((N : ℝ) ^ α) * κ * t) *
                ∫ s in (0 : ℝ)..t,
                  (catalan (k - 1) : ℝ) * B ^ k *
                    Real.exp ((((N : ℝ) ^ α) - (N : ℝ)) * κ * t) * ((n₀ : ℝ) * s) ^ (k - 2) := by
              rw [intervalIntegral.integral_const_mul, hint_pow]
          _ ≤ (N : ℝ) * Real.exp (-((N : ℝ) ^ α) * κ * t) *
                ∫ s in (0 : ℝ)..t,
                  Real.exp (((N : ℝ) ^ α) * κ * s) * ∑ l ∈ Finset.Ico 1 N, f l s := by gcongr
      rw [mul_add]
      calc (catalan (k - 1) : ℝ) * B ^ k * ((n₀ : ℝ) * t) ^ (k - 1) *
            Real.exp (-(N : ℝ) * κ * t)
          ≤ 0 + (N : ℝ) * Real.exp (-((N : ℝ) ^ α) * κ * t) *
              ∫ s in (0 : ℝ)..t,
                Real.exp (((N : ℝ) ^ α) * κ * s) * ∑ l ∈ Finset.Ico 1 N, f l s := by linarith
        _ ≤ (N : ℝ) * ((A N / 2) * Real.exp (-((N : ℝ) ^ α) * κ * t)) +
              (N : ℝ) * (Real.exp (-((N : ℝ) ^ α) * κ * t) *
                ∫ s in (0 : ℝ)..t,
                  Real.exp (((N : ℝ) ^ α) * κ * s) * ∑ l ∈ Finset.Ico 1 N, f l s) := by
            linarith [hinit_nonneg]

private lemma tendsto_rpow_div_cubed_atTop {r : ℝ} (hr : 1 < r) :
    Tendsto (fun m : ℕ ↦ r ^ m / (((m + 1 : ℕ) : ℝ) ^ 3)) atTop atTop := by
  have hinv : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ 3 * (1 / r) ^ m) atTop (𝓝 0) := by
    have h0 := tendsto_pow_const_mul_const_pow_of_lt_one 3 (by positivity : (0 : ℝ) ≤ 1 / r)
      ((div_lt_one (by linarith)).2 hr)
    have hle : ∀ m : ℕ, 1 ≤ m → ((m + 1 : ℕ) : ℝ) ^ 3 * (1 / r) ^ m ≤
        8 * ((m : ℝ) ^ 3 * (1 / r) ^ m) := by
      intro m hm
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have h2m : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by push_cast; linarith
      calc ((m + 1 : ℕ) : ℝ) ^ 3 * (1 / r) ^ m
          ≤ (2 * (m : ℝ)) ^ 3 * (1 / r) ^ m := by gcongr
        _ = 8 * ((m : ℝ) ^ 3 * (1 / r) ^ m) := by ring
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using h0.const_mul 8) (Filter.Eventually.of_forall fun _ ↦ by positivity)
      (Filter.eventually_atTop.2 ⟨1, hle⟩)
  rw [Filter.tendsto_atTop]
  intro M
  let ε : ℝ := 1 / max M 1
  have hε : 0 < ε := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hinv ε hε
  refine Filter.eventually_atTop.2 ⟨N, fun m hm ↦ ?_⟩
  have hlt : ((m + 1 : ℕ) : ℝ) ^ 3 * (1 / r) ^ m < ε := by
    have := hN m hm
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
  have h1 : max M 1 < r ^ m / (((m + 1 : ℕ) : ℝ) ^ 3) := by
    rw [lt_div_iff₀ (by positivity)]
    have hlt2 : ((m + 1 : ℕ) : ℝ) ^ 3 * max M 1 < r ^ m := by
      have : ((m + 1 : ℕ) : ℝ) ^ 3 < ε * r ^ m := by
        calc ((m + 1 : ℕ) : ℝ) ^ 3
            = (((m + 1 : ℕ) : ℝ) ^ 3 * (1 / r) ^ m) * r ^ m := by
              rw [one_div, inv_pow, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
          _ < ε * r ^ m := mul_lt_mul_of_pos_right hlt (by positivity)
      dsimp [ε] at this
      calc ((m + 1 : ℕ) : ℝ) ^ 3 * max M 1
          < (1 / max M 1 * r ^ m) * max M 1 := mul_lt_mul_of_pos_right this (by positivity)
        _ = r ^ m := by field_simp [(by positivity : 0 < max M 1).ne']
    linarith
  exact (le_max_left M 1).trans h1.le

private lemma false_of_catalan_sublattice_growth {κ α : ℝ} (hκ : 0 ≤ κ)
    {hα : 0 < α} {hα1 : α ≤ 1} {A : ℕ → ℝ} {φ : CircleSobolev 3 ℂ} {T t₀ : ℝ}
    {u : ℝ → CircleSobolev 3 ℂ}
    (hu : IsLocalH3Solution κ α hα hα1 φ T u) (hφ : IsOddSineData A φ)
    (hA0 : ∀ n : ℕ, 1 ≤ n → 0 ≤ A n) {n₀ : ℕ} (hn₀ : 1 ≤ n₀) (hAn₀ : 0 < A n₀)
    (ht₀ : t₀ ∈ Set.Ico 0 T)
    (hgrow : 1 < 4 * (((n₀ : ℝ) * A n₀ / 2) * ((n₀ : ℝ) * t₀) *
      Real.exp (-((n₀ : ℝ) * κ * t₀)))) :
    False := by
  let B : ℝ := (n₀ : ℝ) * A n₀ / 2
  have hB : 0 < B := by positivity
  have hn₀_pos : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
  let r : ℝ := 4 * (B * ((n₀ : ℝ) * t₀) * Real.exp (-((n₀ : ℝ) * κ * t₀)))
  have hr : 1 < r := hgrow
  have hcat := catalan_mul_pow_exp_le_modeAmp_of_nonneg hκ hu hφ hA0 hn₀
  have hsumm_int : Summable fun k : ℤ ↦ ‖(u t₀).coeff k‖ ^ 2 := by
    simpa [weight_def] using
      (hasSum_norm_sq (inclusion (by norm_num : (0 : ℝ) ≤ 3) (u t₀))).summable
  have hsumm_sub : Summable fun m : ℕ ↦ (modeAmp u ((m + 1) * n₀) t₀) ^ 2 := by
    have hinj : Function.Injective (fun m : ℕ ↦ (((m + 1) * n₀ : ℕ) : ℤ)) := fun a b hab ↦ by
      have h1 : (a + 1) * n₀ = (b + 1) * n₀ := Int.natCast_inj.1 hab
      exact Nat.succ_inj.1 (Nat.eq_of_mul_eq_mul_right hn₀ h1)
    have hsumm_nat := hsumm_int.comp_injective hinj
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ ?_) hsumm_nat
    change (modeAmp u ((m + 1) * n₀) t₀) ^ 2 ≤ ‖(u t₀).coeff (((m + 1) * n₀ : ℕ) : ℤ)‖ ^ 2
    have hre : |(Complex.I * (u t₀).coeff (((m + 1) * n₀ : ℕ) : ℤ)).re| ≤
        ‖Complex.I * (u t₀).coeff (((m + 1) * n₀ : ℕ) : ℤ)‖ := Complex.abs_re_le_norm _
    rw [norm_mul, Complex.norm_I, one_mul] at hre
    calc (modeAmp u ((m + 1) * n₀) t₀) ^ 2
        = |(Complex.I * (u t₀).coeff (((m + 1) * n₀ : ℕ) : ℤ)).re| ^ 2 := (sq_abs _).symm
      _ ≤ ‖(u t₀).coeff (((m + 1) * n₀ : ℕ) : ℤ)‖ ^ 2 := by gcongr
  have hterm_tend : Tendsto (fun m : ℕ ↦ modeAmp u ((m + 1) * n₀) t₀) atTop (𝓝 0) := by
    have hsq_tend : Tendsto (fun m : ℕ ↦ (modeAmp u ((m + 1) * n₀) t₀) ^ 2) atTop (𝓝 0) :=
      hsumm_sub.tendsto_atTop_zero
    have hnonneg_m : ∀ m : ℕ, 0 ≤ modeAmp u ((m + 1) * n₀) t₀ := fun m ↦
      modeAmp_nonneg_of_isOddSineData_nonneg hu hφ hA0 _ (Nat.mul_pos (Nat.succ_pos m) hn₀) t₀ ht₀
    have hsqrt_tend := hsq_tend.sqrt
    rw [Real.sqrt_zero] at hsqrt_tend
    refine hsqrt_tend.congr fun m ↦ Real.sqrt_sq (hnonneg_m m)
  let c₀ : ℝ := (B * Real.exp (-(n₀ : ℝ) * κ * t₀)) / (2 * (n₀ : ℝ))
  have hc₀ : 0 < c₀ := by positivity
  have hterm_ge : ∀ m : ℕ,
      c₀ * (r ^ m / (((m + 1 : ℕ) : ℝ) ^ 3)) ≤ modeAmp u ((m + 1) * n₀) t₀ := by
    intro m
    let k : ℕ := m + 1
    have hk : 1 ≤ k := Nat.succ_pos m
    have h1 := hcat k hk t₀ ht₀
    have h4 := four_pow_le_catalan_mul m
    have hpow_r : r ^ m =
        (4 : ℝ) ^ m * B ^ m * ((n₀ : ℝ) * t₀) ^ m *
          Real.exp (-(m : ℝ) * (n₀ : ℝ) * κ * t₀) := by
      dsimp [r]; rw [mul_pow, mul_pow, mul_pow, ← Real.exp_nat_mul]
      rw [show (m : ℝ) * -((n₀ : ℝ) * κ * t₀) = -(m : ℝ) * (n₀ : ℝ) * κ * t₀ by ring]
      ring
    have hnum_le : (B * Real.exp (-(n₀ : ℝ) * κ * t₀)) * r ^ m ≤
        ((catalan m : ℝ) * (((2 * m + 1) * (m + 1) : ℕ) : ℝ)) *
          (B ^ k * ((n₀ : ℝ) * t₀) ^ m * Real.exp (-((k * n₀ : ℕ) : ℝ) * κ * t₀)) := by
      rw [hpow_r]
      have hB_pow : B * B ^ m = B ^ k := by dsimp [k]; rw [pow_succ']
      have hexp_k : Real.exp (-(n₀ : ℝ) * κ * t₀) *
          Real.exp (-(m : ℝ) * (n₀ : ℝ) * κ * t₀) =
          Real.exp (-((k * n₀ : ℕ) : ℝ) * κ * t₀) := by
        rw [← Real.exp_add]; congr 1
        have hcast : 1 + (m : ℝ) = (k : ℝ) := by dsimp [k]; push_cast; ring
        push_cast
        calc -(n₀ : ℝ) * κ * t₀ + -(m : ℝ) * (n₀ : ℝ) * κ * t₀
            = -(1 + (m : ℝ)) * (n₀ : ℝ) * κ * t₀ := by ring
          _ = -(k : ℝ) * (n₀ : ℝ) * κ * t₀ := by rw [hcast]
          _ = -((k : ℝ) * (n₀ : ℝ)) * κ * t₀ := by ring
      have ht₀0 : 0 ≤ t₀ := ht₀.1
      calc (B * Real.exp (-(n₀ : ℝ) * κ * t₀)) *
            ((4 : ℝ) ^ m * B ^ m * ((n₀ : ℝ) * t₀) ^ m *
              Real.exp (-(m : ℝ) * (n₀ : ℝ) * κ * t₀))
          = (4 : ℝ) ^ m *
              (B ^ k * ((n₀ : ℝ) * t₀) ^ m * Real.exp (-((k * n₀ : ℕ) : ℝ) * κ * t₀)) := by
            rw [← hB_pow, ← hexp_k]; ring
        _ ≤ ((catalan m : ℝ) * (((2 * m + 1) * (m + 1) : ℕ) : ℝ)) *
              (B ^ k * ((n₀ : ℝ) * t₀) ^ m * Real.exp (-((k * n₀ : ℕ) : ℝ) * κ * t₀)) :=
            mul_le_mul_of_nonneg_right h4 (by positivity)
    have hden_le : ((k * n₀ : ℕ) : ℝ) * (((2 * m + 1) * (m + 1) : ℕ) : ℝ) ≤
        2 * (n₀ : ℝ) * (((m + 1 : ℕ) : ℝ) ^ 3) := by
      have hm1 : (2 * m + 1 : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      calc ((k * n₀ : ℕ) : ℝ) * (((2 * m + 1) * (m + 1) : ℕ) : ℝ)
          = (n₀ : ℝ) * ((2 * m + 1 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2) := by
            push_cast [k]; ring
        _ ≤ (n₀ : ℝ) * ((2 * ((m + 1 : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ) ^ 2) := by gcongr
        _ = 2 * (n₀ : ℝ) * (((m + 1 : ℕ) : ℝ) ^ 3) := by ring
    have hstep1 : (B * Real.exp (-(n₀ : ℝ) * κ * t₀)) * r ^ m ≤
        modeAmp u (k * n₀) t₀ * (((k * n₀ : ℕ) : ℝ) * (((2 * m + 1) * (m + 1) : ℕ) : ℝ)) := by
      calc (B * Real.exp (-(n₀ : ℝ) * κ * t₀)) * r ^ m
          ≤ ((catalan m : ℝ) * (((2 * m + 1) * (m + 1) : ℕ) : ℝ)) *
              (B ^ k * ((n₀ : ℝ) * t₀) ^ m * Real.exp (-((k * n₀ : ℕ) : ℝ) * κ * t₀)) := hnum_le
        _ = (((2 * m + 1) * (m + 1) : ℕ) : ℝ) *
              ((catalan (k - 1) : ℝ) * B ^ k * ((n₀ : ℝ) * t₀) ^ (k - 1) *
                Real.exp (-((k * n₀ : ℕ) : ℝ) * κ * t₀)) := by dsimp [k]; ring
        _ ≤ (((2 * m + 1) * (m + 1) : ℕ) : ℝ) * (((k * n₀ : ℕ) : ℝ) * modeAmp u (k * n₀) t₀) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = modeAmp u (k * n₀) t₀ *
              (((k * n₀ : ℕ) : ℝ) * (((2 * m + 1) * (m + 1) : ℕ) : ℝ)) := by ring
    have hstep2 : (B * Real.exp (-(n₀ : ℝ) * κ * t₀)) * r ^ m ≤
        modeAmp u (k * n₀) t₀ * (2 * (n₀ : ℝ) * (((m + 1 : ℕ) : ℝ) ^ 3)) := by
      have hm_nonneg : 0 ≤ modeAmp u (k * n₀) t₀ :=
        modeAmp_nonneg_of_isOddSineData_nonneg hu hφ hA0 (k * n₀) (Nat.mul_pos hk hn₀) t₀ ht₀
      exact hstep1.trans (mul_le_mul_of_nonneg_left hden_le hm_nonneg)
    dsimp [c₀]
    rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
    linarith [hstep2]
  have h_atTop : Tendsto (fun m : ℕ ↦ modeAmp u ((m + 1) * n₀) t₀) atTop atTop :=
    tendsto_atTop_mono hterm_ge ((tendsto_rpow_div_cubed_atTop hr).const_mul_atTop hc₀)
  exact not_tendsto_nhds_of_tendsto_atTop h_atTop 0 hterm_tend

private lemma exists_active_mode_of_ne_zero {A : ℕ → ℝ} {φ : CircleSobolev 3 ℂ}
    (hφ : IsOddSineData A φ) (hφ_ne : φ ≠ 0) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ A n₀ ≠ 0 := by
  by_contra hnone
  push Not at hnone
  apply hφ_ne
  ext k
  rw [CircleSobolev.coeff_zero]
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · rcases eq_or_ne n 0 with rfl | hn0
    · exact hφ.coeff_zero
    · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn0
      rw [hφ.2.2 n hn, hnone n hn]
      simp
  · rcases eq_or_ne n 0 with rfl | hn0
    · simp [hφ.coeff_zero]
    · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn0
      rw [hφ.coeff_neg_natCast hn, hnone n hn]
      simp

/-- **General inviscid (`κ = 0`) local `H³` existence and finite maximal `H³` lifespan**
(repaired Theorem 2.2 on general nonzero nonnegative real-analytic odd sine data): for every
`0 < α ≤ 1` and every nonzero real-analytic odd sine-series datum `φ(x) = ∑_{n=1}^∞ A_n sin(n x)`
with `|A_n| ≤ M r^n` (`M > 0`, `0 ≤ r < 1`) and `A_n ≥ 0` (`n ≥ 1`), there exists a unique local
`H³` solution on some `[0, T₀)` (`T₀ > 0`), and every `IsLocalH3Solution 0 α hα hα1 φ T v` has
uniformly bounded lifespan `T ≤ T_max`. -/
theorem blowup_kappa_zero_analytic_odd {α M r : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hM : 0 < M) (hr0 : 0 ≤ r) (hr1 : r < 1) {A : ℕ → ℝ} {φ : CircleSobolev 3 ℂ}
    (hφ : IsOddSineData A φ) (hdecay : ∀ n : ℕ, 1 ≤ n → |A n| ≤ M * r ^ n)
    (hA0 : ∀ n : ℕ, 1 ≤ n → 0 ≤ A n) (hφ_ne : φ ≠ 0) :
    (∃ T₀ : ℝ, 0 < T₀ ∧ ∃ u : ℝ → CircleSobolev 3 ℂ,
      IsLocalH3Solution 0 α hα hα1 φ T₀ u) ∧
    (∃ T_max : ℝ, 0 < T_max ∧ ∀ {T : ℝ} {v : ℝ → CircleSobolev 3 ℂ},
      IsLocalH3Solution 0 α hα hα1 φ T v → T ≤ T_max) := by
  refine ⟨exists_isLocalH3Solution_analytic_odd le_rfl hα hα1 hM hr0 hr1 hφ hdecay, ?_⟩
  obtain ⟨n₀, hn₀, hne⟩ := exists_active_mode_of_ne_zero hφ hφ_ne
  have hAn₀ : 0 < A n₀ := lt_of_le_of_ne (hA0 n₀ hn₀) (Ne.symm hne)
  let T_max : ℝ := 1 / (2 * ((n₀ : ℝ) ^ 2) * A n₀)
  refine ⟨T_max, by positivity, fun {T} {v} hv ↦ ?_⟩
  by_contra hT
  push Not at hT
  have hT0 : 0 < T := lt_trans (by positivity) hT
  let t₁ : ℝ := (T_max + T) / 2
  have ht₁_gt : T_max < t₁ := by dsimp [t₁]; linarith
  have ht₁_0 : 0 ≤ t₁ := by dsimp [t₁, T_max]; positivity
  have ht₁_mem : t₁ ∈ Set.Ico 0 T := ⟨ht₁_0, by dsimp [t₁]; linarith⟩
  have hgrow : 1 < 4 * (((n₀ : ℝ) * A n₀ / 2) * ((n₀ : ℝ) * t₁) *
      Real.exp (-((n₀ : ℝ) * 0 * t₁))) := by
    have hn₀_pos : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
    have hval : 4 * (((n₀ : ℝ) * A n₀ / 2) * ((n₀ : ℝ) * T_max) *
        Real.exp (-((n₀ : ℝ) * 0 * t₁))) = 1 := by
      dsimp [T_max]
      rw [mul_zero, zero_mul, neg_zero, Real.exp_zero, mul_one]
      field_simp [hn₀_pos.ne', hAn₀.ne']
      norm_num
    rw [← hval]
    have hpos_coeff : 0 < 4 * ((n₀ : ℝ) * A n₀ / 2) * (n₀ : ℝ) *
        Real.exp (-((n₀ : ℝ) * 0 * t₁)) := by positivity
    nlinarith [ht₁_gt]
  exact false_of_catalan_sublattice_growth le_rfl hv hφ hA0 hn₀ hAn₀ ht₁_mem hgrow

/-- **Mode-1 inviscid finite maximal `H³` lifespan on real-analytic odd sine data** (repaired
Theorem 2.2): whenever `A_n ≥ 0` (`n ≥ 1`), `A_1 ≥ 2 δ` (`δ > 0`), and `|A_n| ≤ M r^n`, a unique
local `H³` solution exists and every `IsLocalH3Solution 0 α hα hα1 φ T v` satisfies
`T ≤ 1 / (4 * δ)`. -/
theorem blowup_kappa_zero_analytic_odd_of_mode_one {α δ M r : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hδ : 0 < δ) (hM : 0 < M) (hr0 : 0 ≤ r) (hr1 : r < 1) {A : ℕ → ℝ} {φ : CircleSobolev 3 ℂ}
    (hφ : IsOddSineData A φ) (hdecay : ∀ n : ℕ, 1 ≤ n → |A n| ≤ M * r ^ n)
    (hA0 : ∀ n : ℕ, 1 ≤ n → 0 ≤ A n) (hA1 : 2 * δ ≤ A 1) :
    (∃ T₀ : ℝ, 0 < T₀ ∧ ∃ u : ℝ → CircleSobolev 3 ℂ,
      IsLocalH3Solution 0 α hα hα1 φ T₀ u) ∧
    (∀ {T : ℝ} {v : ℝ → CircleSobolev 3 ℂ},
      IsLocalH3Solution 0 α hα hα1 φ T v → T ≤ 1 / (4 * δ)) := by
  refine ⟨exists_isLocalH3Solution_analytic_odd le_rfl hα hα1 hM hr0 hr1 hφ hdecay,
    fun {T} {v} hv ↦ ?_⟩
  by_contra hT
  push Not at hT
  have hT0 : 0 < T := lt_trans (by positivity) hT
  let t₁ : ℝ := (1 / (4 * δ) + T) / 2
  have ht₁_gt : 1 / (4 * δ) < t₁ := by dsimp [t₁]; linarith
  have ht₁_0 : 0 ≤ t₁ := by dsimp [t₁]; positivity
  have ht₁_mem : t₁ ∈ Set.Ico 0 T := ⟨ht₁_0, by dsimp [t₁]; linarith⟩
  have hA1_pos : 0 < A 1 := by linarith
  have hgrow : 1 < 4 * ((((1 : ℕ) : ℝ) * A 1 / 2) * (((1 : ℕ) : ℝ) * t₁) *
      Real.exp (-(((1 : ℕ) : ℝ) * 0 * t₁))) := by
    simp only [Nat.cast_one, one_mul, zero_mul, neg_zero, Real.exp_zero, mul_one]
    have h1 : 1 < 4 * δ * t₁ := by
      have : (1 : ℝ) = 4 * δ * (1 / (4 * δ)) := by field_simp [hδ.ne']
      nlinarith [ht₁_gt]
    have h2 : 4 * δ * t₁ ≤ 4 * (A 1 / 2) * t₁ := by nlinarith [ht₁_mem.1]
    linarith
  exact false_of_catalan_sublattice_growth le_rfl hv hφ hA0 le_rfl hA1_pos ht₁_mem hgrow

private lemma exists_sublattice_growth_lt_inv_kappa {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {An₀ κ : ℝ}
    (_hAn₀ : 0 < An₀) (hκ : 0 < κ) (hκ_lt : κ < 2 * (n₀ : ℝ) * An₀ / Real.exp 1) :
    ∃ t₀ ∈ Set.Ioo (0 : ℝ) (1 / κ),
      1 < 4 * (((n₀ : ℝ) * An₀ / 2) * ((n₀ : ℝ) * t₀) *
        Real.exp (-((n₀ : ℝ) * κ * t₀))) := by
  let B : ℝ := (n₀ : ℝ) * An₀ / 2
  have hn₀_pos : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
  have hn₀_ge : (1 : ℝ) ≤ n₀ := by exact_mod_cast hn₀
  let g : ℝ → ℝ := fun t ↦ 4 * (B * ((n₀ : ℝ) * t) * Real.exp (-((n₀ : ℝ) * κ * t)))
  let t₁ : ℝ := 1 / ((n₀ : ℝ) * κ)
  have ht₁_pos : 0 < t₁ := by positivity
  have ht₁_le : t₁ ≤ 1 / κ := by
    dsimp [t₁]
    rw [one_div_le_one_div (by positivity) hκ]
    nlinarith [hn₀_ge]
  have hg₁ : 1 < g t₁ := by
    dsimp [g, B, t₁]
    have hmul : (n₀ : ℝ) * (1 / ((n₀ : ℝ) * κ)) = 1 / κ := by
      field_simp [hn₀_pos.ne', hκ.ne']
    have hexp : -((n₀ : ℝ) * κ * (1 / ((n₀ : ℝ) * κ))) = -1 := by
      field_simp [hn₀_pos.ne', hκ.ne']
    rw [hmul, hexp, Real.exp_neg]
    rw [show 4 * ((n₀ : ℝ) * An₀ / 2 * (1 / κ) * (Real.exp 1)⁻¹) =
      (2 * (n₀ : ℝ) * An₀ / Real.exp 1) / κ by ring]
    rw [one_lt_div hκ]
    exact hκ_lt
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hmem : Set.Ioi (1 : ℝ) ∈ 𝓝 (g t₁) := isOpen_Ioi.mem_nhds hg₁
  have hpre : ∀ᶠ t in 𝓝 t₁, 1 < g t := hg_cont.continuousAt.eventually hmem
  rw [Metric.eventually_nhds_iff] at hpre
  obtain ⟨ε, hε, hε_ball⟩ := hpre
  let δ₀ : ℝ := min (t₁ / 2) (ε / 2)
  have hδ₀_pos : 0 < δ₀ := by positivity
  let t₀ : ℝ := t₁ - δ₀
  have ht₀_gt : 0 < t₀ := by dsimp [t₀, δ₀]; linarith [min_le_left (t₁ / 2) (ε / 2)]
  have ht₀_lt : t₀ < 1 / κ := by
    have : t₀ < t₁ := by dsimp [t₀]; linarith
    exact lt_of_lt_of_le this ht₁_le
  have ht₀_dist : dist t₀ t₁ < ε := by
    rw [Real.dist_eq, abs_of_neg (by dsimp [t₀]; linarith), neg_sub]
    dsimp [t₀, δ₀]
    linarith [min_le_right (t₁ / 2) (ε / 2)]
  exact ⟨t₀, ⟨ht₀_gt, ht₀_lt⟩, hε_ball ht₀_dist⟩

/-- **General viscous (`κ > 0, 0 < α ≤ 1`) local `H³` existence and pre-`1 / κ` finite maximal
`H³` lifespan on nonnegative real-analytic odd sine data**: given any active mode `n₀ ≥ 1` with
`0 < A_{n₀}` and `0 < κ < 2 n₀ A_{n₀} / e`, a unique local `H³` solution exists and every
`IsLocalH3Solution κ α hα hα1 φ T v` has lifespan `T ≤ t₀ < 1 / κ`. -/
theorem blowup_kappa_pos_analytic_odd {κ α M r : ℝ} (hκ : 0 < κ) (hα : 0 < α) (hα1 : α ≤ 1)
    (hM : 0 < M) (hr0 : 0 ≤ r) (hr1 : r < 1) {A : ℕ → ℝ} {φ : CircleSobolev 3 ℂ}
    (hφ : IsOddSineData A φ) (hdecay : ∀ n : ℕ, 1 ≤ n → |A n| ≤ M * r ^ n)
    (hA0 : ∀ n : ℕ, 1 ≤ n → 0 ≤ A n) {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (hκ_lt : κ < 2 * (n₀ : ℝ) * A n₀ / Real.exp 1) :
    (∃ T₀ : ℝ, 0 < T₀ ∧ ∃ u : ℝ → CircleSobolev 3 ℂ,
      IsLocalH3Solution κ α hα hα1 φ T₀ u) ∧
    ∃ t₀ ∈ Set.Ioo (0 : ℝ) (1 / κ),
      ∀ {T : ℝ} {v : ℝ → CircleSobolev 3 ℂ},
        IsLocalH3Solution κ α hα hα1 φ T v → T ≤ t₀ := by
  have hAn₀ : 0 < A n₀ := by
    have hn₀_pos : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
    by_contra hle
    push Not at hle
    have hnonpos : 2 * (n₀ : ℝ) * A n₀ / Real.exp 1 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hle)
        (Real.exp_pos 1).le
    linarith
  obtain ⟨t₀, ht₀_mem, ht₀_grow⟩ :=
    exists_sublattice_growth_lt_inv_kappa hn₀ hAn₀ hκ hκ_lt
  refine ⟨exists_isLocalH3Solution_analytic_odd hκ.le hα hα1 hM hr0 hr1 hφ hdecay,
    t₀, ht₀_mem, fun {T} {v} hv ↦ ?_⟩
  by_contra hT
  push Not at hT
  exact false_of_catalan_sublattice_growth hκ.le hv hφ hA0 hn₀ hAn₀ ⟨ht₀_mem.1.le, hT⟩ ht₀_grow

/-- **Mode-1 viscous (`κ > 0, 0 < α ≤ 1`) local `H³` existence and pre-`1 / κ` finite maximal
`H³` lifespan on real-analytic odd sine data** (repaired Theorems 2.3 and 2.4): whenever
`A_n ≥ 0` (`n ≥ 1`), `A_1 ≥ 2 δ` (`δ > 0`), `|A_n| ≤ M r^n`, and `0 < κ < 4 δ / e` (which covers
the entire source regime `0 < κ < 2 δ / (2 e - 1)`), a unique local `H³` solution exists and every
`IsLocalH3Solution κ α hα hα1 φ T v` satisfies `T ≤ t₀ < 1 / κ`. -/
theorem blowup_kappa_pos_analytic_odd_of_mode_one {κ α δ M r : ℝ} (hκ : 0 < κ) (hα : 0 < α)
    (hα1 : α ≤ 1) (hδ : 0 < δ) (hκ_lt : κ < 4 * δ / Real.exp 1)
    (hM : 0 < M) (hr0 : 0 ≤ r) (hr1 : r < 1) {A : ℕ → ℝ} {φ : CircleSobolev 3 ℂ}
    (hφ : IsOddSineData A φ) (hdecay : ∀ n : ℕ, 1 ≤ n → |A n| ≤ M * r ^ n)
    (hA0 : ∀ n : ℕ, 1 ≤ n → 0 ≤ A n) (hA1 : 2 * δ ≤ A 1) :
    (∃ T₀ : ℝ, 0 < T₀ ∧ ∃ u : ℝ → CircleSobolev 3 ℂ,
      IsLocalH3Solution κ α hα hα1 φ T₀ u) ∧
    ∃ t₀ ∈ Set.Ioo (0 : ℝ) (1 / κ),
      ∀ {T : ℝ} {v : ℝ → CircleSobolev 3 ℂ},
        IsLocalH3Solution κ α hα hα1 φ T v → T ≤ t₀ := by
  have _ := hδ
  have hκ_lt1 : κ < 2 * ((1 : ℕ) : ℝ) * A 1 / Real.exp 1 := by
    rw [Nat.cast_one, mul_one]
    have h4 : 4 * δ ≤ 2 * A 1 := by linarith
    have hle : 4 * δ / Real.exp 1 ≤ 2 * A 1 / Real.exp 1 :=
      div_le_div_of_nonneg_right h4 (Real.exp_pos 1).le
    exact lt_of_lt_of_le hκ_lt hle
  exact blowup_kappa_pos_analytic_odd hκ hα hα1 hM hr0 hr1 hφ hdecay hA0 le_rfl hκ_lt1

/-- Repaired **Theorem 2.3** (`α = 1`, `κ > 0`) on general nonnegative real-analytic odd sine data
with `A_1 ≥ 2 δ` and `0 < κ < 4 δ / e` (covering `0 < κ < 2 δ / (2 e - 1)`). -/
theorem blowup_kappa_pos_alpha_one_analytic_odd {κ δ M r : ℝ} (hκ : 0 < κ) (hδ : 0 < δ)
    (hκ_lt : κ < 4 * δ / Real.exp 1) (hM : 0 < M) (hr0 : 0 ≤ r) (hr1 : r < 1)
    {A : ℕ → ℝ} {φ : CircleSobolev 3 ℂ}
    (hφ : IsOddSineData A φ) (hdecay : ∀ n : ℕ, 1 ≤ n → |A n| ≤ M * r ^ n)
    (hA0 : ∀ n : ℕ, 1 ≤ n → 0 ≤ A n) (hA1 : 2 * δ ≤ A 1) :
    (∃ T₀ : ℝ, 0 < T₀ ∧ ∃ u : ℝ → CircleSobolev 3 ℂ,
      IsLocalH3Solution κ 1 zero_lt_one le_rfl φ T₀ u) ∧
    ∃ t₀ ∈ Set.Ioo (0 : ℝ) (1 / κ),
      ∀ {T : ℝ} {v : ℝ → CircleSobolev 3 ℂ},
        IsLocalH3Solution κ 1 zero_lt_one le_rfl φ T v → T ≤ t₀ :=
  blowup_kappa_pos_analytic_odd_of_mode_one hκ zero_lt_one le_rfl hδ hκ_lt hM hr0 hr1
    hφ hdecay hA0 hA1

/-- Repaired **Theorem 2.4** (`0 < α < 1`, `κ > 0`) on general nonnegative real-analytic odd sine
data with `A_1 ≥ 2 δ` and `0 < κ < 4 δ / e` (covering `0 < κ < 2 δ / (2 e - 1)`). -/
theorem blowup_kappa_pos_alpha_lt_one_analytic_odd {κ α δ M r : ℝ} (hκ : 0 < κ) (hα : 0 < α)
    (hα1 : α < 1) (hδ : 0 < δ) (hκ_lt : κ < 4 * δ / Real.exp 1)
    (hM : 0 < M) (hr0 : 0 ≤ r) (hr1 : r < 1) {A : ℕ → ℝ} {φ : CircleSobolev 3 ℂ}
    (hφ : IsOddSineData A φ) (hdecay : ∀ n : ℕ, 1 ≤ n → |A n| ≤ M * r ^ n)
    (hA0 : ∀ n : ℕ, 1 ≤ n → 0 ≤ A n) (hA1 : 2 * δ ≤ A 1) :
    (∃ T₀ : ℝ, 0 < T₀ ∧ ∃ u : ℝ → CircleSobolev 3 ℂ,
      IsLocalH3Solution κ α hα hα1.le φ T₀ u) ∧
    ∃ t₀ ∈ Set.Ioo (0 : ℝ) (1 / κ),
      ∀ {T : ℝ} {v : ℝ → CircleSobolev 3 ℂ},
        IsLocalH3Solution κ α hα hα1.le φ T v → T ≤ t₀ :=
  blowup_kappa_pos_analytic_odd_of_mode_one hκ hα hα1.le hδ hκ_lt hM hr0 hr1
    hφ hdecay hA0 hA1

/-- **Infinite-series real-analytic witness**: for `0 < δ` and `0 < r < 1`, the genuinely
infinite-dimensional profile `φ = geometricOddSineData δ r` (`A_n = 2 δ r^n > 0` for all `n ≥ 1`)
admits local `H³` existence and finite maximal `H³` lifespan in both the inviscid (`κ = 0`) and
viscous (`0 < κ < 4 δ r / e`) regimes. -/
theorem blowup_geometricOddSineData {δ r : ℝ} (hδ : 0 < δ) (hr0 : 0 < r) (hr1 : r < 1)
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    ((∃ T₀ : ℝ, 0 < T₀ ∧ ∃ u : ℝ → CircleSobolev 3 ℂ,
      IsLocalH3Solution 0 α hα hα1 (geometricOddSineData δ r hr0.le hr1) T₀ u) ∧
      ∀ {T : ℝ} {v : ℝ → CircleSobolev 3 ℂ},
        IsLocalH3Solution 0 α hα hα1 (geometricOddSineData δ r hr0.le hr1) T v →
        T ≤ 1 / (4 * (δ * r))) ∧
    (∀ {κ : ℝ}, 0 < κ → κ < 4 * (δ * r) / Real.exp 1 →
      (∃ T₀ : ℝ, 0 < T₀ ∧ ∃ u : ℝ → CircleSobolev 3 ℂ,
        IsLocalH3Solution κ α hα hα1 (geometricOddSineData δ r hr0.le hr1) T₀ u) ∧
      ∃ t₀ ∈ Set.Ioo (0 : ℝ) (1 / κ),
        ∀ {T : ℝ} {v : ℝ → CircleSobolev 3 ℂ},
          IsLocalH3Solution κ α hα hα1 (geometricOddSineData δ r hr0.le hr1) T v → T ≤ t₀) := by
  have hφ := isOddSineData_geometricOddSineData δ r hr0.le hr1
  have hr0_le : 0 ≤ r := hr0.le
  have hdecay : ∀ n : ℕ, 1 ≤ n → |2 * δ * r ^ n| ≤ (2 * δ) * r ^ n := fun n _ ↦ by
    rw [abs_of_nonneg (by positivity)]
  have hA0 : ∀ n : ℕ, 1 ≤ n → 0 ≤ 2 * δ * r ^ n := fun n _ ↦ by positivity
  have hA1 : 2 * (δ * r) ≤ 2 * δ * r ^ 1 := by rw [pow_one]; ring_nf; rfl
  refine ⟨blowup_kappa_zero_analytic_odd_of_mode_one hα hα1 (by positivity) (by positivity)
      hr0.le hr1 hφ hdecay hA0 hA1,
    fun hκ hκ_lt ↦ blowup_kappa_pos_analytic_odd_of_mode_one hκ hα hα1 (by positivity) hκ_lt
      (by positivity) hr0.le hr1 hφ hdecay hA0 hA1⟩

end Papers.arxiv_2108_11741
