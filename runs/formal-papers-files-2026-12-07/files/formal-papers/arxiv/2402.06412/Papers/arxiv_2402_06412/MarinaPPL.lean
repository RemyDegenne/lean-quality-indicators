module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaja Gruntkowska, Alexander Tyurin, Peter
   Richtárik, "Improving the Worst-Case Bidirectional Communication Complexity for Nonconvex
   Distributed Optimization under Function Similarity", arXiv:2402.06412,
   https://arxiv.org/abs/2402.06412. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2402_06412.MarinaP

/-!
# Polyak–Łojasiewicz Convergence and Communication Complexity of `MARINA-P`

This module formalizes the Polyak–Łojasiewicz linear convergence theory and `s2w` communication
complexity of `MARINA-P` (Appendix D Theorem D.9 and Corollaries D.10–D.11) on
`EuclideanSpace ℝ (Fin d)` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2402_06412.thm_marinap_pl_gen_mul`,
  `Papers.arxiv_2402_06412.thm_marinap_pl_gen` — geometric contraction of `marinaPPLLyapunov`
  and expected suboptimality gap under `SatisfiesPLMin` (Theorem D.9).
* `Papers.arxiv_2402_06412.cor_marinap_pl_perm` — logarithmic iteration complexity for
  `ℙ(0)` compressors (Corollary D.10).
* `Papers.arxiv_2402_06412.cor_main_pl_corollary` — `s2w` communication complexity for `PermK`
  (`d = q * n`, `p = 1 / n`) under the Polyak–Łojasiewicz condition (Corollary D.11).

## Source correspondence

* `arXiv:2402.06412` (`neurips_2024.tex`): `\label{sec:pl}`,
  `\label{cor:main_pl_corolary}`.

## Formalization notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2402_06412

/-! ### Polyak–Łojasiewicz convergence theory -/

/-- Theorem D.9 (`\label{thm:marinap_pl_gen}`, product step-size form): geometric contraction of
`marinaPPLLyapunov` under `SatisfiesPLMin μ (avgObj f)` and `0 < γ ≤ p / (2 * μ)`. -/
theorem thm_marinap_pl_gen_mul {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} (hn : 0 < n)
    {L μ p ω_P θ LA LB γ : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {c : ℕ → Ω → Bool} {C : ℕ → Fin n → Compressor Ω d}
    (hSmooth : IsSmooth L (avgObj f)) (hPL : SatisfiesPLMin μ (avgObj f))
    (hF : FunctionalInequality LA LB f) (hRand : IsMarinaPRandomness P p c C)
    (hC : ∀ t i, IsUnbiasedCompressor P ω_P (C t i))
    (hCorr : ∀ t, IsCorrelatedCompressorFamily P θ (C t)) (hγ₀ : 0 < γ)
    (hγ₁ : γ * (L + Real.sqrt (2 * (LA ^ 2 * ω_P + LB ^ 2 * θ) * (1 / p - 1))) ≤ 1)
    (hγ₂ : γ ≤ p / (2 * μ)) (st0 : MarinaPState n d) :
    let fStar := sInf (Set.range (avgObj f))
    (∀ t, Integrable (fun s ↦ (avgObj f ((marinaPRun f γ c C st0 t s).x) - fStar)) P ∧
      Integrable (fun s ↦ marinaPPLLyapunov f fStar γ p LA LB (marinaPRun f γ c C st0 t s)) P) ∧
    (∀ t, ∫ s, marinaPPLLyapunov f fStar γ p LA LB (marinaPRun f γ c C st0 (t + 1) s) ∂P ≤
      (1 - γ * μ) * ∫ s, marinaPPLLyapunov f fStar γ p LA LB (marinaPRun f γ c C st0 t s) ∂P) ∧
    (∀ T : ℕ,
      ∫ s, marinaPPLLyapunov f fStar γ p LA LB (marinaPRun f γ c C st0 T s) ∂P ≤
        (1 - γ * μ) ^ T * marinaPPLLyapunov f fStar γ p LA LB st0 ∧
      ∫ s, (avgObj f ((marinaPRun f γ c C st0 T s).x) - fStar) ∂P ≤
        (1 - γ * μ) ^ T * marinaPPLLyapunov f fStar γ p LA LB st0) := by
  intro fStar; obtain ⟨hBound, hPL_tau⟩ := hPL.isPolyakLojasiewicz_sInf
  change IsBoundedBelowBy fStar (avgObj f) at hBound
  change TauCeti.IsPolyakLojasiewicz μ fStar (avgObj f) (gradient (avgObj f)) at hPL_tau
  obtain ⟨hp0, hp1⟩ := marinaPRun_p_bounds hRand
  have hint_all : ∀ t, Integrable (fun s ↦ avgObj f ((marinaPRun f γ c C st0 t s).x) - fStar) P ∧
      Integrable (fun s ↦ marinaPPLLyapunov f fStar γ p LA LB (marinaPRun f γ c C st0 t s)) P :=
    fun t ↦
      let h := marinaPPLLyapunov_integrable_and_integral_eq hSmooth hBound hF hRand hC st0 t
      ⟨h.1, h.2.1⟩
  have hcoeff_nn : 0 ≤ (LA ^ 2 * ω_P + LB ^ 2 * θ) * (1 / p - 1) :=
    mul_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (hC 0 ⟨0, hn⟩).nonneg)
      (mul_nonneg (sq_nonneg _) (hCorr 0).nonneg)) (sub_nonneg.mpr ((one_le_div hp0).mpr hp1))
  have hγ₁_a : γ * (L + Real.sqrt ((LA ^ 2 * ω_P + LB ^ 2 * θ) * (1 / p - 1))) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (Real.sqrt_le_sqrt (by linarith)))
      hγ₀.le).trans hγ₁
  have hgrad_all := (thm_marinap_gen_a_mul hn hSmooth hBound hF hRand hC hCorr hγ₀ hγ₁_a st0).1
  have hγμ : γ * μ ≤ p / 2 := by linarith [(le_div_iff₀ (mul_pos zero_lt_two hPL.pos)).mp hγ₂]
  have h1m_nn : 0 ≤ 1 - γ * μ := by linarith [hp1]
  have hstep : ∀ t, ∫ s, marinaPPLLyapunov f fStar γ p LA LB (marinaPRun f γ c C st0 (t + 1) s) ∂P ≤
      (1 - γ * μ) * ∫ s, marinaPPLLyapunov f fStar γ p LA LB (marinaPRun f γ c C st0 t s) ∂P := by
    intro t
    have hbase := marinaPPLLyapunov_one_step_le hn hSmooth hBound hF hRand hC (hCorr t) hγ₀ hγ₁ st0
    obtain ⟨hδ_int, _, hGap⟩ := marinaPPLLyapunov_integrable_and_integral_eq
      (γ := γ) (p := p) (LA := LA) (LB := LB) hSmooth hBound hF hRand hC st0 t
    have hgrad_int := (hgrad_all t).1
    rw [hGap]
    have hpl_term : (γ / 2) *
          (2 * μ * ∫ s, (avgObj f ((marinaPRun f γ c C st0 t s).x) - fStar) ∂P) ≤
        (γ / 2) * ∫ s, ‖gradient (avgObj f) ((marinaPRun f γ c C st0 t s).x)‖ ^ 2 ∂P :=
      mul_le_mul_of_nonneg_left ((integral_const_mul (2 * μ) _).symm ▸
        integral_mono (hδ_int.const_mul (2 * μ)) hgrad_int fun s ↦
          hPL_tau.two_mul_sub_le_norm_sq _) (by positivity)
    have hcoeff_p : 1 / 2 + (1 / p) * (1 - p) ≤ (1 - γ * μ) * (1 / p) := by
      rw [show 1 / 2 + (1 / p) * (1 - p) = (1 - p / 2) / p by field_simp [hp0.ne']; ring,
        ← div_eq_mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) hp0.le
    set WA := (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ s, ‖(marinaPRun f γ c C st0 t s).w i -
      (marinaPRun f γ c C st0 t s).x‖ ^ 2 ∂P
    set WB := ∫ s, ‖avgVec (marinaPRun f γ c C st0 t s).w - (marinaPRun f γ c C st0 t s).x‖ ^ 2 ∂P
    have hW_le : ∀ {K W : ℝ}, 0 ≤ W → (γ * K ^ 2 * (1 / 2 + (1 / p) * (1 - p))) * W ≤
        (1 - γ * μ) * ((γ * K ^ 2 / p) * W) := fun {K W} hW ↦
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoeff_p (by positivity))
        hW).trans_eq (by ring)
    have hWA_nn : 0 ≤ WA := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    have hWB_nn : 0 ≤ WB := integral_nonneg fun _ ↦ sq_nonneg _
    linarith [hW_le hWA_nn (K := LA), hW_le hWB_nn (K := LB)]
  have hiter : ∀ T : ℕ, ∫ s, marinaPPLLyapunov f fStar γ p LA LB (marinaPRun f γ c C st0 T s) ∂P ≤
      (1 - γ * μ) ^ T * marinaPPLLyapunov f fStar γ p LA LB st0 := fun T ↦ by
    induction T with
    | zero => simp [marinaPRun_zero]
    | succ k ih => exact (hstep k).trans ((mul_le_mul_of_nonneg_left ih h1m_nn).trans_eq (by ring))
  refine ⟨hint_all, hstep, fun T ↦
    ⟨hiter T, (integral_mono (hint_all T).1 (hint_all T).2 fun s ↦ ?_).trans (hiter T)⟩⟩
  rw [marinaPPLLyapunov_apply]
  have h3 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
    sq_nonneg ‖(marinaPRun f γ c C st0 T s).w i - (marinaPRun f γ c C st0 T s).x‖
  exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl (by positivity)) (by positivity)

/-- Theorem D.9: Polyak–Łojasiewicz linear convergence of `MARINA-P`
for `0 < γ ≤ min (1 / (L + √(2 * (LA^2 * ω_P + LB^2 * θ) * (1 / p - 1)))) (p / (2 * μ))`. -/
theorem thm_marinap_pl_gen {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} (hn : 0 < n)
    {L μ p ω_P θ LA LB γ : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {c : ℕ → Ω → Bool} {C : ℕ → Fin n → Compressor Ω d}
    (hSmooth : IsSmooth L (avgObj f)) (hPL : SatisfiesPLMin μ (avgObj f))
    (hF : FunctionalInequality LA LB f) (hRand : IsMarinaPRandomness P p c C)
    (hC : ∀ t i, IsUnbiasedCompressor P ω_P (C t i))
    (hCorr : ∀ t, IsCorrelatedCompressorFamily P θ (C t))
    (hden : 0 < L + Real.sqrt (2 * (LA ^ 2 * ω_P + LB ^ 2 * θ) * (1 / p - 1))) (hγ₀ : 0 < γ)
    (hγ₁ : γ ≤ min (1 / (L + Real.sqrt (2 * (LA ^ 2 * ω_P + LB ^ 2 * θ) * (1 / p - 1))))
      (p / (2 * μ)))
    (st0 : MarinaPState n d) :
    let fStar := sInf (Set.range (avgObj f))
    (∀ t, Integrable (fun s ↦ (avgObj f ((marinaPRun f γ c C st0 t s).x) - fStar)) P ∧
      Integrable (fun s ↦ marinaPPLLyapunov f fStar γ p LA LB (marinaPRun f γ c C st0 t s)) P) ∧
    (∀ t, ∫ s, marinaPPLLyapunov f fStar γ p LA LB (marinaPRun f γ c C st0 (t + 1) s) ∂P ≤
      (1 - γ * μ) * ∫ s, marinaPPLLyapunov f fStar γ p LA LB (marinaPRun f γ c C st0 t s) ∂P) ∧
    (∀ T : ℕ,
      ∫ s, marinaPPLLyapunov f fStar γ p LA LB (marinaPRun f γ c C st0 T s) ∂P ≤
        (1 - γ * μ) ^ T * marinaPPLLyapunov f fStar γ p LA LB st0 ∧
      ∫ s, (avgObj f ((marinaPRun f γ c C st0 T s).x) - fStar) ∂P ≤
        (1 - γ * μ) ^ T * marinaPPLLyapunov f fStar γ p LA LB st0) :=
  thm_marinap_pl_gen_mul hn hSmooth hPL hF hRand hC hCorr hγ₀
    ((le_div_iff₀ hden).mp (hγ₁.trans (min_le_left _ _))) (hγ₁.trans (min_le_right _ _)) st0

private lemma one_sub_pow_mul_le_eps {x Ψ0 ε : ℝ} {T : ℕ}
    (hx0 : 0 < x) (hx1 : x ≤ 1) (hΨ0 : 0 ≤ Ψ0) (hε : 0 < ε)
    (hT : Real.log (Ψ0 / ε) / x ≤ (T : ℝ)) : (1 - x) ^ T * Ψ0 ≤ ε := by
  rcases hΨ0.eq_or_lt with rfl | hΨ_pos
  · simpa using hε.le
  · have hpow : (1 - x) ^ T ≤ Real.exp (-x * (T : ℝ)) := by
      simpa [← Real.exp_nat_mul, mul_comm (T : ℝ) (-x)] using pow_le_pow_left₀
        (sub_nonneg.mpr hx1) (by linarith [Real.add_one_le_exp (-x)] : 1 - x ≤ Real.exp (-x)) T
    have h1 := (Real.log_le_iff_le_exp (div_pos hΨ_pos hε)).mp
      (((div_le_iff₀ hx0).mp hT).trans_eq (mul_comm (T : ℝ) x))
    have h3 := mul_le_mul_of_nonneg_left (((div_le_iff₀ hε).mp h1).trans_eq (mul_comm _ ε))
      (Real.exp_pos (-x * (T : ℝ))).le
    exact (mul_le_mul_of_nonneg_right hpow hΨ0).trans
      (h3.trans_eq (by rw [mul_left_comm, ← Real.exp_add]; simp))

/-- Corollary D.10: `𝔼[f(x^T) - f^*] ≤ ε` for PŁ objectives with
`C t ∈ ℙ(0)`, `p = 1 / (ω_P + 1)`, and `γ = min ((L + √2 * LA * ω_P)⁻¹) (p / (2 * μ))`. -/
theorem cor_marinap_pl_perm {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} (hn : 0 < n)
    {L μ ω_P LA LB ε : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {c : ℕ → Ω → Bool} {C : ℕ → Fin n → Compressor Ω d}
    (hSmooth : IsSmooth L (avgObj f)) (hPL : SatisfiesPLMin μ (avgObj f))
    (hF : FunctionalInequality LA LB f)
    (hRand : IsMarinaPRandomness P (1 / (ω_P + 1)) c C)
    (hC : ∀ t i, IsUnbiasedCompressor P ω_P (C t i))
    (hCorr : ∀ t, IsCorrelatedCompressorFamily P 0 (C t))
    (hden : 0 < L + Real.sqrt 2 * LA * ω_P) (hε : 0 < ε)
    (st0 : MarinaPState n d) (hw0 : ∀ i, st0.w i = st0.x) :
    let fStar := sInf (Set.range (avgObj f))
    let Ψ0 := initGap (avgObj f) fStar st0.x
    let p := 1 / (ω_P + 1)
    let γ := min ((L + Real.sqrt 2 * LA * ω_P)⁻¹) (p / (2 * μ))
    let T0 := ⌈max ((L + Real.sqrt 2 * LA * ω_P) / μ) (2 * (ω_P + 1)) * Real.log (Ψ0 / ε)⌉₊
    0 < γ ∧ γ * μ ≤ 1 ∧ ∀ T : ℕ, T0 ≤ T →
      Integrable (fun s ↦ (avgObj f ((marinaPRun f γ c C st0 T s).x) - fStar)) P ∧
      ∫ s, (avgObj f ((marinaPRun f γ c C st0 T s).x) - fStar) ∂P ≤ ε := by
  intro fStar Ψ0 p γ T0
  have hω_nn : 0 ≤ ω_P := (hC 0 ⟨0, hn⟩).nonneg
  have hω1_pos : 0 < ω_P + 1 := by linarith
  have hp_pos : 0 < p := one_div_pos.mpr hω1_pos; have hμ_pos : 0 < μ := hPL.pos
  have hγ_pos : 0 < γ := lt_min (inv_pos.mpr hden) (div_pos hp_pos (by positivity))
  have hγμ_le : γ * μ ≤ 1 := by
    have hmul : γ * (2 * μ) ≤ p := (le_div_iff₀ (mul_pos zero_lt_two hμ_pos)).mp (min_le_right _ _)
    linarith [div_le_one_of_le₀ (by linarith : 1 ≤ ω_P + 1) hω1_pos.le]
  have hrad_le : Real.sqrt (2 * (LA ^ 2 * ω_P + LB ^ 2 * 0) * (1 / p - 1)) ≤
      Real.sqrt 2 * LA * ω_P := by
    rw [mul_zero, add_zero, show 1 / p - 1 = ω_P by dsimp only [p]; field_simp [hω1_pos.ne']; ring,
      show 2 * (LA ^ 2 * ω_P) * ω_P = 2 * (LA * ω_P) ^ 2 by ring, Real.sqrt_mul zero_le_two,
      Real.sqrt_sq (mul_nonneg hF.nonneg_left hω_nn), mul_assoc]
  have hγ_mul : γ * (L + Real.sqrt (2 * (LA ^ 2 * ω_P + LB ^ 2 * 0) * (1 / p - 1))) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hrad_le) hγ_pos.le).trans
      ((mul_le_mul_of_nonneg_right (min_le_left _ _) hden.le).trans_eq (inv_mul_cancel₀ hden.ne'))
  have hpl := thm_marinap_pl_gen_mul hn hSmooth hPL hF hRand hC hCorr hγ_pos hγ_mul
    (min_le_right _ _) st0
  refine ⟨hγ_pos, hγμ_le, fun T hT ↦ ?_⟩
  have hbound_T := (hpl.2.2 T).2
  rw [marinaPPLLyapunov_eq_initGap hn f fStar γ p LA LB hw0] at hbound_T
  change ∫ s, (avgObj f ((marinaPRun f γ c C st0 T s).x) - fStar) ∂P ≤ (1 - γ * μ) ^ T * Ψ0
    at hbound_T
  have hΨ0_nn : 0 ≤ Ψ0 := hPL.isPolyakLojasiewicz_sInf.1.initGap_nonneg st0.x
  let M : ℝ := max ((L + Real.sqrt 2 * LA * ω_P) / μ) (2 * (ω_P + 1))
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hinv_le : (γ * μ)⁻¹ ≤ M := by
    have hMμ_le : (M * μ)⁻¹ ≤ γ := by
      refine le_min (inv_anti₀ hden ((div_le_iff₀ hμ_pos).mp (le_max_left _ _))) ?_
      have h1 : 2 * (ω_P + 1) * (p * μ) ≤ M * (p * μ) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hp_pos.le hμ_pos.le)
      have hpm : p * (ω_P + 1) = 1 := by dsimp only [p]; field_simp [hω1_pos.ne']
      rw [← one_div, div_le_div_iff₀ (mul_pos hM_pos hμ_pos) (mul_pos zero_lt_two hμ_pos)]
      nlinarith
    have hprod := mul_le_mul_of_nonneg_right hMμ_le (mul_pos hM_pos hμ_pos).le
    rw [inv_mul_cancel₀ (mul_pos hM_pos hμ_pos).ne'] at hprod
    rw [← one_div, div_le_iff₀ (mul_pos hγ_pos hμ_pos)]; linarith
  have hT_log : Real.log (Ψ0 / ε) / (γ * μ) ≤ (T : ℝ) := by
    rcases le_or_gt (Ψ0 / ε) 1 with hle1 | hgt1
    · have hlog_np : Real.log (Ψ0 / ε) ≤ 0 := by
        rcases eq_or_lt_of_le (div_nonneg hΨ0_nn hε.le) with h0 | hpos
        · rw [← h0, Real.log_zero]
        · exact Real.log_nonpos hpos.le hle1
      exact (div_nonpos_of_nonpos_of_nonneg hlog_np (mul_pos hγ_pos hμ_pos).le).trans
        (Nat.cast_nonneg T)
    · exact (div_eq_inv_mul (Real.log (Ψ0 / ε)) (γ * μ)).symm ▸
        (mul_le_mul_of_nonneg_right hinv_le (Real.log_pos hgt1).le).trans
          ((Nat.le_ceil _).trans (Nat.cast_le.mpr hT))
  exact ⟨(hpl.1 T).1, hbound_T.trans
    (one_sub_pow_mul_le_eps (mul_pos hγ_pos hμ_pos) hγμ_le hΨ0_nn hε hT_log)⟩

private lemma pl_log_ceil_commCost_bound {n q d : ℕ} (hn : 0 < n) (hd : d = q * n)
    {L μ LA Ψ0 ε : ℝ} (hL : 0 ≤ L) (hμ : 0 < μ) (hLA : 0 ≤ LA) :
    let ω_P : ℝ := (n : ℝ) - 1
    let M : ℝ := max ((L + Real.sqrt 2 * LA * ω_P) / μ) (2 * (ω_P + 1))
    let T : ℕ := max 1 ⌈M * Real.log (Ψ0 / ε)⌉₊
    commCost (bernoulliSparsifierCoords (1 / (n : ℝ)) d q) T ≤
        2 * (d : ℝ) / (n : ℝ) *
          (max ((L + Real.sqrt 2 * LA * ω_P) / μ) (2 * (n : ℝ)) *
            max 0 (Real.log (Ψ0 / ε)) + 1) ∧
      commCost (bernoulliSparsifierCoords (1 / (n : ℝ)) d q) T ≤
        4 * ((d : ℝ) * L / ((n : ℝ) * μ) + Real.sqrt 2 * (d : ℝ) * LA / μ + (d : ℝ)) *
            max 0 (Real.log (Ψ0 / ε)) + 2 * (d : ℝ) / (n : ℝ) := by
  intro ω_P M T
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hω1 : ω_P + 1 = (n : ℝ) := by dsimp only [ω_P]; ring
  have hq_le : (q : ℝ) ≤ (d : ℝ) / (n : ℝ) := by
    rw [(by exact_mod_cast hd : (d : ℝ) = (q : ℝ) * (n : ℝ)), mul_div_cancel_right₀ _ hn_pos.ne']
  have hM_nn : 0 ≤ M := (by rw [hω1]; positivity : 0 ≤ 2 * (ω_P + 1)).trans (le_max_right _ _)
  have hT_le : (T : ℝ) ≤ M * max 0 (Real.log (Ψ0 / ε)) + 1 := by
    have hc : (⌈M * Real.log (Ψ0 / ε)⌉₊ : ℝ) ≤ M * max 0 (Real.log (Ψ0 / ε)) + 1 := by
      rcases le_or_gt (M * Real.log (Ψ0 / ε)) 0 with h0 | h0
      · rw [Nat.ceil_eq_zero.mpr h0, Nat.cast_zero]; positivity
      · exact (Nat.ceil_lt_add_one h0.le).le.trans (add_le_add (mul_le_mul_of_nonneg_left
          (le_max_right _ _) hM_nn) le_rfl)
    rw [show (T : ℝ) = max (1 : ℝ) (⌈M * Real.log (Ψ0 / ε)⌉₊ : ℝ) by simp [T, M]]
    exact max_le (by linarith [mul_nonneg hM_nn (le_max_left 0 (Real.log (Ψ0 / ε)))]) hc
  have hcomm1 : commCost (bernoulliSparsifierCoords (1 / (n : ℝ)) d q) T ≤
      2 * (d : ℝ) / (n : ℝ) * (M * max 0 (Real.log (Ψ0 / ε)) + 1) := by
    rw [commCost_apply]; exact (mul_le_mul_of_nonneg_right (bernoulliSparsifierCoords_le_two_mul_div
      hn rfl hq_le) (Nat.cast_nonneg T)).trans (mul_le_mul_of_nonneg_left hT_le (by positivity))
  have hM_sum : M ≤ (L + Real.sqrt 2 * LA * (n : ℝ)) / μ + 2 * (n : ℝ) := by
    have h1 : (L + Real.sqrt 2 * LA * ω_P) / μ ≤ (L + Real.sqrt 2 * LA * (n : ℝ)) / μ :=
      div_le_div_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (by dsimp only [ω_P]; linarith) (by positivity))) hμ.le
    dsimp only [M]; rw [hω1]; exact max_le (by linarith [(by positivity : 0 ≤ 2 * (n : ℝ))])
      (by linarith [(by positivity : 0 ≤ (L + Real.sqrt 2 * LA * (n : ℝ)) / μ)])
  have h2 : 2 * (d : ℝ) / (n : ℝ) * (((L + Real.sqrt 2 * LA * (n : ℝ)) / μ + 2 * (n : ℝ)) *
        max 0 (Real.log (Ψ0 / ε)) + 1) =
      2 * ((d : ℝ) * L / ((n : ℝ) * μ) + Real.sqrt 2 * (d : ℝ) * LA / μ + 2 * (d : ℝ)) *
        max 0 (Real.log (Ψ0 / ε)) + 2 * (d : ℝ) / (n : ℝ) := by field_simp [hn_pos.ne', hμ.ne']
  have ht1 : 0 ≤ (d : ℝ) * L / ((n : ℝ) * μ) := by positivity
  have ht2 : 0 ≤ Real.sqrt 2 * (d : ℝ) * LA / μ := by positivity
  exact ⟨by simpa only [M, hω1] using hcomm1, ((hcomm1.trans (by gcongr)).trans_eq h2).trans
    (by nlinarith [le_max_left 0 (Real.log (Ψ0 / ε))])⟩

/-- Corollary D.11: under `SatisfiesPLMin μ (avgObj f)` and
`IsSmooth L (avgObj f)`, `PermK` (`d = q * n`, `p = 1 / n`) attains the PŁ `s2w` complexity. -/
theorem cor_main_pl_corollary {n q d : ℕ} (hn : 0 < n) (hq : 0 < q) (hd : d = q * n)
    {L μ LA LB ε : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hSmooth : IsSmooth L (avgObj f)) (hPL : SatisfiesPLMin μ (avgObj f))
    (hF : FunctionalInequality LA LB f)
    (hden : 0 < L + Real.sqrt 2 * LA * ((n : ℝ) - 1)) (hε : 0 < ε)
    (st0 : MarinaPState n d) (hw0 : ∀ i, st0.w i = st0.x) :
    let fStar := sInf (Set.range (avgObj f))
    let Ψ0 := initGap (avgObj f) fStar st0.x
    let p : ℝ := 1 / (n : ℝ)
    let ω_P : ℝ := (n : ℝ) - 1
    let γ := min ((L + Real.sqrt 2 * LA * ω_P)⁻¹) (p / (2 * μ))
    let T := max 1 ⌈max ((L + Real.sqrt 2 * LA * ω_P) / μ) (2 * (ω_P + 1)) * Real.log (Ψ0 / ε)⌉₊
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (c : ℕ → Ω → Bool) (C : ℕ → Fin n → Compressor Ω d),
      IsMarinaPRandomness P p c C ∧ (∀ t i, IsUnbiasedCompressor P ω_P (C t i)) ∧
      (∀ t, IsCorrelatedCompressorFamily P 0 (C t)) ∧
      (∀ t i, IsSparseCompressor q (C t i)) ∧ (∀ t s, HasExactAvg (fun i ↦ C t i s)) ∧
      Integrable (fun s ↦ (avgObj f ((marinaPRun f γ c C st0 T s).x) - fStar)) P ∧
      ∫ s, (avgObj f ((marinaPRun f γ c C st0 T s).x) - fStar) ∂P ≤ ε ∧
      (∀ i : Fin n, Integrable (fun s ↦ (marinaPS2WTotalCoords f γ c C st0 T i s : ℝ)) P ∧
        ∫ s, (marinaPS2WTotalCoords f γ c C st0 T i s : ℝ) ∂P ≤
          commCost (bernoulliSparsifierCoords p d q) T) ∧
      commCost (bernoulliSparsifierCoords p d q) T ≤
        2 * (d : ℝ) / (n : ℝ) *
          (max ((L + Real.sqrt 2 * LA * ω_P) / μ) (2 * (n : ℝ)) *
            max 0 (Real.log (Ψ0 / ε)) + 1) ∧
      commCost (bernoulliSparsifierCoords p d q) T ≤
        4 * ((d : ℝ) * L / ((n : ℝ) * μ) + Real.sqrt 2 * (d : ℝ) * LA / μ + (d : ℝ)) *
            max 0 (Real.log (Ψ0 / ε)) + 2 * (d : ℝ) / (n : ℝ) := by
  intro fStar Ψ0 p ω_P γ T
  obtain ⟨Ω, mΩ, P, hP, c, C, hRand, hUnb, hCorr, hSp, hAvg⟩ := permK_probSpace_exists hn hq hd
    (one_div_pos.mpr (Nat.cast_pos.mpr hn))
    (div_le_one_of_le₀ (by exact_mod_cast hn) (Nat.cast_nonneg n))
  have hω1 : ω_P + 1 = (n : ℝ) := by dsimp only [ω_P]; ring
  obtain ⟨hint_T, hbound_T⟩ := (cor_marinap_pl_perm hn hSmooth hPL hF (hω1.symm ▸ hRand) hUnb
    hCorr hden hε st0 hw0).2.2 T (le_max_right 1 _)
  obtain ⟨hcomm1, hcomm2⟩ := pl_log_ceil_commCost_bound (Ψ0 := Ψ0) (ε := ε) hn hd hSmooth.nonneg
    hPL.pos hF.nonneg_left
  exact ⟨Ω, mΩ, P, hP, c, C, hRand, hUnb, hCorr, hSp, hAvg,
    by simpa only [p, ω_P, γ, T, fStar, hω1] using hint_T,
    by simpa only [p, ω_P, γ, T, fStar, hω1] using hbound_T,
    fun i ↦ integral_marinaPS2WTotalCoords_le hRand hSp st0 T i, hcomm1, hcomm2⟩

end Papers.arxiv_2402_06412
