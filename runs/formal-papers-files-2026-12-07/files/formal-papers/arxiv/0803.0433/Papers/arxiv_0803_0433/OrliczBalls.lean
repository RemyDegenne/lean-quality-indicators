module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jakub Onufry Wojtaszczyk,
"The square negative correlation property for generalized Orlicz balls",
arXiv:0803.0433 (v1), https://arxiv.org/abs/0803.0433. Original paper copyright
(c) 2008 the author(s), licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_0803_0433.Defs

import Papers.arxiv_0803_0433.GeneralFormula
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic

/-!
# Cross-Section Log-Submodularity and Negative Correlation on Generalized Orlicz Balls

This module formalizes Section 3 (*Generalized Orlicz spaces*) of Jakub Onufry Wojtaszczyk's paper
*"The square negative correlation property for generalized Orlicz balls"* (`arXiv:0803.0433v1`),
establishing the log-submodularity of two-coordinate cross-section slice masses and the resulting
negative correlation of even monotone coordinate functions on generalized Orlicz balls in
`EuclideanSpace ℝ (Fin n)`:

- **One-dimensional four-point log-concave inequality
  (`Papers.arxiv_0803_0433.logConcave_mul_add_le`)**: for any log-concave function
  $P \colon \mathbb{R} \to \mathbb{R}_{\ge 0}^\infty$ and $b, c \ge 0$,
  $P(a)\, P(a + b + c) \le P(a + b)\, P(a + c)$.
- **Cross-section mass log-submodularity on generalized Orlicz balls
  (`Papers.arxiv_0803_0433.crossSectionMass_mul_ge_of_isGeneralizedOrliczBall`)**: replacing the
  two distinguished Young functions $\Phi_i, \Phi_j$ ($i \ne j$) by a single absolute-value
  coordinate yields a closed convex reduced body $K' \subseteq \mathbb{R} \times \mathbb{R}^{n-2}$
  whose slice measures $t \mapsto \mathrm{vol}_{n-2}(\{w \mid (t, w) \in K'\})$ are finite and
  log-concave by Brunn's principle (`Convex.logConcave_measure_preimage_prodMk`), implying
  $m(y, z)\, m(\bar y, \bar z) \le m(y, \bar z)\, m(\bar y, z)$ for $0 < \bar y < y$ and
  $0 < \bar z < z$.
- **Negative correlation and the square negative correlation property**: combining cross-section
  log-submodularity with `Papers.arxiv_0803_0433.covariance_comp_coord_nonpos_of_isUnconditional`
  yields $\mathrm{cov}_{\mu_K}(f(X_i), g(X_j)) \le 0$ for all even functions $f, g$ nondecreasing
  on $[0, \infty)$ without any isotropicity or external integrability assumptions
  (`Papers.arxiv_0803_0433.covariance_comp_coord_nonpos_of_isGeneralizedOrliczBall`),
  specializing to squares of coordinates
  (`Papers.arxiv_0803_0433.covariance_sq_coord_nonpos_of_isGeneralizedOrliczBall`) and to
  $\ell_p^n$ balls for $p \ge 1$ (`Papers.arxiv_0803_0433.covariance_sq_coord_nonpos_rpow`,
  Anttila–Ball–Perissinaki).

## Main declarations

All declarations live in `namespace Papers.arxiv_0803_0433`:
- **Log-concave four-point inequality**: `Papers.arxiv_0803_0433.logConcave_mul_add_le`.
- **Cross-section log-submodularity**:
  `Papers.arxiv_0803_0433.crossSectionMass_mul_ge_of_isGeneralizedOrliczBall`.
- **Negative correlation on generalized Orlicz and $\ell_p^n$ balls**:
  `Papers.arxiv_0803_0433.covariance_comp_coord_nonpos_of_isGeneralizedOrliczBall`,
  `Papers.arxiv_0803_0433.integral_comp_coord_mul_le_of_isGeneralizedOrliczBall`,
  `Papers.arxiv_0803_0433.covariance_sq_coord_nonpos_of_isGeneralizedOrliczBall`,
  `Papers.arxiv_0803_0433.integral_sq_coord_mul_le_of_isGeneralizedOrliczBall`,
  `Papers.arxiv_0803_0433.covariance_sq_coord_nonpos_rpow`.

## Source correspondence

`main.tex` (Section 3, lines 264–293, and Section 1, line 159):
- Eq. (3) (line 282): `Papers.arxiv_0803_0433.logConcave_mul_add_le`.
- Theorem 3.1 and Eq. (2) (line 268):
  `Papers.arxiv_0803_0433.crossSectionMass_mul_ge_of_isGeneralizedOrliczBall`.
- Corollary 3.2 (line 271, and Anttila–Ball–Perissinaki, line 159):
  `Papers.arxiv_0803_0433.covariance_comp_coord_nonpos_of_isGeneralizedOrliczBall`,
  `Papers.arxiv_0803_0433.integral_comp_coord_mul_le_of_isGeneralizedOrliczBall`,
  `Papers.arxiv_0803_0433.covariance_sq_coord_nonpos_of_isGeneralizedOrliczBall`,
  `Papers.arxiv_0803_0433.integral_sq_coord_mul_le_of_isGeneralizedOrliczBall`,
  `Papers.arxiv_0803_0433.covariance_sq_coord_nonpos_rpow`.
-/

public section

noncomputable section

open Convex MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Papers.arxiv_0803_0433

/-! ### 1. Four-Point Log-Submodularity of One-Dimensional Log-Concave Functions -/

/-- **Four-point log-submodularity of a one-dimensional log-concave function**: for any
log-concave function $P \colon \mathbb{R} \to \mathbb{R}_{\ge 0}^\infty$ and any
$a, b, c \in \mathbb{R}$ with $0 \le b$ and $0 \le c$,
$$P(a)\, P(a + b + c) \le P(a + b)\, P(a + c).$$ -/
theorem logConcave_mul_add_le {P : ℝ → ℝ≥0∞} (hP : TauCeti.LogConcave P)
    {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    P a * P (a + b + c) ≤ P (a + b) * P (a + c) := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [mul_comm]
  have hbc : 0 < b + c := add_pos hb_pos hc_pos
  let θ₁ : ℝ := b / (b + c)
  let θ₂ : ℝ := c / (b + c)
  have hθ₁ : 0 ≤ θ₁ := div_nonneg hb hbc.le
  have hθ₂ : 0 ≤ θ₂ := div_nonneg hc hbc.le
  have hθ_sum : θ₁ + θ₂ = 1 := by
    dsimp [θ₁, θ₂]
    rw [← add_div, div_self hbc.ne']
  have hcomb₁ : θ₁ • a + θ₂ • (a + b + c) = a + c := by
    change (b / (b + c)) * a + (c / (b + c)) * (a + b + c) = a + c
    field_simp [hbc.ne']
    ring
  have hcomb₂ : θ₂ • a + θ₁ • (a + b + c) = a + b := by
    change (c / (b + c)) * a + (b / (b + c)) * (a + b + c) = a + b
    field_simp [hbc.ne']
    ring
  have hle₁ : P a ^ θ₁ * P (a + b + c) ^ θ₂ ≤ P (a + c) :=
    (hP.rpow_mul_rpow_le hθ₁ hθ₂ hθ_sum).trans_eq (congrArg P hcomb₁)
  have hle₂ : P a ^ θ₂ * P (a + b + c) ^ θ₁ ≤ P (a + b) :=
    (hP.rpow_mul_rpow_le hθ₂ hθ₁ (add_comm θ₂ θ₁ ▸ hθ_sum)).trans_eq (congrArg P hcomb₂)
  calc P a * P (a + b + c)
      = (P a ^ θ₂ * P a ^ θ₁) * (P (a + b + c) ^ θ₁ * P (a + b + c) ^ θ₂) := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ hθ₂ hθ₁,
            ← ENNReal.rpow_add_of_nonneg _ _ hθ₁ hθ₂, add_comm θ₂ θ₁, hθ_sum,
            ENNReal.rpow_one, ENNReal.rpow_one]
    _ = (P a ^ θ₂ * P (a + b + c) ^ θ₁) * (P a ^ θ₁ * P (a + b + c) ^ θ₂) := by ring
    _ ≤ P (a + b) * P (a + c) := mul_le_mul' hle₂ hle₁

/-! ### 2. Reduced Orlicz Body and Brunn–Minkowski Cross-Section Inequality -/

private def auxReducedOrliczSet {n : ℕ} (Φ : Fin n → ℝ → ℝ) (i j : Fin n) :
    Set (ℝ × ({k : Fin n // k ≠ i ∧ k ≠ j} → ℝ)) :=
  {p | |p.1| + ∑ k : {k : Fin n // k ≠ i ∧ k ≠ j}, Φ k.1 |p.2 k| ≤ 1}

private lemma convex_auxReducedOrliczSet {n : ℕ} {Φ : Fin n → ℝ → ℝ}
    (hΦ : ∀ k, IsYoungFunction (Φ k)) (i j : Fin n) :
    Convex ℝ (auxReducedOrliczSet Φ i j) := by
  intro p hp q hq a b ha hb hab
  change |(a • p + b • q).1| +
      ∑ k : {k : Fin n // k ≠ i ∧ k ≠ j}, Φ k.1 |(a • p + b • q).2 k| ≤ 1
  change |p.1| + ∑ k : {k : Fin n // k ≠ i ∧ k ≠ j}, Φ k.1 |p.2 k| ≤ 1 at hp
  change |q.1| + ∑ k : {k : Fin n // k ≠ i ∧ k ≠ j}, Φ k.1 |q.2 k| ≤ 1 at hq
  have hfst : |(a • p + b • q).1| ≤ a * |p.1| + b * |q.1| := by
    change |a * p.1 + b * q.1| ≤ a * |p.1| + b * |q.1|
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  have hterm (k : {k : Fin n // k ≠ i ∧ k ≠ j}) :
      Φ k.1 |(a • p + b • q).2 k| ≤ a * Φ k.1 |p.2 k| + b * Φ k.1 |q.2 k| := by
    have htri : |(a • p + b • q).2 k| ≤ a * |p.2 k| + b * |q.2 k| := by
      change |a * p.2 k + b * q.2 k| ≤ a * |p.2 k| + b * |q.2 k|
      exact (abs_add_le _ _).trans_eq
        (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    exact ((hΦ k.1).monotoneOn (abs_nonneg _)
      (add_nonneg (mul_nonneg ha (abs_nonneg _)) (mul_nonneg hb (abs_nonneg _))) htri).trans
      (by simpa only [smul_eq_mul] using
        (hΦ k.1).convexOn.2 (abs_nonneg (p.2 k)) (abs_nonneg (q.2 k)) ha hb hab)
  calc |(a • p + b • q).1| +
        ∑ k : {k : Fin n // k ≠ i ∧ k ≠ j}, Φ k.1 |(a • p + b • q).2 k|
      ≤ (a * |p.1| + b * |q.1|) +
          ∑ k : {k : Fin n // k ≠ i ∧ k ≠ j}, (a * Φ k.1 |p.2 k| + b * Φ k.1 |q.2 k|) :=
        add_le_add hfst (Finset.sum_le_sum fun k _ ↦ hterm k)
    _ = a * (|p.1| + ∑ k : {k : Fin n // k ≠ i ∧ k ≠ j}, Φ k.1 |p.2 k|) +
          b * (|q.1| + ∑ k : {k : Fin n // k ≠ i ∧ k ≠ j}, Φ k.1 |q.2 k|) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        ring
    _ ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)
    _ = 1 := by linarith

private lemma measurableSet_auxReducedOrliczSet {n : ℕ} {Φ : Fin n → ℝ → ℝ}
    (hΦ : ∀ k, IsYoungFunction (Φ k)) (i j : Fin n) :
    MeasurableSet (auxReducedOrliczSet Φ i j) := by
  have hcont_sum : Continuous (fun p : ℝ × ({k : Fin n // k ≠ i ∧ k ≠ j} → ℝ) ↦
      ∑ k : {k : Fin n // k ≠ i ∧ k ≠ j}, Φ k.1 |p.2 k|) := by
    suffices ∀ s : Finset {k : Fin n // k ≠ i ∧ k ≠ j},
        Continuous (fun p : ℝ × ({k : Fin n // k ≠ i ∧ k ≠ j} → ℝ) ↦
          ∑ k ∈ s, Φ k.1 |p.2 k|) from this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert k s hks ih =>
      have hk : Continuous
          (fun p : ℝ × ({k : Fin n // k ≠ i ∧ k ≠ j} → ℝ) ↦ Φ k.1 |p.2 k|) :=
        (hΦ k.1).continuousOn.comp_continuous (((continuous_apply k).comp continuous_snd).abs)
          fun p ↦ abs_nonneg (p.2 k)
      have hadd : Continuous
          (fun p : ℝ × ({k : Fin n // k ≠ i ∧ k ≠ j} → ℝ) ↦
            Φ k.1 |p.2 k| + ∑ m ∈ s, Φ m.1 |p.2 m|) := hk.add ih
      exact hadd.congr fun p ↦
        (Finset.sum_insert (f := fun m : {k : Fin n // k ≠ i ∧ k ≠ j} ↦ Φ m.1 |p.2 m|) hks).symm
  exact (isClosed_le (continuous_fst.abs.add hcont_sum) continuous_const).measurableSet

private lemma abs_le_of_young_le_one {f : ℝ → ℝ} (hf : IsYoungFunction f) {s : ℝ}
    (hs : f |s| ≤ 1) : |s| ≤ max 1 (1 / f 1) := by
  rcases le_or_gt |s| 1 with hle | hgt
  · exact hle.trans (le_max_left _ _)
  · have hs_pos : 0 < |s| := zero_lt_one.trans hgt
    have hf1_pos : 0 < f 1 := hf.pos_of_pos zero_lt_one
    have hmul : f 1 ≤ |s|⁻¹ * f |s| := by
      simpa [inv_mul_cancel₀ hs_pos.ne'] using
        hf.map_mul_le (inv_nonneg.mpr hs_pos.le) (inv_le_one_of_one_le₀ hgt.le) hs_pos.le
    have hbound : |s| * f 1 ≤ 1 := by
      calc |s| * f 1
          ≤ |s| * (|s|⁻¹ * f |s|) := mul_le_mul_of_nonneg_left hmul hs_pos.le
        _ = f |s| := by rw [← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul]
        _ ≤ 1 := hs
    exact ((le_div_iff₀ hf1_pos).mpr hbound).trans (le_max_right _ _)

private lemma volume_preimage_auxReducedOrliczSet_ne_top {n : ℕ} {Φ : Fin n → ℝ → ℝ}
    (hΦ : ∀ k, IsYoungFunction (Φ k)) (i j : Fin n) (t : ℝ) :
    volume (Prod.mk t ⁻¹' auxReducedOrliczSet Φ i j) ≠ ⊤ := by
  let R : {k : Fin n // k ≠ i ∧ k ≠ j} → ℝ := fun k ↦ max 1 (1 / Φ k.1 1)
  let B : Set ({k : Fin n // k ≠ i ∧ k ≠ j} → ℝ) :=
    Set.pi Set.univ fun k ↦ Set.Icc (-R k) (R k)
  have hsub : Prod.mk t ⁻¹' auxReducedOrliczSet Φ i j ⊆ B := by
    intro w hw k _
    change |t| + ∑ m : {m : Fin n // m ≠ i ∧ m ≠ j}, Φ m.1 |w m| ≤ 1 at hw
    have hsum_le : (∑ m : {m : Fin n // m ≠ i ∧ m ≠ j}, Φ m.1 |w m|) ≤ 1 := by
      linarith [abs_nonneg t]
    have hsingle : Φ k.1 |w k| ≤ 1 :=
      (Finset.single_le_sum (fun m _ ↦ (hΦ m.1).nonneg (abs_nonneg (w m)))
        (Finset.mem_univ k)).trans hsum_le
    exact abs_le.mp (abs_le_of_young_le_one (hΦ k.1) hsingle)
  have hB_lt_top : volume B < ⊤ := by
    rw [volume_pi_pi]
    exact ENNReal.prod_lt_top fun k _ ↦ by
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_lt_top
  exact ((measure_mono hsub).trans_lt hB_lt_top).ne

private lemma slice_generalizedOrliczBall_eq_preimage_auxReducedOrliczSet {n : ℕ}
    {Φ : Fin n → ℝ → ℝ} (hΦ : ∀ k, IsYoungFunction (Φ k)) {i j : Fin n} (hij : i ≠ j)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    {w : {k : Fin n // k ≠ i ∧ k ≠ j} → ℝ |
      embedTwoCoords i j u v w ∈ generalizedOrliczBall Φ} =
      Prod.mk (Φ i u + Φ j v) ⁻¹' auxReducedOrliczSet Φ i j := by
  ext w
  let x := embedTwoCoords i j u v w
  have hj_mem : j ∈ (Finset.univ : Finset (Fin n)).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hsplit₁ : (∑ k : Fin n, Φ k |x k|) =
      Φ i |x i| + ∑ k ∈ Finset.univ.erase i, Φ k |x k| :=
    (Finset.add_sum_erase Finset.univ (fun k ↦ Φ k |x k|) (Finset.mem_univ i)).symm
  have hsplit₂ : (∑ k ∈ Finset.univ.erase i, Φ k |x k|) =
      Φ j |x j| + ∑ k ∈ (Finset.univ.erase i).erase j, Φ k |x k| :=
    (Finset.add_sum_erase (Finset.univ.erase i) (fun k ↦ Φ k |x k|) hj_mem).symm
  have hsub_sum : (∑ k ∈ (Finset.univ.erase i).erase j, Φ k |x k|) =
      ∑ k : {k : Fin n // k ≠ i ∧ k ≠ j}, Φ k.1 |w k| := by
    rw [Finset.sum_subtype ((Finset.univ.erase i).erase j)
      (p := fun k : Fin n ↦ k ≠ i ∧ k ≠ j) (fun k ↦ by simp [and_comm])
      (fun k ↦ Φ k |x k|)]
    exact Finset.sum_congr rfl fun k _ ↦ by
      dsimp only [x]
      rw [embedTwoCoords_apply_other k.2.1 k.2.2 u v w]
  have hx_i : Φ i |x i| = Φ i u := by
    dsimp only [x]
    rw [embedTwoCoords_apply_left, abs_of_nonneg hu]
  have hx_j : Φ j |x j| = Φ j v := by
    dsimp only [x]
    rw [embedTwoCoords_apply_right hij, abs_of_nonneg hv]
  have habs_uv : |Φ i u + Φ j v| = Φ i u + Φ j v :=
    abs_of_nonneg (add_nonneg ((hΦ i).nonneg hu) ((hΦ j).nonneg hv))
  change x ∈ generalizedOrliczBall Φ ↔
    |Φ i u + Φ j v| + ∑ k : {k : Fin n // k ≠ i ∧ k ≠ j}, Φ k.1 |w k| ≤ 1
  rw [mem_generalizedOrliczBall_iff, hsplit₁, hsplit₂, hsub_sum, hx_i, hx_j, habs_uv, add_assoc]

private lemma crossSectionMass_generalizedOrliczBall_eq {n : ℕ} {Φ : Fin n → ℝ → ℝ}
    (hΦ : ∀ k, IsYoungFunction (Φ k)) {i j : Fin n} (hij : i ≠ j) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    crossSectionMass (generalizedOrliczBall Φ) i j u v =
      (volume (Prod.mk (Φ i u + Φ j v) ⁻¹' auxReducedOrliczSet Φ i j)).toReal := by
  rw [crossSectionMass_def,
    slice_generalizedOrliczBall_eq_preimage_auxReducedOrliczSet hΦ hij hu hv, measureReal_def]

/-- **Cross-section slice mass log-submodularity on generalized Orlicz balls**: if
$K \subseteq \mathbb{R}^n$ is a generalized Orlicz ball and $i \ne j$, then for all
$0 < \bar y < y$ and $0 < \bar z < z$,
$$m(y, z)\, m(\bar y, \bar z) \le m(y, \bar z)\, m(\bar y, z).$$ -/
theorem crossSectionMass_mul_ge_of_isGeneralizedOrliczBall {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsGeneralizedOrliczBall K)
    {i j : Fin n} (hij : i ≠ j) {y yb z zb : ℝ}
    (hyb : 0 < yb) (hy : yb < y) (hzb : 0 < zb) (hz : zb < z) :
    crossSectionMass K i j y z * crossSectionMass K i j yb zb ≤
      crossSectionMass K i j y zb * crossSectionMass K i j yb z := by
  obtain ⟨Φ, hΦ, rfl⟩ := isGeneralizedOrliczBall_iff.mp hK
  let K' := auxReducedOrliczSet Φ i j
  let P : ℝ → ℝ≥0∞ := fun t ↦ volume (Prod.mk t ⁻¹' K')
  have hP_lc : TauCeti.LogConcave P :=
    Convex.logConcave_measure_preimage_prodMk
      (fun _ h0 h1 ↦ TauCeti.hasPrekopaLeindler_volume_pi
        {k : Fin n // k ≠ i ∧ k ≠ j} h0 h1)
      (measurableSet_auxReducedOrliczSet hΦ i j)
      (convex_auxReducedOrliczSet hΦ i j)
  have hy0 : 0 < y := hyb.trans hy
  have hz0 : 0 < z := hzb.trans hz
  let a : ℝ := Φ i yb + Φ j zb
  let b : ℝ := Φ i y - Φ i yb
  let c : ℝ := Φ j z - Φ j zb
  have hb : 0 < b := sub_pos.mpr ((hΦ i).strictMonoOn hyb.le hy0.le hy)
  have hc : 0 < c := sub_pos.mpr ((hΦ j).strictMonoOn hzb.le hz0.le hz)
  have hab : a + b = Φ i y + Φ j zb := by dsimp [a, b]; ring
  have hac : a + c = Φ i yb + Φ j z := by dsimp [a, c]; ring
  have habc : a + b + c = Φ i y + Φ j z := by dsimp [a, b, c]; ring
  have h4 : P (a + b + c) * P a ≤ P (a + b) * P (a + c) :=
    mul_comm (P (a + b + c)) (P a) ▸ logConcave_mul_add_le hP_lc hb.le hc.le
  have hfin_ab : P (a + b) ≠ ⊤ := volume_preimage_auxReducedOrliczSet_ne_top hΦ i j (a + b)
  have hfin_ac : P (a + c) ≠ ⊤ := volume_preimage_auxReducedOrliczSet_ne_top hΦ i j (a + c)
  have hreal : (P (a + b + c)).toReal * (P a).toReal ≤
      (P (a + b)).toReal * (P (a + c)).toReal := by
    rw [← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hfin_ab hfin_ac) h4
  rw [habc, hab, hac] at hreal
  rw [crossSectionMass_generalizedOrliczBall_eq hΦ hij hy0.le hz0.le,
    crossSectionMass_generalizedOrliczBall_eq hΦ hij hyb.le hzb.le,
    crossSectionMass_generalizedOrliczBall_eq hΦ hij hy0.le hzb.le,
    crossSectionMass_generalizedOrliczBall_eq hΦ hij hyb.le hz0.le]
  exact hreal

/-! ### 3. Negative Correlation of Coordinate Functions on Generalized Orlicz Balls -/

/-- **Negative correlation of even monotone coordinate functions on generalized Orlicz balls**:
for any generalized Orlicz ball $K \subseteq \mathbb{R}^n$, any distinct coordinate indices
$i \ne j$, and any even functions $f, g \colon \mathbb{R} \to \mathbb{R}$ that are nondecreasing on
$[0, \infty)$,
$$\mathrm{cov}_{\mu_K}(f(X_i), g(X_j)) \le 0.$$ -/
theorem covariance_comp_coord_nonpos_of_isGeneralizedOrliczBall {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsGeneralizedOrliczBall K)
    {i j : Fin n} (hij : i ≠ j) {f g : ℝ → ℝ}
    (hf_even : Function.Even f) (hg_even : Function.Even g)
    (hf_mono : MonotoneOn f (Set.Ici 0)) (hg_mono : MonotoneOn g (Set.Ici 0)) :
    ProbabilityTheory.covariance (fun x ↦ f (x i)) (fun x ↦ g (x j))
      (uniformBodyMeasure K) ≤ 0 :=
  covariance_comp_coord_nonpos_of_isUnconditional hK.isCenteredSymmetricConvexBody
    hK.isUnconditional hij hf_even hg_even hf_mono hg_mono fun _ _ _ _ hyb hy hzb hz ↦
      crossSectionMass_mul_ge_of_isGeneralizedOrliczBall hK hij hyb hy hzb hz

/-- **Expectation submultiplicativity for even monotone coordinate functions on generalized Orlicz
balls**: for any generalized Orlicz ball $K \subseteq \mathbb{R}^n$, $i \ne j$, and even functions
$f, g \colon \mathbb{R} \to \mathbb{R}$ nondecreasing on $[0, \infty)$,
$$\mathbb{E}_{\mu_K}[f(X_i)\, g(X_j)] \le \mathbb{E}_{\mu_K}[f(X_i)]\, \mathbb{E}_{\mu_K}[g(X_j)].$$
-/
theorem integral_comp_coord_mul_le_of_isGeneralizedOrliczBall {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsGeneralizedOrliczBall K)
    {i j : Fin n} (hij : i ≠ j) {f g : ℝ → ℝ}
    (hf_even : Function.Even f) (hg_even : Function.Even g)
    (hf_mono : MonotoneOn f (Set.Ici 0)) (hg_mono : MonotoneOn g (Set.Ici 0)) :
    ∫ x, f (x i) * g (x j) ∂(uniformBodyMeasure K) ≤
      (∫ x, f (x i) ∂(uniformBodyMeasure K)) * (∫ x, g (x j) ∂(uniformBodyMeasure K)) := by
  have hbody : IsConvexBody K := hK.isConvexBody
  have hprob : IsProbabilityMeasure (uniformBodyMeasure K) :=
    isProbabilityMeasure_uniformBodyMeasure hbody.volume_ne_zero hbody.volume_ne_top
  have hcov :=
    covariance_comp_coord_nonpos_of_isGeneralizedOrliczBall hK hij hf_even hg_even hf_mono hg_mono
  rw [ProbabilityTheory.covariance_eq_sub
    (memLp_two_comp_coord_of_even_monotoneOn hbody.measurableSet hbody.isBounded i hf_even hf_mono)
    (memLp_two_comp_coord_of_even_monotoneOn hbody.measurableSet hbody.isBounded j hg_even hg_mono)]
    at hcov
  simp only [Pi.mul_apply] at hcov
  linarith

/-- **Square negative correlation property for generalized Orlicz balls**: for any generalized
Orlicz ball $K \subseteq \mathbb{R}^n$ and any distinct coordinate indices $i \ne j$,
$$\mathrm{cov}_{\mu_K}(X_i^2, X_j^2) \le 0.$$ -/
theorem covariance_sq_coord_nonpos_of_isGeneralizedOrliczBall {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsGeneralizedOrliczBall K)
    {i j : Fin n} (hij : i ≠ j) :
    ProbabilityTheory.covariance (fun x ↦ (x i) ^ 2) (fun x ↦ (x j) ^ 2)
      (uniformBodyMeasure K) ≤ 0 :=
  covariance_comp_coord_nonpos_of_isGeneralizedOrliczBall hK hij (fun t ↦ neg_sq t)
    (fun t ↦ neg_sq t) (fun _ ha _ _ hab ↦ pow_le_pow_left₀ ha hab 2)
    (fun _ ha _ _ hab ↦ pow_le_pow_left₀ ha hab 2)

/-- **Second-moment submultiplicativity of distinct squared coordinates on generalized Orlicz
balls**: for any generalized Orlicz ball $K \subseteq \mathbb{R}^n$ and $i \ne j$,
$$\mathbb{E}_{\mu_K}[X_i^2\, X_j^2] \le \mathbb{E}_{\mu_K}[X_i^2]\, \mathbb{E}_{\mu_K}[X_j^2].$$ -/
theorem integral_sq_coord_mul_le_of_isGeneralizedOrliczBall {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsGeneralizedOrliczBall K)
    {i j : Fin n} (hij : i ≠ j) :
    ∫ x, (x i) ^ 2 * (x j) ^ 2 ∂(uniformBodyMeasure K) ≤
      (∫ x, (x i) ^ 2 ∂(uniformBodyMeasure K)) * (∫ x, (x j) ^ 2 ∂(uniformBodyMeasure K)) :=
  integral_comp_coord_mul_le_of_isGeneralizedOrliczBall hK hij (fun t ↦ neg_sq t)
    (fun t ↦ neg_sq t) (fun _ ha _ _ hab ↦ pow_le_pow_left₀ ha hab 2)
    (fun _ ha _ _ hab ↦ pow_le_pow_left₀ ha hab 2)

/-- **Anttila–Ball–Perissinaki square negative correlation for $\ell_p^n$ balls**: for every
$p \ge 1$ and distinct coordinates $i \ne j$ on `EuclideanSpace ℝ (Fin n)`, the squares of
coordinate functions on the $\ell_p^n$ ball
`Papers.arxiv_0803_0433.generalizedOrliczBall (fun _ t ↦ |t| ^ p)` have nonpositive
covariance. -/
theorem covariance_sq_coord_nonpos_rpow {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {i j : Fin n} (hij : i ≠ j) :
    ProbabilityTheory.covariance (fun x ↦ (x i) ^ 2) (fun x ↦ (x j) ^ 2)
      (uniformBodyMeasure (generalizedOrliczBall (fun _ t ↦ |t| ^ p))) ≤ 0 :=
  covariance_sq_coord_nonpos_of_isGeneralizedOrliczBall
    (isGeneralizedOrliczBall_generalizedOrliczBall fun _ ↦ isYoungFunction_rpow hp) hij

end Papers.arxiv_0803_0433

end
