module

public import PaperLib.Probability.SingularSPDE.PamBernstein

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Periodic Heat Semigroup Decay, Parabolic Smoothing, and Little-Besov Continuity

Under standard Lean axioms, periodic heat semigroup estimates on $\mathbb{T}^2 =
(\mathbb{R}/\mathbb{Z})^2$:
* Exponential block decay `‖Δ_j (e^{tΔ} u)‖_∞ ≤ C * exp(-(π²/2) * 2^(2j) * t) * ‖Δ_j u‖_∞`.
* Block difference bound `‖Δ_j (e^{tΔ} u - u)‖_∞ ≤ C * min 1 (2^(2j) * t) * ‖Δ_j u‖_∞`.
* Self-boundedness on $\mathcal{C}^\beta$, parabolic smoothing $\mathcal{C}^\beta \to
  \mathcal{C}^{\beta + \gamma}$, and time-increment regularity $\mathcal{C}^\beta \to
  \mathcal{C}^{\beta - 2\theta}$.
* Time-Hölder $L^\infty$ estimate `[e^{·Δ} u]_{C^(α/2); L^∞} ≤ C(α) * ‖u‖_{C^α}`.
* Strong continuity on $(0, T]$ in $\mathcal{C}^{\beta + \gamma}$ and on $[0, T]$ in
  $\mathcal{C}^\beta$ for little Besov–Hölder data $u \in c^\beta(\mathbb{T}^2)$.
-/

@[expose] public section

open Filter MeasureTheory Metric Topology UnitAddTorus
open scoped ContDiff FourierTransform RealInnerProductSpace

namespace ProbabilityTheory

section HeatSemigroupBounds

private lemma mul_exp_neg_half_le (u : ℝ) : u * Real.exp (-u / 2) ≤ 2 := by
  rw [show -u / 2 = -(u / 2) by ring, Real.exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)]
  have := Real.add_one_le_exp (u / 2)
  linarith

private lemma sq_mul_exp_neg_half_le (u : ℝ) (hu : 0 ≤ u) : u ^ 2 * Real.exp (-u / 2) ≤ 16 := by
  have h1 := mul_exp_neg_half_le (u / 2)
  have h2 : (u / 2 * Real.exp (-(u / 2) / 2)) ^ 2 ≤ 2 ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow, ← Real.exp_nat_mul] at h2
  have heq : (2 : ℕ) * (-(u / 2) / 2) = -u / 2 := by push_cast; ring
  rw [heq] at h2
  linarith

private lemma one_sub_exp_neg_le {x : ℝ} : 1 - Real.exp (-x) ≤ x := by
  have := Real.add_one_le_exp (-x)
  linarith

/-- **Periodic heat semigroup block decay**: for `t ≥ 0` and `j ≥ 0`,
`‖Δ_j (e^{tΔ} u) x‖ ≤ C * exp(-(π²/2) * 2^(2j) * t) * ‖Δ_j u‖_∞`, and for `j = -1`,
`‖Δ_{-1} (e^{tΔ} u) x‖ ≤ C * ‖Δ_{-1} u‖_∞`. -/
theorem exists_heat_block_decay_const :
    ∃ C : ℝ, 0 < C ∧ ∀ {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}, IsDyadicLPPartition 2 χ ϱ →
      ∀ {t : ℝ}, 0 ≤ t → ∀ (u : TorusDistribution 2) (x : UnitAddTorus (Fin 2)),
        ‖torusLPBlock χ ϱ (-1) (torusHeatSemigroup t u) x‖ ≤
          C * torusLPBlockSupNorm χ ϱ (-1) u ∧
        ∀ {j : ℤ}, 0 ≤ j →
          ‖torusLPBlock χ ϱ j (torusHeatSemigroup t u) x‖ ≤
            C * Real.exp (-(Real.pi ^ 2 / 2) * (2 : ℝ) ^ (2 * j) * t) *
              torusLPBlockSupNorm χ ϱ j u := by
  obtain ⟨C_ann, hC_ann, hAnn⟩ := exists_annulus_multiplier_l1_const
  let K0 : ℝ := 1 + 64 + 16 + 16384
  refine ⟨max 49 (C_ann * K0), lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    fun {χ ϱ} hLP t ht u x ↦ ⟨?_, fun {j} hj ↦ ?_⟩⟩
  · have hrew : torusLPBlock χ ϱ (-1) (torusHeatSemigroup t u) x =
        ∑ k ∈ torusFreqCube 2 (-1),
          (Real.exp (-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * t) : ℂ) *
            ((lpSymbol χ ϱ (-1) (torusFreqVec k) : ℂ) * u.val k) * mFourier k x := by
      rw [torusLPBlock_def]
      refine Finset.sum_congr rfl fun k _ ↦ by
        rw [torusHeatSemigroup_val, max_eq_left ht]; ring
    rw [hrew]
    have hbd := norm_torusLPBlock_neg_one_multiplier_le hLP
      (fun k ↦ (Real.exp (-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * t) : ℂ))
      (B := 1) zero_le_one (fun k _ ↦ by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
        have hpos : 0 ≤ 4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * t := by positivity
        exact Real.exp_le_one_iff.mpr (by linarith)) u x
    have h49 : (49 : ℝ) ≤ max 49 (C_ann * K0) := le_max_left _ _
    nlinarith [torusLPBlockSupNorm_nonneg χ ϱ (-1) u]
  · let s : ℝ := (2 : ℝ) ^ (2 * j) * t
    have hs : 0 ≤ s := by positivity
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun η ↦ Real.exp (-4 * Real.pi ^ 2 * s * ‖η‖ ^ 2)
    have hg : ContDiff ℝ ∞ g :=
      Real.contDiff_exp.comp (contDiff_const.mul (contDiff_norm_sq ℝ))
    have hrew : torusLPBlock χ ϱ j (torusHeatSemigroup t u) x =
        ∑ k ∈ torusFreqCube 2 j,
          (g (((2 : ℝ) ^ (-j)) • torusFreqVec k) : ℂ) *
            ((lpSymbol χ ϱ j (torusFreqVec k) : ℂ) * u.val k) * mFourier k x := by
      rw [torusLPBlock_def]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [torusHeatSemigroup_val, max_eq_left ht]
      have hsc : s * ‖((2 : ℝ) ^ (-j)) • torusFreqVec k‖ ^ 2 = ‖torusFreqVec k‖ ^ 2 * t := by
        rw [norm_smul, Real.norm_of_nonneg (zpow_pos (two_pos (α := ℝ)) _).le, mul_pow]
        have h1 : (2 : ℝ) ^ (2 * j) * ((2 : ℝ) ^ (-j)) ^ 2 = 1 := by
          rw [← zpow_natCast ((2 : ℝ) ^ (-j)) 2, ← zpow_mul,
            ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
            show 2 * j + -j * ((2 : ℕ) : ℤ) = 0 by omega, zpow_zero]
        dsimp only [s]; linear_combination (‖torusFreqVec k‖ ^ 2 * t) * h1
      dsimp only [g]
      have hexp : -4 * Real.pi ^ 2 * s * ‖((2 : ℝ) ^ (-j)) • torusFreqVec k‖ ^ 2 =
          -4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * t := by
        linear_combination (-4 * Real.pi ^ 2) * hsc
      rw [hexp]; ring
    rw [hrew]
    let E : ℝ := Real.exp (-(Real.pi ^ 2 / 2) * s)
    have hE_pos : 0 < E := Real.exp_pos _
    have hl1 : ∫ z : EuclideanSpace ℝ (Fin 2),
        ‖𝓕⁻ (fun η : EuclideanSpace ℝ (Fin 2) ↦ ((pamAnnulusCutoff η * g η : ℝ) : ℂ)) z‖ ≤
        C_ann * (K0 * E) := by
      refine hAnn g hg (by positivity) fun η hlo hhi ↦ ?_
      have hη2_lo : (1 / 4 : ℝ) ≤ ‖η‖ ^ 2 := by nlinarith
      have hu_nonneg : 0 ≤ Real.pi ^ 2 * s := by positivity
      have hdecay : g η ≤ Real.exp (-(Real.pi ^ 2 * s)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hsplit : Real.exp (-(Real.pi ^ 2 * s)) = Real.exp (-(Real.pi ^ 2 * s) / 2) * E := by
        rw [← Real.exp_add]; congr 1; ring
      have hg_le_E : g η ≤ E :=
        hdecay.trans (Real.exp_le_exp.mpr (by linarith))
      have h1_exp : (Real.pi ^ 2 * s) * g η ≤ 2 * E := by
        calc (Real.pi ^ 2 * s) * g η
            ≤ (Real.pi ^ 2 * s) * (Real.exp (-(Real.pi ^ 2 * s) / 2) * E) := by
              rw [← hsplit]; exact mul_le_mul_of_nonneg_left hdecay hu_nonneg
          _ = ((Real.pi ^ 2 * s) * Real.exp (-(Real.pi ^ 2 * s) / 2)) * E := by ring
          _ ≤ 2 * E := mul_le_mul_of_nonneg_right (mul_exp_neg_half_le _) hE_pos.le
      have h2_exp : (Real.pi ^ 2 * s) ^ 2 * g η ≤ 16 * E := by
        calc (Real.pi ^ 2 * s) ^ 2 * g η
            ≤ (Real.pi ^ 2 * s) ^ 2 * (Real.exp (-(Real.pi ^ 2 * s) / 2) * E) := by
              rw [← hsplit]; exact mul_le_mul_of_nonneg_left hdecay (by positivity)
          _ = ((Real.pi ^ 2 * s) ^ 2 * Real.exp (-(Real.pi ^ 2 * s) / 2)) * E := by ring
          _ ≤ 16 * E := mul_le_mul_of_nonneg_right (sq_mul_exp_neg_half_le _ hu_nonneg) hE_pos.le
      have h0 : |g η| ≤ K0 * E := by
        rw [abs_of_pos (Real.exp_pos _)]
        dsimp only [K0]; nlinarith
      refine ⟨h0, fun i ↦ ?_⟩
      let b := EuclideanSpace.basisFun (Fin 2) ℝ
      have hgd1 : ∀ r : ℝ, HasDerivAt (fun τ : ℝ ↦ g (η + τ • b i))
          ((-8 * Real.pi ^ 2 * s * (η.ofLp i + r)) * g (η + r • b i)) r := fun r ↦ by
        have hrew' : (fun τ : ℝ ↦ g (η + τ • b i)) =
            fun τ ↦ Real.exp (-4 * Real.pi ^ 2 * s * (‖η‖ ^ 2 + 2 * η.ofLp i * τ + τ ^ 2)) :=
          funext fun τ ↦ by dsimp only [g]; rw [norm_sq_add_smul_basisFun]
        rw [hrew']
        have hlin : HasDerivAt
            (fun τ : ℝ ↦ -4 * Real.pi ^ 2 * s * (‖η‖ ^ 2 + 2 * η.ofLp i * τ + τ ^ 2))
            (-8 * Real.pi ^ 2 * s * (η.ofLp i + r)) r := by
          have ha : HasDerivAt (fun τ : ℝ ↦ ‖η‖ ^ 2 + 2 * η.ofLp i * τ) (2 * η.ofLp i) r := by
            simpa [mul_one] using ((hasDerivAt_id r).const_mul (2 * η.ofLp i)).const_add (‖η‖ ^ 2)
          have hb : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * r) r := by
            simpa using hasDerivAt_pow 2 r
          exact ((ha.add hb).const_mul (-4 * Real.pi ^ 2 * s)).congr_deriv (by ring)
        refine hlin.exp.congr_deriv ?_
        dsimp only [g]; rw [norm_sq_add_smul_basisFun]; ring
      have hderiv1 : deriv (fun τ : ℝ ↦ g (η + τ • b i)) =
          fun r ↦ (-8 * Real.pi ^ 2 * s * (η.ofLp i + r)) * g (η + r • b i) :=
        funext fun r ↦ (hgd1 r).deriv
      have hgd2 : HasDerivAt (deriv (fun τ : ℝ ↦ g (η + τ • b i)))
          ((-8 * Real.pi ^ 2 * s + (8 * Real.pi ^ 2 * s * η.ofLp i) ^ 2) * g η) 0 := by
        rw [hderiv1]
        have hf1 : HasDerivAt (fun r : ℝ ↦ -8 * Real.pi ^ 2 * s * (η.ofLp i + r))
            (-8 * Real.pi ^ 2 * s) 0 :=
          (((hasDerivAt_id (0 : ℝ)).const_add (η.ofLp i)).const_mul
            (-8 * Real.pi ^ 2 * s)).congr_deriv (by ring)
        have hf2 := hgd1 0
        exact (hf1.fun_mul hf2).congr_deriv (by simp only [zero_smul, add_zero]; ring)
      have hηi : |η.ofLp i| ≤ 4 :=
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le η i : |η.ofLp i| ≤ ‖η‖).trans hhi
      constructor
      · rw [hderiv1]; dsimp only
        rw [zero_smul, add_zero, add_zero, abs_mul, abs_of_pos (Real.exp_pos _),
          show -8 * Real.pi ^ 2 * s * η.ofLp i = -(8 * (Real.pi ^ 2 * s) * η.ofLp i) by ring,
          abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 8 * (Real.pi ^ 2 * s))]
        have hb1 : 8 * (Real.pi ^ 2 * s) * |η.ofLp i| * g η ≤ 64 * E := by
          have : |η.ofLp i| * ((Real.pi ^ 2 * s) * g η) ≤ 4 * (2 * E) :=
            mul_le_mul hηi h1_exp (by positivity) (by norm_num)
          linarith
        dsimp only [K0]; nlinarith
      · rw [hgd2.deriv, abs_mul, abs_of_pos (Real.exp_pos _)]
        have htri := abs_add_le (-8 * Real.pi ^ 2 * s) ((8 * Real.pi ^ 2 * s * η.ofLp i) ^ 2)
        have ha1 : |-8 * Real.pi ^ 2 * s| = 8 * (Real.pi ^ 2 * s) := by
          rw [show -8 * Real.pi ^ 2 * s = -(8 * (Real.pi ^ 2 * s)) by ring, abs_neg,
            abs_of_nonneg (by positivity)]
        have ha2 : |(8 * Real.pi ^ 2 * s * η.ofLp i) ^ 2| ≤ 1024 * (Real.pi ^ 2 * s) ^ 2 := by
          rw [abs_of_nonneg (sq_nonneg _)]
          have hη2 : (η.ofLp i) ^ 2 ≤ 16 := by nlinarith [abs_le.mp hηi]
          have hsq : (8 * Real.pi ^ 2 * s * η.ofLp i) ^ 2 =
              64 * (Real.pi ^ 2 * s) ^ 2 * (η.ofLp i) ^ 2 := by ring
          rw [hsq]; nlinarith [sq_nonneg (Real.pi ^ 2 * s)]
        have hmul_le : |-8 * Real.pi ^ 2 * s + (8 * Real.pi ^ 2 * s * η.ofLp i) ^ 2| * g η ≤
            (16 + 16384) * E := by
          have h1 : (8 * (Real.pi ^ 2 * s) + 1024 * (Real.pi ^ 2 * s) ^ 2) * g η ≤
              (16 + 16384) * E := by linarith
          exact (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le).trans h1
        dsimp only [K0]; nlinarith
    have hbd := norm_torusLPBlock_nonneg_multiplier_le hLP hg hj u x
    have hleC : C_ann * K0 ≤ max 49 (C_ann * K0) := le_max_right _ _
    have hE_mul : C_ann * (K0 * E) ≤ max 49 (C_ann * K0) * E :=
      (mul_le_mul_of_nonneg_right hleC hE_pos.le).trans_eq' (by ring)
    have h1 := mul_le_mul_of_nonneg_right (hl1.trans hE_mul)
      (torusLPBlockSupNorm_nonneg χ ϱ j u)
    dsimp only [E, s] at h1
    rw [← mul_assoc] at h1
    exact hbd.trans h1

/-- **Periodic heat semigroup difference block bound**: for `t ≥ 0` and `j ≥ -1`,
`‖Δ_j (e^{tΔ} u - u) x‖ ≤ C * min 1 (2^(2j) * t) * ‖Δ_j u‖_∞`. -/
theorem exists_heat_sub_id_block_const :
    ∃ C : ℝ, 0 < C ∧ ∀ {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}, IsDyadicLPPartition 2 χ ϱ →
      ∀ {t : ℝ}, 0 ≤ t → ∀ {j : ℤ}, -1 ≤ j →
        ∀ (u : TorusDistribution 2) (x : UnitAddTorus (Fin 2)),
          ‖torusLPBlock χ ϱ j (torusHeatSemigroup t u - u) x‖ ≤
            C * min 1 ((2 : ℝ) ^ (2 * j) * t) * torusLPBlockSupNorm χ ϱ j u := by
  obtain ⟨C_h, hC_h, hHeat⟩ := exists_heat_block_decay_const
  obtain ⟨C_ann, hC_ann, hAnn⟩ := exists_annulus_multiplier_l1_const
  let K1 : ℝ := 64 * Real.pi ^ 2 + 32 * Real.pi ^ 2 + 8 * Real.pi ^ 2 + 1024 * Real.pi ^ 4
  let Ctot : ℝ := max (max (C_h + 1) (49 * (288 * Real.pi ^ 2))) (C_ann * K1)
  have hCtot_pos : 0 < Ctot :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < C_h + 1)
      ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨Ctot, hCtot_pos, fun {χ ϱ} hLP t ht j hj u x ↦ ?_⟩
  have hsup0 : 0 ≤ torusLPBlockSupNorm χ ϱ j u := torusLPBlockSupNorm_nonneg _ _ _ _
  by_cases hbig : 1 ≤ (2 : ℝ) ^ (2 * j) * t
  · rw [min_eq_left hbig, mul_one, torusLPBlock_sub, Pi.sub_apply]
    have htri := norm_sub_le (torusLPBlock χ ϱ j (torusHeatSemigroup t u) x)
      (torusLPBlock χ ϱ j u x)
    have hu_bd := norm_torusLPBlock_le_supNorm χ ϱ j u x
    have h1 : ‖torusLPBlock χ ϱ j (torusHeatSemigroup t u) x‖ ≤
        C_h * torusLPBlockSupNorm χ ϱ j u := by
      rcases eq_or_lt_of_le hj with rfl | hjgt
      · exact (hHeat hLP ht u x).1
      · have := (hHeat hLP ht u x).2 (by omega : 0 ≤ j)
        have hexp1 : Real.exp (-(Real.pi ^ 2 / 2) * (2 : ℝ) ^ (2 * j) * t) ≤ 1 := by
          have hpos : 0 ≤ (Real.pi ^ 2 / 2) * (2 : ℝ) ^ (2 * j) * t := by positivity
          exact Real.exp_le_one_iff.mpr (by linarith)
        nlinarith [mul_le_mul_of_nonneg_left hexp1 hC_h.le]
    have hle : C_h + 1 ≤ Ctot := (le_max_left _ _).trans (le_max_left _ _)
    nlinarith
  · push Not at hbig
    rw [min_eq_right hbig.le]
    rcases eq_or_lt_of_le hj with rfl | hjgt
    · have hrew : torusLPBlock χ ϱ (-1) (torusHeatSemigroup t u - u) x =
          ∑ k ∈ torusFreqCube 2 (-1),
            ((Real.exp (-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * t) - 1 : ℝ) : ℂ) *
              ((lpSymbol χ ϱ (-1) (torusFreqVec k) : ℂ) * u.val k) * mFourier k x := by
        rw [torusLPBlock_def]
        refine Finset.sum_congr rfl fun k _ ↦ by
          simp only [Submodule.coe_sub, Pi.sub_apply, torusHeatSemigroup_val, max_eq_left ht]
          push_cast; ring
      rw [hrew]
      have hbd := norm_torusLPBlock_neg_one_multiplier_le hLP
        (fun k ↦ ((Real.exp (-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * t) - 1 : ℝ) : ℂ))
        (B := 72 * Real.pi ^ 2 * t) (by positivity) (fun k hk ↦ by
          rw [Complex.norm_real, Real.norm_eq_abs, ← abs_neg, neg_sub]
          have hnonneg : 0 ≤ 4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * t := by positivity
          have hexp1 : Real.exp (-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * t) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by linarith)
          rw [abs_of_nonneg (by linarith)]
          have h1 := one_sub_exp_neg_le (x := 4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * t)
          have hkm0 := (mem_torusFreqCube_iff (-1) k).mp hk 0
          have hkm1 := (mem_torusFreqCube_iff (-1) k).mp hk 1
          have hnorm2 : ‖torusFreqVec k‖ ^ 2 ≤ 18 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            simp only [torusFreqVec_apply, Real.norm_eq_abs, sq_abs]
            have h0 : |(k 0 : ℝ)| ≤ 3 := by
              have : |k 0| ≤ 3 := abs_le.mpr (by norm_num at hkm0; exact hkm0)
              exact_mod_cast this
            have h1' : |(k 1 : ℝ)| ≤ 3 := by
              have : |k 1| ≤ 3 := abs_le.mpr (by norm_num at hkm1; exact hkm1)
              exact_mod_cast this
            nlinarith [abs_le.mp h0, abs_le.mp h1']
          have hpi2t : 0 ≤ Real.pi ^ 2 * t := by positivity
          have h2 : 4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * t ≤ 72 * Real.pi ^ 2 * t := by
            nlinarith
          rw [show -4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * t =
              -(4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * t) by ring]
          linarith) u x
      have hpow : (2 : ℝ) ^ (2 * (-1 : ℤ)) = 1 / 4 := by norm_num
      rw [hpow]
      have hle : 49 * (288 * Real.pi ^ 2) ≤ Ctot := (le_max_right _ _).trans (le_max_left _ _)
      have h1 : 49 * (72 * Real.pi ^ 2 * t) = 49 * (288 * Real.pi ^ 2) * (1 / 4 * t) := by ring
      refine hbd.trans ?_
      rw [h1]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity)) hsup0
    · have hj0 : 0 ≤ j := by omega
      let s : ℝ := (2 : ℝ) ^ (2 * j) * t
      have hs0 : 0 ≤ s := by positivity
      have hs1 : s ≤ 1 := hbig.le
      let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun η ↦
        Real.exp (-4 * Real.pi ^ 2 * s * ‖η‖ ^ 2) - 1
      have hg : ContDiff ℝ ∞ g :=
        (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_norm_sq ℝ))).sub contDiff_const
      have hrew : torusLPBlock χ ϱ j (torusHeatSemigroup t u - u) x =
          ∑ k ∈ torusFreqCube 2 j,
            (g (((2 : ℝ) ^ (-j)) • torusFreqVec k) : ℂ) *
              ((lpSymbol χ ϱ j (torusFreqVec k) : ℂ) * u.val k) * mFourier k x := by
        rw [torusLPBlock_def]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Submodule.coe_sub, Pi.sub_apply, torusHeatSemigroup_val, max_eq_left ht]
        have hsc : s * ‖((2 : ℝ) ^ (-j)) • torusFreqVec k‖ ^ 2 = ‖torusFreqVec k‖ ^ 2 * t := by
          rw [norm_smul, Real.norm_of_nonneg (zpow_pos (two_pos (α := ℝ)) _).le, mul_pow]
          have h1 : (2 : ℝ) ^ (2 * j) * ((2 : ℝ) ^ (-j)) ^ 2 = 1 := by
            rw [← zpow_natCast ((2 : ℝ) ^ (-j)) 2, ← zpow_mul,
              ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
              show 2 * j + -j * ((2 : ℕ) : ℤ) = 0 by omega, zpow_zero]
          dsimp only [s]; linear_combination (‖torusFreqVec k‖ ^ 2 * t) * h1
        dsimp only [g]
        have hexp : -4 * Real.pi ^ 2 * s * ‖((2 : ℝ) ^ (-j)) • torusFreqVec k‖ ^ 2 =
            -4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * t := by
          linear_combination (-4 * Real.pi ^ 2) * hsc
        rw [hexp]; push_cast; ring
      rw [hrew]
      have hl1 : ∫ z : EuclideanSpace ℝ (Fin 2),
          ‖𝓕⁻ (fun η : EuclideanSpace ℝ (Fin 2) ↦ ((pamAnnulusCutoff η * g η : ℝ) : ℂ)) z‖ ≤
          C_ann * (K1 * s) := by
        refine hAnn g hg (by positivity) fun η hlo hhi ↦ ?_
        have hη2_hi : ‖η‖ ^ 2 ≤ 16 := by nlinarith [norm_nonneg η]
        have hpis : 0 ≤ Real.pi ^ 2 * s := by positivity
        have hexp_le1 : Real.exp (-4 * Real.pi ^ 2 * s * ‖η‖ ^ 2) ≤ 1 := by
          have hpos : 0 ≤ 4 * Real.pi ^ 2 * s * ‖η‖ ^ 2 := by positivity
          exact Real.exp_le_one_iff.mpr (by linarith)
        have h0 : |g η| ≤ K1 * s := by
          dsimp only [g]
          rw [← abs_neg, neg_sub, abs_of_nonneg (by linarith)]
          have h1 := one_sub_exp_neg_le (x := 4 * Real.pi ^ 2 * s * ‖η‖ ^ 2)
          rw [show -4 * Real.pi ^ 2 * s * ‖η‖ ^ 2 = -(4 * Real.pi ^ 2 * s * ‖η‖ ^ 2) by ring]
          have h2 : 4 * Real.pi ^ 2 * s * ‖η‖ ^ 2 ≤ 64 * Real.pi ^ 2 * s := by nlinarith
          dsimp only [K1]
          have : 0 ≤ (32 * Real.pi ^ 2 + 8 * Real.pi ^ 2 + 1024 * Real.pi ^ 4) * s := by positivity
          linarith
        refine ⟨h0, fun i ↦ ?_⟩
        let b := EuclideanSpace.basisFun (Fin 2) ℝ
        let e : EuclideanSpace ℝ (Fin 2) → ℝ := fun ζ ↦ Real.exp (-4 * Real.pi ^ 2 * s * ‖ζ‖ ^ 2)
        have hgd1 : ∀ r : ℝ, HasDerivAt (fun τ : ℝ ↦ g (η + τ • b i))
            ((-8 * Real.pi ^ 2 * s * (η.ofLp i + r)) * e (η + r • b i)) r := fun r ↦ by
          have hrew' : (fun τ : ℝ ↦ g (η + τ • b i)) =
              fun τ ↦ Real.exp (-4 * Real.pi ^ 2 * s *
                (‖η‖ ^ 2 + 2 * η.ofLp i * τ + τ ^ 2)) - 1 :=
            funext fun τ ↦ by dsimp only [g]; rw [norm_sq_add_smul_basisFun]
          rw [hrew']
          have hlin : HasDerivAt
              (fun τ : ℝ ↦ -4 * Real.pi ^ 2 * s * (‖η‖ ^ 2 + 2 * η.ofLp i * τ + τ ^ 2))
              (-8 * Real.pi ^ 2 * s * (η.ofLp i + r)) r := by
            have ha : HasDerivAt (fun τ : ℝ ↦ ‖η‖ ^ 2 + 2 * η.ofLp i * τ) (2 * η.ofLp i) r := by
              simpa [mul_one] using ((hasDerivAt_id r).const_mul (2 * η.ofLp i)).const_add (‖η‖ ^ 2)
            have hb : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * r) r := by
              simpa using hasDerivAt_pow 2 r
            exact ((ha.add hb).const_mul (-4 * Real.pi ^ 2 * s)).congr_deriv (by ring)
          refine (hlin.exp.sub_const 1).congr_deriv ?_
          dsimp only [e]; rw [norm_sq_add_smul_basisFun]; ring
        have hderiv1 : deriv (fun τ : ℝ ↦ g (η + τ • b i)) =
            fun r ↦ (-8 * Real.pi ^ 2 * s * (η.ofLp i + r)) * e (η + r • b i) :=
          funext fun r ↦ (hgd1 r).deriv
        have hed1 : HasDerivAt (fun τ : ℝ ↦ e (η + τ • b i))
            ((-8 * Real.pi ^ 2 * s * η.ofLp i) * e η) 0 := by
          have hsub : (fun τ : ℝ ↦ e (η + τ • b i)) = fun τ ↦ g (η + τ • b i) + 1 :=
            funext fun τ ↦ by simp [g, e]
          rw [hsub]
          exact ((hgd1 0).add_const 1).congr_deriv (by simp only [zero_smul, add_zero])
        have hgd2 : HasDerivAt (deriv (fun τ : ℝ ↦ g (η + τ • b i)))
            ((-8 * Real.pi ^ 2 * s + (8 * Real.pi ^ 2 * s * η.ofLp i) ^ 2) * e η) 0 := by
          rw [hderiv1]
          have hf1 : HasDerivAt (fun r : ℝ ↦ -8 * Real.pi ^ 2 * s * (η.ofLp i + r))
              (-8 * Real.pi ^ 2 * s) 0 :=
            (((hasDerivAt_id (0 : ℝ)).const_add (η.ofLp i)).const_mul
              (-8 * Real.pi ^ 2 * s)).congr_deriv (by ring)
          exact (hf1.fun_mul hed1).congr_deriv (by simp only [zero_smul, add_zero]; ring)
        have hηi : |η.ofLp i| ≤ 4 :=
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le η i : |η.ofLp i| ≤ ‖η‖).trans hhi
        have he_pos : 0 < e η := Real.exp_pos _
        have he_le1 : e η ≤ 1 := hexp_le1
        constructor
        · rw [hderiv1]; dsimp only
          rw [zero_smul, add_zero, add_zero, abs_mul, abs_of_pos he_pos,
            show -8 * Real.pi ^ 2 * s * η.ofLp i = -(8 * (Real.pi ^ 2 * s) * η.ofLp i) by ring,
            abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 8 * (Real.pi ^ 2 * s))]
          have h1 : 8 * (Real.pi ^ 2 * s) * |η.ofLp i| * e η ≤ 32 * Real.pi ^ 2 * s := by
            have : 8 * (Real.pi ^ 2 * s) * |η.ofLp i| ≤ 32 * Real.pi ^ 2 * s := by nlinarith
            nlinarith
          dsimp only [K1]
          have : 0 ≤ (64 * Real.pi ^ 2 + 8 * Real.pi ^ 2 + 1024 * Real.pi ^ 4) * s := by positivity
          linarith
        · rw [hgd2.deriv, abs_mul, abs_of_pos he_pos]
          have htri := abs_add_le (-8 * Real.pi ^ 2 * s) ((8 * Real.pi ^ 2 * s * η.ofLp i) ^ 2)
          have ha1 : |-8 * Real.pi ^ 2 * s| = 8 * Real.pi ^ 2 * s := by
            rw [show -8 * Real.pi ^ 2 * s = -(8 * (Real.pi ^ 2 * s)) by ring, abs_neg,
              abs_of_nonneg (by positivity)]
            ring
          have hs2 : s ^ 2 ≤ s := by nlinarith
          have hη2 : (η.ofLp i) ^ 2 ≤ 16 := by nlinarith [abs_le.mp hηi]
          have ha2 : |(8 * Real.pi ^ 2 * s * η.ofLp i) ^ 2| ≤ 1024 * Real.pi ^ 4 * s := by
            rw [abs_of_nonneg (sq_nonneg _),
              show (8 * Real.pi ^ 2 * s * η.ofLp i) ^ 2 =
                64 * (Real.pi ^ 4 * s ^ 2) * (η.ofLp i) ^ 2 by ring]
            have hpi4s2 : 0 ≤ Real.pi ^ 4 * s ^ 2 := by positivity
            have hpi4 : 0 ≤ Real.pi ^ 4 := by positivity
            nlinarith
          have hmul : |-8 * Real.pi ^ 2 * s + (8 * Real.pi ^ 2 * s * η.ofLp i) ^ 2| * e η ≤
              (8 * Real.pi ^ 2 + 1024 * Real.pi ^ 4) * s := by
            have hsum_le : |-8 * Real.pi ^ 2 * s + (8 * Real.pi ^ 2 * s * η.ofLp i) ^ 2| ≤
                (8 * Real.pi ^ 2 + 1024 * Real.pi ^ 4) * s := by linarith
            exact ((mul_le_mul_of_nonneg_left he_le1 (abs_nonneg _)).trans_eq (mul_one _)).trans
              hsum_le
          dsimp only [K1]
          have : 0 ≤ (64 * Real.pi ^ 2 + 32 * Real.pi ^ 2) * s := by positivity
          linarith
      have hbd := norm_torusLPBlock_nonneg_multiplier_le hLP hg hj0 u x
      have hleC : C_ann * K1 ≤ Ctot := le_max_right _ _
      have hs_mul : C_ann * (K1 * s) ≤ Ctot * s :=
        (mul_le_mul_of_nonneg_right hleC hs0).trans_eq' (by ring)
      have h1 := mul_le_mul_of_nonneg_right (hl1.trans hs_mul) hsup0
      exact hbd.trans (by dsimp only [s] at h1; linarith)

/-- Self-boundedness of the heat semigroup on every Besov–Hölder space $\mathcal{C}^\beta$. -/
theorem exists_heat_self_bound_const :
    ∃ C : ℝ, 0 < C ∧ ∀ {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}, IsDyadicLPPartition 2 χ ϱ →
      ∀ (β : ℝ) {t : ℝ}, 0 ≤ t → ∀ {u : TorusDistribution 2}, MemTorusBesovHolder χ ϱ β u →
        MemTorusBesovHolder χ ϱ β (torusHeatSemigroup t u) ∧
        torusBesovNorm χ ϱ β (torusHeatSemigroup t u) ≤ C * torusBesovNorm χ ϱ β u := by
  obtain ⟨C, hC, hHeat⟩ := exists_heat_block_decay_const
  refine ⟨C, hC, fun {χ ϱ} hLP β t ht u hu ↦ ?_⟩
  have hpoint : ∀ j : ℤ, -1 ≤ j → ∀ x : UnitAddTorus (Fin 2),
      ‖torusLPBlock χ ϱ j (torusHeatSemigroup t u) x‖ ≤
        (C * torusBesovNorm χ ϱ β u) * (2 : ℝ) ^ (-(j : ℝ) * β) := fun j hj x ↦ by
    have hsup := (torusLPBlockSupNorm_le_iff χ ϱ j u).mpr (hu.norm_torusLPBlock_le hj)
    rcases eq_or_lt_of_le hj with rfl | hjgt
    · calc ‖torusLPBlock χ ϱ (-1) (torusHeatSemigroup t u) x‖
          ≤ C * torusLPBlockSupNorm χ ϱ (-1) u := (hHeat hLP ht u x).1
        _ ≤ C * (torusBesovNorm χ ϱ β u * (2 : ℝ) ^ (-((-1 : ℤ) : ℝ) * β)) :=
            mul_le_mul_of_nonneg_left hsup hC.le
        _ = (C * torusBesovNorm χ ϱ β u) * (2 : ℝ) ^ (-((-1 : ℤ) : ℝ) * β) := by ring
    · have hexp1 : Real.exp (-(Real.pi ^ 2 / 2) * (2 : ℝ) ^ (2 * j) * t) ≤ 1 := by
        have hpos : 0 ≤ (Real.pi ^ 2 / 2) * (2 : ℝ) ^ (2 * j) * t := by positivity
        exact Real.exp_le_one_iff.mpr (by linarith)
      calc ‖torusLPBlock χ ϱ j (torusHeatSemigroup t u) x‖
          ≤ C * Real.exp (-(Real.pi ^ 2 / 2) * (2 : ℝ) ^ (2 * j) * t) *
              torusLPBlockSupNorm χ ϱ j u := (hHeat hLP ht u x).2 (by omega)
        _ ≤ C * 1 * (torusBesovNorm χ ϱ β u * (2 : ℝ) ^ (-(j : ℝ) * β)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp1 hC.le) hsup
              (torusLPBlockSupNorm_nonneg _ _ _ _) (by positivity)
        _ = (C * torusBesovNorm χ ϱ β u) * (2 : ℝ) ^ (-(j : ℝ) * β) := by ring
  exact ⟨⟨C * torusBesovNorm χ ϱ β u, mul_nonneg hC.le (torusBesovNorm_nonneg _ _ _ _),
    hpoint⟩, torusBesovNorm_le_of_bound hpoint⟩

private lemma exists_rpow_mul_exp_neg_const {p c : ℝ} (hp : 0 ≤ p) (hc : 0 < c) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, 0 ≤ x → x ^ p * Real.exp (-(c * x)) ≤ M := by
  let k : ℕ := Nat.ceil p
  have hk : p ≤ (k : ℝ) := Nat.le_ceil p
  refine ⟨1 + (Nat.factorial k : ℝ) / c ^ k, by positivity, fun x hx ↦ ?_⟩
  rcases le_or_gt x 1 with hx1 | hx1
  · have hxp : x ^ p ≤ 1 := by
      rcases eq_or_lt_of_le hx with rfl | hxpos
      · rcases eq_or_lt_of_le hp with rfl | hppos
        · simp
        · simp [Real.zero_rpow hppos.ne']
      · exact Real.rpow_le_one hx hx1 hp
    have hexp : Real.exp (-(c * x)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h1 : x ^ p * Real.exp (-(c * x)) ≤ 1 := by nlinarith [Real.exp_pos (-(c * x))]
    have : 0 ≤ (Nat.factorial k : ℝ) / c ^ k := by positivity
    linarith
  · have hxp : x ^ p ≤ x ^ k := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hx1.le hk
    have hfac : (c * x) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (c * x) :=
      Real.pow_div_factorial_le_exp (c * x) (by positivity) k
    have hexp_inv : Real.exp (-(c * x)) ≤ (Nat.factorial k : ℝ) / (c * x) ^ k := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
      exact hfac
    have h1 : x ^ p * Real.exp (-(c * x)) ≤ (Nat.factorial k : ℝ) / c ^ k := by
      calc x ^ p * Real.exp (-(c * x))
          ≤ x ^ k * ((Nat.factorial k : ℝ) / (c * x) ^ k) :=
            mul_le_mul hxp hexp_inv (Real.exp_pos _).le (by positivity)
        _ = (Nat.factorial k : ℝ) / c ^ k := by
            rw [mul_pow]; field_simp [pow_ne_zero k hc.ne', pow_ne_zero k (by linarith : x ≠ 0)]
    linarith

/-- **Parabolic smoothing of the periodic heat semigroup**: for `γ ≥ 0` and `0 < t ≤ T`,
`‖e^{tΔ} u‖_{C^(β + γ)} ≤ C(γ, T) * t ^ (-γ / 2) * ‖u‖_{C^β}`. -/
theorem exists_heat_smoothing_const {γ T : ℝ} (hγ : 0 ≤ γ) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}, IsDyadicLPPartition 2 χ ϱ →
      ∀ (β : ℝ) {t : ℝ}, 0 < t → t ≤ T → ∀ {u : TorusDistribution 2},
        MemTorusBesovHolder χ ϱ β u →
          MemTorusBesovHolder χ ϱ (β + γ) (torusHeatSemigroup t u) ∧
          torusBesovNorm χ ϱ (β + γ) (torusHeatSemigroup t u) ≤
            C * t ^ (-(γ / 2)) * torusBesovNorm χ ϱ β u := by
  obtain ⟨C_h, hC_h, hHeat⟩ := exists_heat_block_decay_const
  obtain ⟨Mγ, hMγ, hExp⟩ := exists_rpow_mul_exp_neg_const (p := γ / 2) (c := Real.pi ^ 2 / 2)
    (by positivity) (by positivity)
  refine ⟨C_h * max ((2 : ℝ) ^ (-γ) * T ^ (γ / 2)) Mγ, by positivity,
    fun {χ ϱ} hLP β t ht htT u hu ↦ ?_⟩
  let K : ℝ := C_h * max ((2 : ℝ) ^ (-γ) * T ^ (γ / 2)) Mγ
  have hpoint : ∀ j : ℤ, -1 ≤ j → ∀ x : UnitAddTorus (Fin 2),
      ‖torusLPBlock χ ϱ j (torusHeatSemigroup t u) x‖ ≤
        (K * t ^ (-(γ / 2)) * torusBesovNorm χ ϱ β u) * (2 : ℝ) ^ (-(j : ℝ) * (β + γ)) := by
    intro j hj x
    have hsup := (torusLPBlockSupNorm_le_iff χ ϱ j u).mpr (hu.norm_torusLPBlock_le hj)
    rcases eq_or_lt_of_le hj with rfl | hjgt
    · have h1 := (hHeat hLP ht.le u x).1
      have ht_pow : (1 : ℝ) ≤ T ^ (γ / 2) * t ^ (-(γ / 2)) := by
        rw [Real.rpow_neg ht.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos ht _)]
        exact Real.rpow_le_rpow ht.le htT (by positivity)
      have h2eq : (2 : ℝ) ^ (-((-1 : ℤ) : ℝ) * β) =
          (2 : ℝ) ^ (-γ) * (2 : ℝ) ^ (-((-1 : ℤ) : ℝ) * (β + γ)) := by
        rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring
      have hleK : C_h * ((2 : ℝ) ^ (-γ) * T ^ (γ / 2)) ≤ K :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) hC_h.le
      calc ‖torusLPBlock χ ϱ (-1) (torusHeatSemigroup t u) x‖
          ≤ C_h * (torusBesovNorm χ ϱ β u * (2 : ℝ) ^ (-((-1 : ℤ) : ℝ) * β)) :=
            h1.trans (mul_le_mul_of_nonneg_left hsup hC_h.le)
        _ = (C_h * (2 : ℝ) ^ (-γ)) * 1 *
              (torusBesovNorm χ ϱ β u * (2 : ℝ) ^ (-((-1 : ℤ) : ℝ) * (β + γ))) := by
            rw [h2eq]; ring
        _ ≤ (C_h * (2 : ℝ) ^ (-γ)) * (T ^ (γ / 2) * t ^ (-(γ / 2))) *
              (torusBesovNorm χ ϱ β u * (2 : ℝ) ^ (-((-1 : ℤ) : ℝ) * (β + γ))) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left ht_pow (by positivity))
              (mul_nonneg (torusBesovNorm_nonneg _ _ _ _) (by positivity))
        _ = (C_h * ((2 : ℝ) ^ (-γ) * T ^ (γ / 2))) * t ^ (-(γ / 2)) *
              torusBesovNorm χ ϱ β u * (2 : ℝ) ^ (-((-1 : ℤ) : ℝ) * (β + γ)) := by ring
        _ ≤ (K * t ^ (-(γ / 2)) * torusBesovNorm χ ϱ β u) *
              (2 : ℝ) ^ (-((-1 : ℤ) : ℝ) * (β + γ)) := by
            have hfac0 : 0 ≤ t ^ (-(γ / 2)) * torusBesovNorm χ ϱ β u *
                (2 : ℝ) ^ (-((-1 : ℤ) : ℝ) * (β + γ)) :=
              mul_nonneg (mul_nonneg (by positivity) (torusBesovNorm_nonneg χ ϱ β u))
                (by positivity)
            exact (mul_le_mul_of_nonneg_right hleK hfac0).trans_eq' (by ring) |>.trans_eq (by ring)
    · have hj0 : 0 ≤ j := by omega
      have h1 := (hHeat hLP ht.le u x).2 hj0
      let s : ℝ := (2 : ℝ) ^ (2 * j) * t
      have hs0 : 0 ≤ s := by positivity
      have hexp_bd : s ^ (γ / 2) * Real.exp (-(Real.pi ^ 2 / 2 * s)) ≤ Mγ := hExp s hs0
      have hfac : Real.exp (-(Real.pi ^ 2 / 2) * (2 : ℝ) ^ (2 * j) * t) *
          (2 : ℝ) ^ (-(j : ℝ) * β) ≤
          Mγ * t ^ (-(γ / 2)) * (2 : ℝ) ^ (-(j : ℝ) * (β + γ)) := by
        have hrewrite : Real.exp (-(Real.pi ^ 2 / 2) * (2 : ℝ) ^ (2 * j) * t) =
            (s ^ (γ / 2) * Real.exp (-(Real.pi ^ 2 / 2 * s))) *
              (t ^ (-(γ / 2)) * (2 : ℝ) ^ (-(j : ℝ) * γ)) := by
          have hs_pow : s ^ (γ / 2) = (2 : ℝ) ^ ((j : ℝ) * γ) * t ^ (γ / 2) := by
            dsimp only [s]
            rw [Real.mul_rpow (zpow_pos two_pos _).le ht.le, ← Real.rpow_intCast,
              ← Real.rpow_mul two_pos.le]
            congr 2; push_cast; ring
          have hcancel : s ^ (γ / 2) * (t ^ (-(γ / 2)) * (2 : ℝ) ^ (-(j : ℝ) * γ)) = 1 := by
            rw [hs_pow]
            have h2c : (2 : ℝ) ^ ((j : ℝ) * γ) * (2 : ℝ) ^ (-(j : ℝ) * γ) = 1 := by
              rw [← Real.rpow_add two_pos]; simp
            have htc : t ^ (γ / 2) * t ^ (-(γ / 2)) = 1 := by
              rw [← Real.rpow_add ht]; simp
            linear_combination t ^ (γ / 2) * t ^ (-(γ / 2)) * h2c + htc
          have hexp_eq : -(Real.pi ^ 2 / 2) * (2 : ℝ) ^ (2 * j) * t = -(Real.pi ^ 2 / 2 * s) := by
            dsimp only [s]; ring
          rw [hexp_eq]
          linear_combination Real.exp (-(Real.pi ^ 2 / 2 * s)) * hcancel.symm
        rw [hrewrite]
        have h2add : (2 : ℝ) ^ (-(j : ℝ) * γ) * (2 : ℝ) ^ (-(j : ℝ) * β) =
            (2 : ℝ) ^ (-(j : ℝ) * (β + γ)) := by
          rw [← Real.rpow_add two_pos]; congr 1; ring
        calc (s ^ (γ / 2) * Real.exp (-(Real.pi ^ 2 / 2 * s))) *
                (t ^ (-(γ / 2)) * (2 : ℝ) ^ (-(j : ℝ) * γ)) * (2 : ℝ) ^ (-(j : ℝ) * β)
            ≤ Mγ * (t ^ (-(γ / 2)) * (2 : ℝ) ^ (-(j : ℝ) * γ)) * (2 : ℝ) ^ (-(j : ℝ) * β) := by
              gcongr
          _ = Mγ * t ^ (-(γ / 2)) * ((2 : ℝ) ^ (-(j : ℝ) * γ) * (2 : ℝ) ^ (-(j : ℝ) * β)) := by
              ring
          _ = Mγ * t ^ (-(γ / 2)) * (2 : ℝ) ^ (-(j : ℝ) * (β + γ)) := by rw [h2add]
      have hleK : C_h * Mγ ≤ K := mul_le_mul_of_nonneg_left (le_max_right _ _) hC_h.le
      calc ‖torusLPBlock χ ϱ j (torusHeatSemigroup t u) x‖
          ≤ C_h * Real.exp (-(Real.pi ^ 2 / 2) * (2 : ℝ) ^ (2 * j) * t) *
              (torusBesovNorm χ ϱ β u * (2 : ℝ) ^ (-(j : ℝ) * β)) :=
            h1.trans (mul_le_mul_of_nonneg_left hsup (by positivity))
        _ = C_h * torusBesovNorm χ ϱ β u *
              (Real.exp (-(Real.pi ^ 2 / 2) * (2 : ℝ) ^ (2 * j) * t) *
                (2 : ℝ) ^ (-(j : ℝ) * β)) := by ring
        _ ≤ C_h * torusBesovNorm χ ϱ β u *
              (Mγ * t ^ (-(γ / 2)) * (2 : ℝ) ^ (-(j : ℝ) * (β + γ))) :=
            mul_le_mul_of_nonneg_left hfac (mul_nonneg hC_h.le (torusBesovNorm_nonneg _ _ _ _))
        _ = (C_h * Mγ) * t ^ (-(γ / 2)) * torusBesovNorm χ ϱ β u *
              (2 : ℝ) ^ (-(j : ℝ) * (β + γ)) := by ring
        _ ≤ (K * t ^ (-(γ / 2)) * torusBesovNorm χ ϱ β u) *
              (2 : ℝ) ^ (-(j : ℝ) * (β + γ)) := by
            have hfac0 : 0 ≤ t ^ (-(γ / 2)) * torusBesovNorm χ ϱ β u *
                (2 : ℝ) ^ (-(j : ℝ) * (β + γ)) :=
              mul_nonneg (mul_nonneg (by positivity) (torusBesovNorm_nonneg χ ϱ β u))
                (by positivity)
            exact (mul_le_mul_of_nonneg_right hleK hfac0).trans_eq' (by ring) |>.trans_eq (by ring)
  exact ⟨⟨K * t ^ (-(γ / 2)) * torusBesovNorm χ ϱ β u,
    mul_nonneg (by positivity) (torusBesovNorm_nonneg _ _ _ _), hpoint⟩,
    torusBesovNorm_le_of_bound hpoint⟩

/-- **Heat semigroup time-increment bound** in lower regularity $\mathcal{C}^{\beta - 2\theta}$
($0 \le \theta \le 1$, $t \ge 0$): `‖e^{tΔ} u - u‖_{C^(β - 2θ)} ≤ C * t^θ * ‖u‖_{C^β}`. -/
theorem exists_heat_sub_id_besov_const :
    ∃ C : ℝ, 0 < C ∧ ∀ {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}, IsDyadicLPPartition 2 χ ϱ →
      ∀ (β : ℝ) {θ t : ℝ}, 0 ≤ θ → θ ≤ 1 → 0 ≤ t →
        ∀ {u : TorusDistribution 2}, MemTorusBesovHolder χ ϱ β u →
          MemTorusBesovHolder χ ϱ (β - 2 * θ) (torusHeatSemigroup t u - u) ∧
          torusBesovNorm χ ϱ (β - 2 * θ) (torusHeatSemigroup t u - u) ≤
            C * t ^ θ * torusBesovNorm χ ϱ β u := by
  obtain ⟨C, hC, hSub⟩ := exists_heat_sub_id_block_const
  refine ⟨C, hC, fun {χ ϱ} hLP β θ t hθ0 hθ1 ht u hu ↦ ?_⟩
  have hmin_le : ∀ x : ℝ, 0 ≤ x → min 1 x ≤ x ^ θ := fun x hx ↦ by
    rcases le_or_gt x 1 with hx1 | hx1
    · rw [min_eq_right hx1]
      rcases eq_or_lt_of_le hx with rfl | hxpos
      · rcases eq_or_lt_of_le hθ0 with rfl | hθpos
        · simp
        · simp [Real.zero_rpow hθpos.ne']
      · calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
          _ ≤ x ^ θ := Real.rpow_le_rpow_of_exponent_ge hxpos hx1 hθ1
    · rw [min_eq_left hx1.le]
      exact Real.one_le_rpow hx1.le hθ0
  have hpoint : ∀ j : ℤ, -1 ≤ j → ∀ x : UnitAddTorus (Fin 2),
      ‖torusLPBlock χ ϱ j (torusHeatSemigroup t u - u) x‖ ≤
        (C * t ^ θ * torusBesovNorm χ ϱ β u) * (2 : ℝ) ^ (-(j : ℝ) * (β - 2 * θ)) := by
    intro j hj x
    have h1 := hSub hLP ht hj u x
    have hsup := (torusLPBlockSupNorm_le_iff χ ϱ j u).mpr (hu.norm_torusLPBlock_le hj)
    have hm : min 1 ((2 : ℝ) ^ (2 * j) * t) ≤
        (2 : ℝ) ^ (((2 * j : ℤ) : ℝ) * θ) * t ^ θ :=
      (hmin_le ((2 : ℝ) ^ (2 * j) * t) (by positivity)).trans_eq <| by
        rw [Real.mul_rpow (zpow_pos two_pos _).le ht, ← Real.rpow_intCast,
          ← Real.rpow_mul two_pos.le]
    calc ‖torusLPBlock χ ϱ j (torusHeatSemigroup t u - u) x‖
        ≤ C * ((2 : ℝ) ^ (((2 * j : ℤ) : ℝ) * θ) * t ^ θ) *
            (torusBesovNorm χ ϱ β u * (2 : ℝ) ^ (-(j : ℝ) * β)) :=
          h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hm hC.le) hsup
            (torusLPBlockSupNorm_nonneg _ _ _ _) (by positivity))
      _ = (C * t ^ θ * torusBesovNorm χ ϱ β u) *
            ((2 : ℝ) ^ (((2 * j : ℤ) : ℝ) * θ) * (2 : ℝ) ^ (-(j : ℝ) * β)) := by ring
      _ = (C * t ^ θ * torusBesovNorm χ ϱ β u) * (2 : ℝ) ^ (-(j : ℝ) * (β - 2 * θ)) := by
          rw [← Real.rpow_add two_pos]; congr 2; push_cast; ring
  exact ⟨⟨C * t ^ θ * torusBesovNorm χ ϱ β u,
    mul_nonneg (by positivity) (torusBesovNorm_nonneg _ _ _ _), hpoint⟩,
    torusBesovNorm_le_of_bound hpoint⟩

/-- **Time-Hölder $L^\infty$ bound for the heat semigroup**: for $0 < \alpha < 1$, $0 \le s \le t$,
and $u \in \mathcal{C}^\alpha$,
`‖rep (e^{tΔ} u - e^{sΔ} u) x‖ ≤ C(α) * (t - s)^(α/2) * ‖u‖_{C^α}`. -/
theorem exists_heat_time_holder_rep_const {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}, IsDyadicLPPartition 2 χ ϱ →
      ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → ∀ {u : TorusDistribution 2}, MemTorusBesovHolder χ ϱ α u →
        ∀ x : UnitAddTorus (Fin 2),
          ‖torusContinuousRep χ ϱ (torusHeatSemigroup t u - torusHeatSemigroup s u) x‖ ≤
            C * (t - s) ^ (α / 2) * torusBesovNorm χ ϱ α u := by
  obtain ⟨C_sub, hC_sub, hSub⟩ := exists_heat_sub_id_block_const
  obtain ⟨C_self, hC_self, hSelf⟩ := exists_heat_self_bound_const
  have hr_hi : (2 : ℝ) ^ (-α) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα0)
  have hr_lo : (2 : ℝ) ^ (-(2 - α)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr (by linarith))
  let C1 : ℝ := C_sub * C_self * ((2 : ℝ) ^ α + (1 - (2 : ℝ) ^ (-α))⁻¹)
  let C2 : ℝ := C_sub * C_self *
    ((2 : ℝ) ^ (α - 2) + (1 - (2 : ℝ) ^ (-(2 - α)))⁻¹ + (1 - (2 : ℝ) ^ (-α))⁻¹)
  refine ⟨max C1 C2, lt_of_lt_of_le (by positivity : (0 : ℝ) < C1) (le_max_left _ _),
    fun {χ ϱ} hLP s t hs hst u hu x ↦ ?_⟩
  let h : ℝ := t - s
  have hh0 : 0 ≤ h := sub_nonneg.mpr hst
  have hnorm0 : 0 ≤ torusBesovNorm χ ϱ α u := torusBesovNorm_nonneg _ _ _ _
  have hdiff_eq : torusHeatSemigroup t u - torusHeatSemigroup s u =
      torusHeatSemigroup h (torusHeatSemigroup s u) - torusHeatSemigroup s u := by
    rw [← torusHeatSemigroup_add hh0 hs, show h + s = t by dsimp only [h]; ring]
  rw [hdiff_eq]
  let v : TorusDistribution 2 := torusHeatSemigroup s u
  have hv := hSelf hLP α hs hu
  have hsum_v : Summable (fun n : ℕ ↦
      ‖torusLPBlock χ ϱ ((n : ℤ) - 1) (torusHeatSemigroup h v - v) x‖) := by
    have hv' := (hSelf hLP α hh0 hv.1).1.sub hv.1
    rw [← summable_nat_add_iff 1]
    refine ((summable_geometric_of_lt_one (by positivity) hr_hi).mul_left
      (torusBesovNorm χ ϱ α (torusHeatSemigroup h v - v))).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    simpa [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, ← Real.rpow_natCast,
      ← Real.rpow_mul two_pos.le, mul_comm] using
        hv'.norm_torusLPBlock_le (j := (m : ℤ)) (by omega) x
  have hrep_le : ‖torusContinuousRep χ ϱ (torusHeatSemigroup h v - v) x‖ ≤
      ∑' n : ℕ, ‖torusLPBlock χ ϱ ((n : ℤ) - 1) (torusHeatSemigroup h v - v) x‖ := by
    rw [pamContRep_apply]; exact norm_tsum_le_tsum_norm hsum_v
  have hblock : ∀ j : ℤ, -1 ≤ j →
      ‖torusLPBlock χ ϱ j (torusHeatSemigroup h v - v) x‖ ≤
        C_sub * min 1 ((2 : ℝ) ^ (2 * j) * h) *
          (C_self * torusBesovNorm χ ϱ α u * (2 : ℝ) ^ (-(j : ℝ) * α)) := fun j hj ↦ by
    have h1 := hSub hLP hh0 hj v x
    have hsup := (torusLPBlockSupNorm_le_iff χ ϱ j v).mpr (hv.1.norm_torusLPBlock_le hj)
    have h2 : torusLPBlockSupNorm χ ϱ j v ≤
        C_self * torusBesovNorm χ ϱ α u * (2 : ℝ) ^ (-(j : ℝ) * α) :=
      hsup.trans (mul_le_mul_of_nonneg_right hv.2 (by positivity))
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  rcases eq_or_lt_of_le hh0 with hh_eq | hhpos
  · have hzero : h = 0 := hh_eq.symm
    rw [hzero, torusHeatSemigroup_zero, sub_self, torusContinuousRep_zero, Pi.zero_apply, norm_zero]
    positivity
  by_cases hh1 : 1 ≤ h
  · have hpow1 : (1 : ℝ) ≤ h ^ (α / 2) := Real.one_le_rpow hh1 (by positivity)
    have htsum_bd : ∑' n : ℕ, ‖torusLPBlock χ ϱ ((n : ℤ) - 1) (torusHeatSemigroup h v - v) x‖ ≤
        C1 * torusBesovNorm χ ϱ α u := by
      rw [← hsum_v.sum_add_tsum_nat_add 1, Finset.sum_range_one]
      have h0 : ‖torusLPBlock χ ϱ (((0 : ℕ) : ℤ) - 1) (torusHeatSemigroup h v - v) x‖ ≤
          C_sub * C_self * (2 : ℝ) ^ α * torusBesovNorm χ ϱ α u := by
        have hb := hblock (-1) le_rfl
        have hm : min 1 ((2 : ℝ) ^ (2 * (-1 : ℤ)) * h) ≤ 1 := min_le_left _ _
        have h1 : C_sub * min 1 ((2 : ℝ) ^ (2 * (-1 : ℤ)) * h) ≤ C_sub := by nlinarith
        simpa [mul_assoc, mul_left_comm, mul_comm] using
          hb.trans (mul_le_mul_of_nonneg_right h1 (by positivity))
      have hgeom : HasSum (fun m : ℕ ↦
          (C_sub * C_self * torusBesovNorm χ ϱ α u) * ((2 : ℝ) ^ (-α)) ^ m)
          ((C_sub * C_self * torusBesovNorm χ ϱ α u) * (1 - (2 : ℝ) ^ (-α))⁻¹) :=
        (hasSum_geometric_of_lt_one (by positivity) hr_hi).mul_left _
      have htail : ∑' m : ℕ, ‖torusLPBlock χ ϱ (((m + 1 : ℕ) : ℤ) - 1)
            (torusHeatSemigroup h v - v) x‖ ≤
          C_sub * C_self * (1 - (2 : ℝ) ^ (-α))⁻¹ * torusBesovNorm χ ϱ α u := by
        refine (((summable_nat_add_iff 1).mpr hsum_v).tsum_le_tsum (fun m ↦ ?_)
          hgeom.summable).trans_eq (by rw [hgeom.tsum_eq]; ring)
        have hb := hblock (m : ℤ) (by omega)
        have hm : min 1 ((2 : ℝ) ^ (2 * (m : ℤ)) * h) ≤ 1 := min_le_left _ _
        have h1 : C_sub * min 1 ((2 : ℝ) ^ (2 * (m : ℤ)) * h) ≤ C_sub := by nlinarith
        have hmeq : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
        rw [hmeq]
        refine (hb.trans (mul_le_mul_of_nonneg_right h1 (by positivity))).trans_eq ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, Int.cast_natCast]
        have : -((m : ℝ) * α) = -α * (m : ℝ) := by ring
        rw [neg_mul, this]; ring
      exact (add_le_add h0 htail).trans_eq (by dsimp only [C1]; ring)
    calc ‖torusContinuousRep χ ϱ (torusHeatSemigroup h v - v) x‖
        ≤ C1 * torusBesovNorm χ ϱ α u := hrep_le.trans htsum_bd
      _ ≤ max C1 C2 * h ^ (α / 2) * torusBesovNorm χ ϱ α u := by
          have : C1 ≤ max C1 C2 * h ^ (α / 2) :=
            (le_max_left C1 C2).trans (le_mul_of_one_le_right
              (le_trans (by positivity) (le_max_left C1 C2)) hpow1)
          exact mul_le_mul_of_nonneg_right this hnorm0
  · push Not at hh1
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hinv_ge : 1 ≤ h⁻¹ := (one_le_inv₀ hhpos).mpr hh1.le
    have hlog_nonneg : 0 ≤ Real.log h⁻¹ / (2 * Real.log 2) :=
      div_nonneg (Real.log_nonneg hinv_ge) (by positivity)
    let J : ℕ := Nat.floor (Real.log h⁻¹ / (2 * Real.log 2))
    have hJ_le : (J : ℝ) ≤ Real.log h⁻¹ / (2 * Real.log 2) := Nat.floor_le hlog_nonneg
    have hJ_lt : Real.log h⁻¹ / (2 * Real.log 2) < (J : ℝ) + 1 := Nat.lt_floor_add_one _
    have h22J_le : (2 : ℝ) ^ (2 * J) ≤ h⁻¹ := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos, ← Real.exp_log (inv_pos.mpr hhpos)]
      refine Real.exp_le_exp.mpr ?_
      have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 2)).mp hJ_le
      push_cast; linarith
    have hinv_le : h⁻¹ ≤ (2 : ℝ) ^ (2 * (J + 1)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos, ← Real.exp_log (inv_pos.mpr hhpos)]
      refine Real.exp_le_exp.mpr ?_
      have hmul := ((div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 2)).mp hJ_lt).le
      push_cast; linarith
    have hpow_hi : (2 : ℝ) ^ (-((J + 1 : ℕ) : ℝ) * α) ≤ h ^ (α / 2) := by
      have h1 : (2 : ℝ) ^ (-(2 * (J + 1) : ℕ) : ℝ) ≤ h := by
        rw [Real.rpow_neg two_pos.le, Real.rpow_natCast]
        exact (inv_le_comm₀ (pow_pos two_pos _) hhpos).mpr hinv_le
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ α / 2)
      rw [← Real.rpow_mul two_pos.le] at h2
      refine le_trans (le_of_eq ?_) h2
      congr 1; push_cast; ring
    have hpow_lo : h * (2 : ℝ) ^ ((J : ℝ) * (2 - α)) ≤ h ^ (α / 2) := by
      have h1 : (2 : ℝ) ^ ((J : ℝ) * (2 - α)) ≤ h ^ (-(1 - α / 2)) := by
        have := Real.rpow_le_rpow (by positivity) h22J_le (by linarith : 0 ≤ 1 - α / 2)
        rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le] at this
        have hexp : ((2 * J : ℕ) : ℝ) * (1 - α / 2) = (J : ℝ) * (2 - α) := by push_cast; ring
        rw [hexp, Real.inv_rpow hhpos.le, ← Real.rpow_neg hhpos.le] at this
        exact this
      calc h * (2 : ℝ) ^ ((J : ℝ) * (2 - α))
          ≤ h * h ^ (-(1 - α / 2)) := mul_le_mul_of_nonneg_left h1 hhpos.le
        _ = h ^ (1 : ℝ) * h ^ (-(1 - α / 2)) := by rw [Real.rpow_one]
        _ = h ^ (α / 2) := by rw [← Real.rpow_add hhpos]; congr 1; ring
    rw [← hsum_v.sum_add_tsum_nat_add (J + 2)] at hrep_le
    have hlow_sum : ∑ n ∈ Finset.range (J + 2),
        ‖torusLPBlock χ ϱ ((n : ℤ) - 1) (torusHeatSemigroup h v - v) x‖ ≤
        C_sub * C_self * ((2 : ℝ) ^ (α - 2) + (1 - (2 : ℝ) ^ (-(2 - α)))⁻¹) *
          h ^ (α / 2) * torusBesovNorm χ ϱ α u := by
      rw [Finset.sum_range_succ']
      have h0 : ‖torusLPBlock χ ϱ (((0 : ℕ) : ℤ) - 1) (torusHeatSemigroup h v - v) x‖ ≤
          C_sub * C_self * (2 : ℝ) ^ (α - 2) * h ^ (α / 2) * torusBesovNorm χ ϱ α u := by
        have hb := hblock (-1) le_rfl
        have hm : min 1 ((2 : ℝ) ^ (2 * (-1 : ℤ)) * h) ≤ (2 : ℝ) ^ (-2 : ℝ) * h := by
          refine (min_le_right _ _).trans_eq ?_
          rw [show (2 * (-1 : ℤ)) = (-2 : ℤ) by omega, ← Real.rpow_intCast]; norm_num
        have hh_le : h ≤ h ^ (α / 2) := by
          calc h = h ^ (1 : ℝ) := (Real.rpow_one h).symm
            _ ≤ h ^ (α / 2) := Real.rpow_le_rpow_of_exponent_ge hhpos hh1.le (by linarith)
        have h2eq : (2 : ℝ) ^ (-2 : ℝ) * (2 : ℝ) ^ (-((-1 : ℤ) : ℝ) * α) =
            (2 : ℝ) ^ (α - 2) := by
          rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring
        have hstep : ‖torusLPBlock χ ϱ (-1) (torusHeatSemigroup h v - v) x‖ ≤
            C_sub * ((2 : ℝ) ^ (-2 : ℝ) * h) *
              (C_self * torusBesovNorm χ ϱ α u * (2 : ℝ) ^ (-((-1 : ℤ) : ℝ) * α)) :=
          hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hC_sub.le)
            (by positivity))
        have hzero_eq : (((0 : ℕ) : ℤ) - 1) = (-1 : ℤ) := by omega
        rw [hzero_eq]
        calc ‖torusLPBlock χ ϱ (-1) (torusHeatSemigroup h v - v) x‖
            ≤ C_sub * C_self * ((2 : ℝ) ^ (-2 : ℝ) * (2 : ℝ) ^ (-((-1 : ℤ) : ℝ) * α)) *
                h * torusBesovNorm χ ϱ α u := by linarith
          _ = C_sub * C_self * (2 : ℝ) ^ (α - 2) * h * torusBesovNorm χ ϱ α u := by rw [h2eq]
          _ ≤ C_sub * C_self * (2 : ℝ) ^ (α - 2) * h ^ (α / 2) * torusBesovNorm χ ϱ α u := by
              gcongr
      have hmid : ∑ m ∈ Finset.range (J + 1),
          ‖torusLPBlock χ ϱ (((m + 1 : ℕ) : ℤ) - 1) (torusHeatSemigroup h v - v) x‖ ≤
          C_sub * C_self * (1 - (2 : ℝ) ^ (-(2 - α)))⁻¹ *
            h ^ (α / 2) * torusBesovNorm χ ϱ α u := by
        have hterm : ∀ m ∈ Finset.range (J + 1),
            ‖torusLPBlock χ ϱ (((m + 1 : ℕ) : ℤ) - 1) (torusHeatSemigroup h v - v) x‖ ≤
            (C_sub * C_self * (h * (2 : ℝ) ^ ((J : ℝ) * (2 - α))) * torusBesovNorm χ ϱ α u) *
              ((2 : ℝ) ^ (-(2 - α))) ^ (J - m) := fun m hm ↦ by
          rw [Finset.mem_range] at hm
          have hmeq : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
          rw [hmeq]
          have hb := hblock (m : ℤ) (by omega)
          have h1 := hb.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (min_le_right _ _) hC_sub.le) (by positivity))
          refine h1.trans_eq ?_
          rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le,
            show (2 : ℝ) ^ (2 * (m : ℤ)) = (2 : ℝ) ^ ((2 * m : ℕ) : ℝ) by
              rw [Real.rpow_natCast, show (2 * (m : ℤ)) = ((2 * m : ℕ) : ℤ) by omega, zpow_natCast]]
          have hexp : (2 : ℝ) ^ ((2 * m : ℕ) : ℝ) * (2 : ℝ) ^ (-((m : ℤ) : ℝ) * α) =
              (2 : ℝ) ^ ((J : ℝ) * (2 - α)) * (2 : ℝ) ^ (-(2 - α) * ((J - m : ℕ) : ℝ)) := by
            rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
            congr 1; push_cast [Nat.cast_sub (by omega : m ≤ J)]; ring
          linear_combination (C_sub * C_self * h * torusBesovNorm χ ϱ α u) * hexp
        have hsum_rev : ∑ m ∈ Finset.range (J + 1), ((2 : ℝ) ^ (-(2 - α))) ^ (J - m) =
            ∑ d ∈ Finset.range (J + 1), ((2 : ℝ) ^ (-(2 - α))) ^ d := by
          refine Finset.sum_nbij (fun m ↦ J - m) ?_ ?_ ?_ ?_
          · intro m hm; rw [Finset.mem_range] at hm ⊢; omega
          · intro a ha b hb hab
            simp only [Finset.mem_coe, Finset.mem_range] at ha hb
            dsimp only at hab; omega
          · intro d hd
            simp only [Finset.mem_coe, Finset.mem_range] at hd
            exact ⟨J - d, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)),
              by dsimp only; omega⟩
          · intro _ _; rfl
        have hgeom_lo : ∑ d ∈ Finset.range (J + 1), ((2 : ℝ) ^ (-(2 - α))) ^ d ≤
            (1 - (2 : ℝ) ^ (-(2 - α)))⁻¹ :=
          (summable_geometric_of_lt_one (by positivity) hr_lo).sum_le_tsum (Finset.range (J + 1))
            (fun _ _ ↦ by positivity) |>.trans_eq
              (tsum_geometric_of_lt_one (by positivity) hr_lo)
        calc ∑ m ∈ Finset.range (J + 1),
              ‖torusLPBlock χ ϱ (((m + 1 : ℕ) : ℤ) - 1) (torusHeatSemigroup h v - v) x‖
            ≤ (C_sub * C_self * (h * (2 : ℝ) ^ ((J : ℝ) * (2 - α))) * torusBesovNorm χ ϱ α u) *
                ∑ m ∈ Finset.range (J + 1), ((2 : ℝ) ^ (-(2 - α))) ^ (J - m) := by
              rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
          _ ≤ (C_sub * C_self * h ^ (α / 2) * torusBesovNorm χ ϱ α u) *
                (1 - (2 : ℝ) ^ (-(2 - α)))⁻¹ := by
              rw [hsum_rev]
              exact mul_le_mul (by gcongr) hgeom_lo
                (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
          _ = C_sub * C_self * (1 - (2 : ℝ) ^ (-(2 - α)))⁻¹ *
                h ^ (α / 2) * torusBesovNorm χ ϱ α u := by ring
      linarith
    have hhi_sum : ∑' m : ℕ, ‖torusLPBlock χ ϱ (((m + (J + 2) : ℕ) : ℤ) - 1)
          (torusHeatSemigroup h v - v) x‖ ≤
        C_sub * C_self * (1 - (2 : ℝ) ^ (-α))⁻¹ * h ^ (α / 2) * torusBesovNorm χ ϱ α u := by
      have hgeom : HasSum (fun m : ℕ ↦
          (C_sub * C_self * (2 : ℝ) ^ (-((J + 1 : ℕ) : ℝ) * α) * torusBesovNorm χ ϱ α u) *
            ((2 : ℝ) ^ (-α)) ^ m)
          ((C_sub * C_self * (2 : ℝ) ^ (-((J + 1 : ℕ) : ℝ) * α) * torusBesovNorm χ ϱ α u) *
            (1 - (2 : ℝ) ^ (-α))⁻¹) :=
        (hasSum_geometric_of_lt_one (by positivity) hr_hi).mul_left _
      have hts := ((summable_nat_add_iff (J + 2)).mpr hsum_v).tsum_le_tsum (fun m ↦ by
        have hb := hblock (((m + (J + 2) : ℕ) : ℤ) - 1) (by omega)
        have h1 := hb.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (min_le_left _ _) hC_sub.le) (by positivity))
        refine h1.trans_eq ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
        have hexp : (2 : ℝ) ^ (-((((m + (J + 2) : ℕ) : ℤ) - 1 : ℤ) : ℝ) * α) =
            (2 : ℝ) ^ (-((J + 1 : ℕ) : ℝ) * α) * (2 : ℝ) ^ (-α * (m : ℝ)) := by
          rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring
        linear_combination (C_sub * C_self * torusBesovNorm χ ϱ α u) * hexp) hgeom.summable
      rw [hgeom.tsum_eq] at hts
      calc _ ≤ (C_sub * C_self * h ^ (α / 2) * torusBesovNorm χ ϱ α u) *
                (1 - (2 : ℝ) ^ (-α))⁻¹ := hts.trans (by gcongr)
        _ = C_sub * C_self * (1 - (2 : ℝ) ^ (-α))⁻¹ *
              h ^ (α / 2) * torusBesovNorm χ ϱ α u := by ring
    have hC2 : C2 * h ^ (α / 2) * torusBesovNorm χ ϱ α u ≤
        max C1 C2 * h ^ (α / 2) * torusBesovNorm χ ϱ α u := by
      have := le_max_right C1 C2; gcongr
    dsimp only [C2] at hC2
    linarith

/-- Strong right-continuity at `t = 0` of `e^{tΔ} u` in $\mathcal{C}^\beta$ for every
little Besov–Hölder distribution $u \in c^\beta(\mathbb{T}^2)$. -/
theorem tendsto_torusHeatSemigroup_sub_zero_of_little {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {β : ℝ} {u : TorusDistribution 2}
    (hu : MemLittleTorusBesovHolder χ ϱ β u) :
    Tendsto (fun t : ℝ ↦ torusBesovNorm χ ϱ β (torusHeatSemigroup t u - u))
      (𝓝[Set.Ici 0] 0) (𝓝 0) := by
  obtain ⟨C, hC, hSub⟩ := exists_heat_sub_id_block_const
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨J, hJ⟩ := hu.2 (ε / (2 * C)) (div_pos hε (by positivity))
  let δ : ℝ := min 1 ((ε / (2 * C)) / ((2 : ℝ) ^ (2 * J) * (torusBesovNorm χ ϱ β u + 1)))
  have hδ : 0 < δ := lt_min one_pos (div_pos (div_pos hε (by positivity))
    (mul_pos (pow_pos two_pos _) (by linarith [torusBesovNorm_nonneg χ ϱ β u])))
  refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
  have ht0 : 0 ≤ t := ht
  have htle : t < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht0] at hdist; exact hdist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (torusBesovNorm_nonneg _ _ _ _)]
  have hle_half : torusBesovNorm χ ϱ β (torusHeatSemigroup t u - u) ≤ ε / 2 := by
    refine torusBesovNorm_le_of_bound fun j hj x ↦ ?_
    have hb := hSub hLP ht0 hj u x
    by_cases hjJ : j < (J : ℤ)
    · have hsup := (torusLPBlockSupNorm_le_iff χ ϱ j u).mpr (hu.1.norm_torusLPBlock_le hj)
      have hpow : (2 : ℝ) ^ (2 * j) ≤ (2 : ℝ) ^ (2 * J) := by
        rw [← zpow_natCast]; exact zpow_le_zpow_right₀ one_le_two (by omega)
      have htle2 : t ≤ (ε / (2 * C)) / ((2 : ℝ) ^ (2 * J) * (torusBesovNorm χ ϱ β u + 1)) :=
        htle.le.trans (min_le_right _ _)
      have hfac : C * ((2 : ℝ) ^ (2 * j) * t) * torusBesovNorm χ ϱ β u ≤ ε / 2 := by
        have h1 : (2 : ℝ) ^ (2 * j) * t * torusBesovNorm χ ϱ β u ≤
            (2 : ℝ) ^ (2 * J) * (torusBesovNorm χ ϱ β u + 1) * t := by
          have : torusBesovNorm χ ϱ β u ≤ torusBesovNorm χ ϱ β u + 1 := by linarith
          nlinarith [mul_le_mul hpow this (torusBesovNorm_nonneg _ _ _ _) (by positivity)]
        have hbp : 0 < (2 : ℝ) ^ (2 * J) * (torusBesovNorm χ ϱ β u + 1) :=
          mul_pos (pow_pos two_pos _) (by linarith [torusBesovNorm_nonneg χ ϱ β u])
        have h2 : (2 : ℝ) ^ (2 * J) * (torusBesovNorm χ ϱ β u + 1) * t ≤ ε / (2 * C) :=
          (mul_le_mul_of_nonneg_left htle2 hbp.le).trans_eq (mul_div_cancel₀ _ hbp.ne')
        have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hC.le
        have h4 : C * (ε / (2 * C)) = ε / 2 := by field_simp [hC.ne']
        linarith
      calc ‖torusLPBlock χ ϱ j (torusHeatSemigroup t u - u) x‖
          ≤ C * ((2 : ℝ) ^ (2 * j) * t) *
              (torusBesovNorm χ ϱ β u * (2 : ℝ) ^ (-(j : ℝ) * β)) :=
            hb.trans (mul_le_mul (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le) hsup
              (torusLPBlockSupNorm_nonneg _ _ _ _) (by positivity))
        _ = (C * ((2 : ℝ) ^ (2 * j) * t) * torusBesovNorm χ ϱ β u) *
              (2 : ℝ) ^ (-(j : ℝ) * β) := by ring
        _ ≤ (ε / 2) * (2 : ℝ) ^ (-(j : ℝ) * β) :=
            mul_le_mul_of_nonneg_right hfac (by positivity)
    · push Not at hjJ
      have hjn : ∃ m : ℕ, j = (m : ℤ) ∧ J ≤ m := ⟨j.toNat, by omega, by omega⟩
      rcases hjn with ⟨m, rfl, hmJ⟩
      have hsup : torusLPBlockSupNorm χ ϱ (m : ℤ) u ≤
          (ε / (2 * C)) * (2 : ℝ) ^ (-((m : ℤ) : ℝ) * β) := by
        refine (torusLPBlockSupNorm_le_iff _ _ _ _).mpr fun y ↦ ?_
        have hm := hJ m hmJ y
        have hmul := mul_le_mul_of_nonneg_right hm
          (by positivity : 0 ≤ (2 : ℝ) ^ (-((m : ℤ) : ℝ) * β))
        have hc : (2 : ℝ) ^ ((m : ℝ) * β) * (2 : ℝ) ^ (-((m : ℤ) : ℝ) * β) = 1 := by
          rw [← Real.rpow_add two_pos]; simp
        linarith [show (2 : ℝ) ^ ((m : ℝ) * β) * ‖torusLPBlock χ ϱ (m : ℤ) u y‖ *
            (2 : ℝ) ^ (-((m : ℤ) : ℝ) * β) = ‖torusLPBlock χ ϱ (m : ℤ) u y‖ by
          linear_combination ‖torusLPBlock χ ϱ (m : ℤ) u y‖ * hc]
      calc ‖torusLPBlock χ ϱ (m : ℤ) (torusHeatSemigroup t u - u) x‖
          ≤ C * 1 * ((ε / (2 * C)) * (2 : ℝ) ^ (-((m : ℤ) : ℝ) * β)) :=
            hb.trans (mul_le_mul (mul_le_mul_of_nonneg_left (min_le_left _ _) hC.le) hsup
              (torusLPBlockSupNorm_nonneg _ _ _ _) (by positivity))
        _ = (ε / 2) * (2 : ℝ) ^ (-((m : ℤ) : ℝ) * β) := by field_simp [hC.ne']
  linarith

/-- Continuity of the heat trajectory `t ↦ e^{tΔ} u` on `(0, T]` in $\mathcal{C}^{\beta + \gamma}$
for every $\gamma \ge 0$ and $u \in \mathcal{C}^\beta$. -/
theorem isContOnTorusBesov_heat_Ioc {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {β γ T : ℝ} (hγ : 0 ≤ γ) (hT : 0 < T)
    {u : TorusDistribution 2} (hu : MemTorusBesovHolder χ ϱ β u) :
    IsContOnTorusBesov χ ϱ (β + γ) (Set.Ioc 0 T) (fun t ↦ torusHeatSemigroup t u) := by
  obtain ⟨Cs, hCs, hSm⟩ := exists_heat_smoothing_const hγ hT
  obtain ⟨Cs2, hCs2, hSm2⟩ := exists_heat_smoothing_const (γ := γ + 1) (by linarith) hT
  obtain ⟨Csub, hCsub, hSub⟩ := exists_heat_sub_id_besov_const
  obtain ⟨Cself, hCself, hSelf⟩ := exists_heat_self_bound_const
  refine ⟨fun t ht ↦ (hSm hLP β ht.1 ht.2 hu).1, fun t₀ ht₀ ↦ ?_⟩
  let η : ℝ := t₀ / 2
  have hη : 0 < η := half_pos ht₀.1
  have hηT : η ≤ T := by dsimp only [η]; linarith [ht₀.1, ht₀.2]
  have hmem_η := (hSm2 hLP β hη hηT hu).1
  have hU : Set.Ioi η ∈ 𝓝[Set.Ioc 0 T] t₀ :=
    mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr (by
      dsimp only [η]; linarith [ht₀.1])))
  have htend1 : Tendsto (fun t : ℝ ↦
      Cself * Csub * |t - t₀| ^ ((1 : ℝ) / 2) *
        torusBesovNorm χ ϱ (β + γ + 1) (torusHeatSemigroup η u))
      (𝓝[Set.Ioc 0 T] t₀) (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ ↦ |t - t₀| ^ ((1 : ℝ) / 2)) :=
      ((continuous_id.sub continuous_const).abs).rpow_const fun _ ↦ Or.inr (by norm_num)
    have ht1 : Tendsto (fun t : ℝ ↦ |t - t₀| ^ ((1 : ℝ) / 2)) (𝓝[Set.Ioc 0 T] t₀) (𝓝 0) := by
      have := (hcont.continuousAt (x := t₀)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioc 0 T))
      simpa using this
    simpa [mul_assoc] using (ht1.const_mul (Cself * Csub)).mul_const
      (torusBesovNorm χ ϱ (β + γ + 1) (torusHeatSemigroup η u))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend1
    (Filter.Eventually.of_forall fun _ ↦ torusBesovNorm_nonneg _ _ _ _) ?_
  filter_upwards [hU] with t htη
  have hηt : 0 ≤ t - η := sub_nonneg.mpr htη.le
  have hηt0 : 0 ≤ t₀ - η := by dsimp only [η]; linarith [ht₀.1]
  have hmem_add : MemTorusBesovHolder χ ϱ (β + γ + 1) (torusHeatSemigroup η u) := by
    simpa [add_assoc] using hmem_η
  rcases le_total t₀ t with hle | hle
  · have hrew : torusHeatSemigroup t u - torusHeatSemigroup t₀ u =
        torusHeatSemigroup (t₀ - η)
          (torusHeatSemigroup (t - t₀) (torusHeatSemigroup η u) - torusHeatSemigroup η u) := by
      rw [torusHeatSemigroup_sub, ← torusHeatSemigroup_add hηt0 (sub_nonneg.mpr hle),
        ← torusHeatSemigroup_add (by linarith) hη.le, ← torusHeatSemigroup_add hηt0 hη.le]
      congr 1 <;> ring_nf
    rw [hrew]
    have h1 := hSub hLP (β + γ + 1) (θ := 1 / 2) (t := t - t₀) (by norm_num) (by norm_num)
      (sub_nonneg.mpr hle) hmem_add
    have heq : β + γ + 1 - 2 * (1 / 2 : ℝ) = β + γ := by ring
    rw [heq] at h1
    have h2 := hSelf hLP (β + γ) hηt0 h1.1
    calc torusBesovNorm χ ϱ (β + γ) _
        ≤ Cself * torusBesovNorm χ ϱ (β + γ) _ := h2.2
      _ ≤ Cself * (Csub * (t - t₀) ^ ((1 : ℝ) / 2) *
            torusBesovNorm χ ϱ (β + γ + 1) (torusHeatSemigroup η u)) :=
          mul_le_mul_of_nonneg_left h1.2 hCself.le
      _ = Cself * Csub * |t - t₀| ^ ((1 : ℝ) / 2) *
            torusBesovNorm χ ϱ (β + γ + 1) (torusHeatSemigroup η u) := by
          rw [abs_of_nonneg (sub_nonneg.mpr hle)]; ring
  · have hrew : torusHeatSemigroup t u - torusHeatSemigroup t₀ u =
        -(torusHeatSemigroup (t - η)
          (torusHeatSemigroup (t₀ - t) (torusHeatSemigroup η u) - torusHeatSemigroup η u)) := by
      rw [torusHeatSemigroup_sub, ← torusHeatSemigroup_add hηt (sub_nonneg.mpr hle),
        ← torusHeatSemigroup_add (by linarith) hη.le, ← torusHeatSemigroup_add hηt hη.le, neg_sub]
      congr 1 <;> ring_nf
    rw [hrew, torusBesovNorm_neg]
    have h1 := hSub hLP (β + γ + 1) (θ := 1 / 2) (t := t₀ - t) (by norm_num) (by norm_num)
      (sub_nonneg.mpr hle) hmem_add
    have heq : β + γ + 1 - 2 * (1 / 2 : ℝ) = β + γ := by ring
    rw [heq] at h1
    have h2 := hSelf hLP (β + γ) hηt h1.1
    calc torusBesovNorm χ ϱ (β + γ) _
        ≤ Cself * torusBesovNorm χ ϱ (β + γ) _ := h2.2
      _ ≤ Cself * (Csub * (t₀ - t) ^ ((1 : ℝ) / 2) *
            torusBesovNorm χ ϱ (β + γ + 1) (torusHeatSemigroup η u)) :=
          mul_le_mul_of_nonneg_left h1.2 hCself.le
      _ = Cself * Csub * |t - t₀| ^ ((1 : ℝ) / 2) *
            torusBesovNorm χ ϱ (β + γ + 1) (torusHeatSemigroup η u) := by
          rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]; ring

/-- Continuity on the closed interval `[0, T]` of `t ↦ e^{tΔ} u` in $\mathcal{C}^\beta$
whenever $u \in c^\beta(\mathbb{T}^2)$. -/
theorem isContOnTorusBesov_heat_Icc_of_little {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {β T : ℝ} (hT : 0 < T)
    {u : TorusDistribution 2} (hu : MemLittleTorusBesovHolder χ ϱ β u) :
    IsContOnTorusBesov χ ϱ β (Set.Icc 0 T) (fun t ↦ torusHeatSemigroup t u) := by
  obtain ⟨Cself, hCself, hSelf⟩ := exists_heat_self_bound_const
  have hIoc := isContOnTorusBesov_heat_Ioc hLP (γ := 0) le_rfl hT hu.1
  rw [add_zero] at hIoc
  refine ⟨fun t ht ↦ (hSelf hLP β ht.1 hu.1).1, fun t₀ ht₀ ↦ ?_⟩
  rcases eq_or_lt_of_le ht₀.1 with rfl | ht0pos
  · dsimp only
    rw [torusHeatSemigroup_zero]
    exact (tendsto_torusHeatSemigroup_sub_zero_of_little hLP hu).mono_left
      (nhdsWithin_mono 0 fun _ h ↦ h.1)
  · have hIoc_nhds : 𝓝[Set.Icc 0 T] t₀ = 𝓝[Set.Ioc 0 T] t₀ := by
      refine nhdsWithin_eq_iff_eventuallyEqSet.mpr ?_
      filter_upwards [isOpen_Ioi.mem_nhds ht0pos] with t ht
      exact ⟨fun h ↦ ⟨ht, h.2⟩, fun h ↦ ⟨h.1.le, h.2⟩⟩
    rw [hIoc_nhds]
    exact hIoc.2 t₀ ⟨ht0pos, ht₀.2⟩

/-- Continuity on `[0, T]` of `t ↦ e^{tΔ} u` in $\mathcal{C}^{\beta'}$ for every $\beta' < \beta$
when $u \in \mathcal{C}^\beta(\mathbb{T}^2)$. -/
theorem isContOnTorusBesov_heat_Icc_of_lt {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {β' β T : ℝ} (hβ : β' < β) (hT : 0 < T)
    {u : TorusDistribution 2} (hu : MemTorusBesovHolder χ ϱ β u) :
    IsContOnTorusBesov χ ϱ β' (Set.Icc 0 T) (fun t ↦ torusHeatSemigroup t u) :=
  isContOnTorusBesov_heat_Icc_of_little hLP hT (hu.memLittleTorusBesovHolder_of_lt hβ)

end HeatSemigroupBounds

end ProbabilityTheory
