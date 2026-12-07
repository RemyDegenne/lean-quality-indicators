open scoped BigOperators ENNReal InnerProductSpace Topology

open MeasureTheory Filter OperatorSemigroup TauCeti.Semigroups

namespace Papers.arxiv_0906_3303

@[expose] public section

section Theorem33AndLemma31

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

theorem hasUniformEigenvectorExpansion_zero_of_isRieszBasis
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    {lam : ℕ → ℂ} {φ : ℕ → X} {ψ : ℕ → (S.complexAdjointGenerator hS).domain}
    (hψ : ∀ j : ℕ, S.complexAdjointGenerator hS (ψ j) = star (lam j) • (ψ j : X))
    (hbio : ∀ j k : ℕ, ⟪(ψ j : X), φ k⟫_ℂ = if j = k then 1 else 0)
    {A B : ℝ} (hφ_rb : InnerProductSpace.IsRieszBasis ℂ φ A B) :
    HasUniformEigenvectorExpansion S 0 lam φ := by
  have hf := hφ_rb.isHilbertFrame
  have hrs := (InnerProductSpace.isRieszBasis_iff.mp hφ_rb).1
  have hdual_bessel := hf.isHilbertFrame_dualFamily.isBesselFamily
  have hψ_eq : (fun j : ℕ ↦ (ψ j : X)) = hf.dualFamily :=
    hφ_rb.eq_dualFamily_of_biorthogonal hbio
  have hA_pos : 0 < A := (InnerProductSpace.isHilbertFrame_iff.mp hf).1
  have hAB : A ≤ B := (InnerProductSpace.isHilbertFrame_iff.mp hf).2.1
  have hB_nn : 0 ≤ B := hA_pos.le.trans hAB
  let P : ℕ → X → X := fun N x ↦ ∑ j ∈ Finset.range N, ⟪hf.dualFamily j, x⟫_ℂ • φ j
  have hP_sub : ∀ (N : ℕ) (x y : X),
      ‖P N x - P N y‖ ≤ √(B * A⁻¹) * ‖x - y‖ := fun N x y ↦ by
    have hdiff : P N x - P N y = ∑ j ∈ Finset.range N, ⟪hf.dualFamily j, x - y⟫_ℂ • φ j := by
      dsimp [P]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_sub_right, sub_smul]
    have hsq1 :
        ‖P N x - P N y‖ ^ 2 ≤
          B * ∑ j ∈ Finset.range N, ‖⟪hf.dualFamily j, x - y⟫_ℂ‖ ^ 2 := by
      rw [hdiff]
      exact hrs.norm_sum_sq_le (Finset.range N) (fun j ↦ ⟪hf.dualFamily j, x - y⟫_ℂ)
    have hsq2 :
        ∑ j ∈ Finset.range N, ‖⟪hf.dualFamily j, x - y⟫_ℂ‖ ^ 2 ≤ A⁻¹ * ‖x - y‖ ^ 2 :=
      ((hdual_bessel.summable (x - y)).sum_le_tsum (Finset.range N)
        fun j _ ↦ sq_nonneg _).trans (hdual_bessel.tsum_le (x - y))
    have hsq : ‖P N x - P N y‖ ^ 2 ≤ (√(B * A⁻¹) * ‖x - y‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hB_nn (inv_nonneg.mpr hA_pos.le)), mul_assoc]
      exact hsq1.trans (mul_le_mul_of_nonneg_left hsq2 hB_nn)
    exact nonneg_le_nonneg_of_sq_le_sq
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (by simpa only [sq] using hsq)
  have hP_pt : ∀ x : X, Tendsto (fun N : ℕ ↦ P N x) atTop (𝓝 x) := fun x ↦
    (hf.hasSum_dualFamily_inner x).tendsto_sum_nat
  refine hasUniformEigenvectorExpansion_iff.mpr
    ⟨le_rfl, fun z₀ ↦ ⟨fun j ↦ ⟪(ψ j : X), z₀⟫_ℂ, fun T₁ T₂ hT₁ hT₁₂ ↦ ?_⟩⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let L : ℝ := √(B * A⁻¹) + 1
  have hL_pos : 0 < L := by positivity
  let r : ℝ := ε / (3 * L)
  have hr_pos : 0 < r := div_pos hε (by positivity)
  let K : Set X := (fun t : ℝ ↦ S.realOperator t z₀) '' Set.Icc T₁ T₂
  have hK : IsCompact K := isCompact_Icc.image (S.continuous_realOperator_apply z₀)
  obtain ⟨F, hF_sub, hF_cov⟩ :=
    hK.elim_nhds_subcover (fun x ↦ Metric.ball x r) fun x _ ↦ Metric.ball_mem_nhds x hr_pos
  have hev : ∀ᶠ N : ℕ in atTop, ∀ y ∈ F, dist (P N y) y < ε / 3 :=
    (Filter.eventually_all_finset F).mpr fun y _ ↦
      eventually_atTop.mpr ((Metric.tendsto_atTop.mp (hP_pt y)) (ε / 3) (by positivity))
  refine hev.mono fun N hN t ht ↦ ?_
  have ht_nn : 0 ≤ t := hT₁.le.trans ht.1
  have hsum_eq :
      (∑ j ∈ Finset.range N, (⟪(ψ j : X), z₀⟫_ℂ * Complex.exp (lam j * (t : ℂ))) • φ j) =
        P N (S.realOperator t z₀) := by
    dsimp [P]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_eq : hf.dualFamily j = (ψ j : X) := (congr_fun hψ_eq j).symm
    have hsem := S.inner_apply_eq_exp_mul_of_adjoint_eigenvector hS (hψ j) t.toNNReal z₀
    rw [← S.realOperator_def, Real.coe_toNNReal t ht_nn] at hsem
    rw [hj_eq, hsem, mul_comm]
  rw [hsum_eq]
  have hx_mem : S.realOperator t z₀ ∈ K := ⟨t, ht, rfl⟩
  obtain ⟨y, hyF, hxy⟩ := Set.mem_iUnion₂.mp (hF_cov hx_mem)
  have hxy_norm : ‖S.realOperator t z₀ - y‖ < r := by
    simpa [Metric.mem_ball, dist_eq_norm] using hxy
  have htri :
      dist (S.realOperator t z₀) (P N (S.realOperator t z₀)) ≤
        ‖S.realOperator t z₀ - y‖ + dist (P N y) y + ‖P N y - P N (S.realOperator t z₀)‖ := by
    rw [dist_eq_norm, dist_eq_norm]
    have hsplit :
        S.realOperator t z₀ - P N (S.realOperator t z₀) =
          (S.realOperator t z₀ - y) + (y - P N y) + (P N y - P N (S.realOperator t z₀)) := by
      abel
    rw [hsplit, norm_sub_rev (P N y) y]
    linarith [norm_add_le ((S.realOperator t z₀ - y) + (y - P N y))
      (P N y - P N (S.realOperator t z₀)),
      norm_add_le (S.realOperator t z₀ - y) (y - P N y)]
  have hP_lip : ‖P N y - P N (S.realOperator t z₀)‖ ≤ √(B * A⁻¹) * ‖S.realOperator t z₀ - y‖ := by
    rw [norm_sub_rev (S.realOperator t z₀) y]
    exact hP_sub N y (S.realOperator t z₀)
  have hcalc :
      ‖S.realOperator t z₀ - y‖ + dist (P N y) y + ‖P N y - P N (S.realOperator t z₀)‖ < ε := by
    have h1 : ‖S.realOperator t z₀ - y‖ + ‖P N y - P N (S.realOperator t z₀)‖ ≤
        L * ‖S.realOperator t z₀ - y‖ := by
      dsimp [L]
      linarith [hP_lip]
    have h2 : L * ‖S.realOperator t z₀ - y‖ < ε / 3 := by
      have hLr : L * r = ε / 3 := by
        dsimp [r]
        field_simp [hL_pos.ne']
      linarith [mul_lt_mul_of_pos_left hxy_norm hL_pos]
    linarith [hN y hyF]
  exact htri.trans_lt hcalc

end Theorem33AndLemma31
end
end Papers.arxiv_0906_3303
