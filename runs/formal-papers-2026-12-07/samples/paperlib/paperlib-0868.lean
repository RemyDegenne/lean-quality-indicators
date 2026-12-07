public noncomputable section

open Bundle CovariantDerivative Filter Function InnerProductSpace Manifold Metric Module Set

open scoped Bundle ContDiff EuclideanSpace InnerProductSpace Manifold RealInnerProductSpace TauCeti
  Topology

namespace Manifold

open TauCeti TauCeti.Manifold

universe u

section NegativeEinsteinAndDichotomy

theorem exists_warpedProd_isometry_of_hessian_eq_smul_of_neg_einstein
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [ConnectedSpace M]
    [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} (hn : 2 ≤ n) (hdim : Module.finrank ℝ E = n)
    (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x)
    {k : ℝ} (hk : k < 0)
    (hRic : ∀ (x : M) (u v : TangentSpace I x),
      (leviCivitaConnection I M).ricciTensor x u v =
        ((Module.finrank ℝ E : ℝ) - 1) * k * inner ℝ u v)
    {φ σ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hσ_nc : ∃ x y : M, σ x ≠ σ y)
    (hH : ∀ (x : M) (u v : TangentSpace I x), hessian I φ x u v = σ x * inner ℝ u v) :
    ∃ (N : Type u) (_ : TopologicalSpace N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) N)
      (_ : T2Space N) (_ : ConnectedSpace N) (_ : IsManifold (𝓡 (n - 1)) ∞ N)
      (_ : RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 (n - 1)) y))
      (_ : IsContMDiffRiemannianBundle (𝓡 (n - 1)) ∞ (EuclideanSpace ℝ (Fin (n - 1)))
        (fun y : N ↦ TangentSpace (𝓡 (n - 1)) y))
      (c₁ c₂ : ℝ)
      (g_warp : ContMDiffRiemannianMetric (𝓘(ℝ, ℝ).prod (𝓡 (n - 1))) ∞
        (ℝ × EuclideanSpace ℝ (Fin (n - 1)))
        (fun p : ℝ × N ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 (n - 1))) p)),
      0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 < c₁ + c₂ ∧
      (let f : ℝ → ℝ := fun ρ ↦
         c₁ * Real.exp (Real.sqrt (-k) * ρ) + c₂ * Real.exp (-Real.sqrt (-k) * ρ)
       ∀ p v w, g_warp.inner p v w =
         inner ℝ (tangentSpaceProdEquiv p v).1 (tangentSpaceProdEquiv p w).1 +
           f p.1 ^ 2 * inner ℝ (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p w).2) ∧
      (let _ : RiemannianBundle (fun p : ℝ × N ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 (n - 1))) p) :=
         ⟨g_warp.toRiemannianMetric⟩
       ∃ (_Φ : RiemannianIsometry (𝓘(ℝ, ℝ).prod (𝓡 (n - 1))) I (ℝ × N) M),
         (∀ y : N, IsGeodesicallyCompleteAt (𝓡 (n - 1)) N y) ∧
         ∃ k' : ℝ, k' ≤ 0 ∧ ∀ (y : N) (u v : TangentSpace (𝓡 (n - 1)) y),
           (leviCivitaConnection (𝓡 (n - 1)) N).ricciTensor y u v =
             ((n : ℝ) - 2) * k' * inner ℝ u v) := by
  have hcl : IsClosedConformalFieldWith I σ (mgradient I φ) :=
    (isClosedConformalFieldWith_mgradient_iff hφ).2 hH
  have hσ_sm : ContMDiff I 𝓘(ℝ) ∞ σ :=
    hcl.isConformalKillingFieldWith.contMDiff_conformalFactor (by omega)
  have hσ_hess : ∀ (x : M) (u v : TangentSpace I x), hessian I σ x u v = -k * σ x * inner ℝ u v :=
    hessian_conformalFactor_of_einstein_of_finrank_ge_two (by omega) hRic hφ hH
  set α : ℝ := Real.sqrt (-k)
  have hα : 0 < α := Real.sqrt_pos.mpr (by linarith)
  have hα_sq : α ^ 2 = -k := Real.sq_sqrt (by linarith)
  have hk_eq : k = -(α ^ 2) := by linarith
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨x₀⟩ := (inferInstance : ConnectedSpace M).toNonempty
  set C₁ : ℝ := ‖mgradient I σ x₀‖ ^ 2 - α ^ 2 * σ x₀ ^ 2
  have hcons : ∀ x : M, ‖mgradient I σ x‖ ^ 2 - α ^ 2 * σ x ^ 2 = C₁ := fun x ↦ by
    have h1 := norm_sq_mgradient_add_mul_sq_const_of_hessian_eq_neg_mul hσ_sm hσ_hess x x₀
    rw [hk_eq] at h1; dsimp only [C₁]; linarith
  rcases lt_trichotomy 0 C₁ with hC₁_pos | hC₁_zero | hC₁_neg
  · set B : ℝ := Real.sqrt C₁ / α
    have hB : 0 < B := div_pos (Real.sqrt_pos.mpr hC₁_pos) hα
    have hB_sq : α ^ 2 * B ^ 2 = C₁ := by
      dsimp only [B]
      rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hα.ne'), Real.sq_sqrt hC₁_pos.le]
    let ρ : M → ℝ := fun x ↦ α⁻¹ * Real.log (σ x / B + Real.sqrt ((σ x / B) ^ 2 + 1))
    have harg_pos : ∀ x : M, 0 < σ x / B + Real.sqrt ((σ x / B) ^ 2 + 1) := fun x ↦ by
      have hsq : |σ x / B| < Real.sqrt ((σ x / B) ^ 2 + 1) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
      linarith [neg_abs_le (σ x / B)]
    have hρ_sm : ContMDiff I 𝓘(ℝ) ∞ ρ := by
      have hdiv := hσ_sm.div_const B
      have hsqrt : ContMDiff I 𝓘(ℝ) ∞ (fun x : M ↦ Real.sqrt ((σ x / B) ^ 2 + 1)) := fun x ↦
        (Real.contDiffAt_sqrt (by positivity : (σ x / B) ^ 2 + 1 ≠ 0)).contMDiffAt.comp x
          (((hdiv.pow 2).add contMDiff_const).contMDiffAt)
      exact contMDiff_const.mul fun x ↦
        (Real.contDiffAt_log.mpr (harg_pos x).ne').contMDiffAt.comp x
          ((hdiv.add hsqrt).contMDiffAt)
    have hsinh_ρ : ∀ x : M, B * Real.sinh (α * ρ x) = σ x := fun x ↦ by
      have hexp : Real.exp (α * ρ x) = σ x / B + Real.sqrt ((σ x / B) ^ 2 + 1) := by
        rw [show α * ρ x = Real.log (σ x / B + Real.sqrt ((σ x / B) ^ 2 + 1)) by
          dsimp only [ρ]; rw [← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul],
          Real.exp_log (harg_pos x)]
      have hexp_neg : Real.exp (-(α * ρ x)) = -σ x / B + Real.sqrt ((σ x / B) ^ 2 + 1) := by
        rw [Real.exp_neg, hexp]
        have hprod : (σ x / B + Real.sqrt ((σ x / B) ^ 2 + 1)) *
            (-σ x / B + Real.sqrt ((σ x / B) ^ 2 + 1)) = 1 := by
          have hsq : Real.sqrt ((σ x / B) ^ 2 + 1) ^ 2 = (σ x / B) ^ 2 + 1 :=
            Real.sq_sqrt (by positivity)
          rw [neg_div]; linear_combination hsq
        exact inv_eq_of_mul_eq_one_right hprod
      rw [Real.sinh_eq, hexp, hexp_neg]; have hB_ne : B ≠ 0 := hB.ne'; field_simp [hB_ne]; ring
    have hcosh_ρ : ∀ x : M, B * α * Real.cosh (α * ρ x) = ‖mgradient I σ x‖ := fun x ↦ by
      have h1 : (B * α * Real.cosh (α * ρ x)) ^ 2 = ‖mgradient I σ x‖ ^ 2 := by
        have hch : Real.cosh (α * ρ x) ^ 2 = Real.sinh (α * ρ x) ^ 2 + 1 := by
          linarith [Real.cosh_sq_sub_sinh_sq (α * ρ x)]
        calc (B * α * Real.cosh (α * ρ x)) ^ 2
            = α ^ 2 * (B * Real.sinh (α * ρ x)) ^ 2 + α ^ 2 * B ^ 2 := by
                rw [mul_pow, mul_pow, hch]; ring
          _ = α ^ 2 * σ x ^ 2 + C₁ := by rw [hsinh_ρ x, hB_sq]
          _ = ‖mgradient I σ x‖ ^ 2 := by linarith [hcons x]
      nlinarith [mul_nonneg (mul_nonneg hB.le hα.le) (Real.cosh_pos (α * ρ x)).le,
        norm_nonneg (mgradient I σ x)]
    have hgrad_ρ : ∀ x : M, mgradient I σ x = (B * α * Real.cosh (α * ρ x)) • mgradient I ρ x :=
      fun x ↦ by
        apply ext_inner_right ℝ; intro w
        have hd := (hasDerivAt_sinh_mul α (ρ x)).const_mul B
        have hcomp := mvfderiv_comp_apply_of_differentiableAt (I := I)
          (φ := fun r : ℝ ↦ B * Real.sinh (α * r)) (g := ρ)
          hd.differentiableAt ((hρ_sm.mdifferentiable (by simp)) x) w
        rw [inner_mgradient, real_inner_smul_left, inner_mgradient]
        have hmv_σ : mvfderiv I σ x w =
            mvfderiv I ((fun r : ℝ ↦ B * Real.sinh (α * r)) ∘ ρ) x w := by
          rw [show σ = fun y : M ↦ B * Real.sinh (α * ρ y) from funext fun y ↦ (hsinh_ρ y).symm]
          rfl
        rw [hmv_σ, hcomp, hd.hasFDerivAt.fderiv]
        simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
        ring
    have hρ_norm : ∀ x : M, ‖mgradient I ρ x‖ = 1 := fun x ↦ by
      have hpos : 0 < B * α * Real.cosh (α * ρ x) := mul_pos (mul_pos hB hα) (Real.cosh_pos _)
      have h1 := congrArg norm (hgrad_ρ x)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, ← hcosh_ρ x] at h1
      exact mul_left_cancel₀ hpos.ne' (h1.symm.trans (mul_one _).symm)
    let f : ℝ → ℝ := fun r ↦ (1 / 2) * Real.exp (α * r) + (1 / 2) * Real.exp (-α * r)
    have hf_cosh : ∀ r : ℝ, f r = Real.cosh (α * r) := fun r ↦ by
      dsimp only [f]; rw [Real.cosh_eq]; ring_nf
    have hf_sm : ContDiff ℝ ∞ f :=
      (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).add
        (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)))
    have hf_der : ∀ r : ℝ, deriv f r = α * Real.sinh (α * r) := fun r ↦ by
      rw [show f = fun u : ℝ ↦ Real.cosh (α * u) from funext hf_cosh,
        (hasDerivAt_cosh_mul α r).deriv]
    have hf_d2 : deriv (deriv f) 0 = α ^ 2 := by
      rw [funext hf_der, ((hasDerivAt_sinh_mul α 0).const_mul α).deriv]; simp [Real.cosh_zero]; ring
    have hκ_sm : ContMDiff I 𝓘(ℝ) ∞ (fun y : M ↦ B * α * Real.cosh (α * ρ y)) :=
      contMDiff_const.mul ((contMDiff_iff_contDiff.mpr
        (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id))).comp hρ_sm)
    exact exists_neg_einstein_warpedProd_of_unit_gradient hdim hcomp hk_eq hRic hρ_sm hρ_norm
      (by norm_num) (by norm_num) (by norm_num) (fun _ ↦ rfl) hf_sm
      (fun r ↦ by positivity)
      (by simp only [mul_zero, Real.exp_zero, mul_one]; norm_num) hf_d2
      (by
        change deriv f 0 ^ 2 ≤ α ^ 2
        rw [hf_der 0, mul_zero, Real.sinh_zero, mul_zero, sq, zero_mul]
        exact sq_nonneg α)
      fun x v ↦ by
        change (leviCivitaConnection I M) (mgradient I ρ) x v =
          (deriv f (ρ x) / f (ρ x)) • (v - inner ℝ v (mgradient I ρ x) • mgradient I ρ x)
        rw [hf_der, hf_cosh]
        have hch : Real.cosh (α * ρ x) ≠ 0 := (Real.cosh_pos _).ne'
        exact leviCivitaConnection_unit_gradient_of_hessian_eq_sq_mul
          (s := σ) (κ_fn := fun y ↦ B * α * Real.cosh (α * ρ y)) (α := α)
          (c_κ := α * Real.sinh (α * ρ x) / Real.cosh (α * ρ x))
          hρ_sm hκ_sm (fun y ↦ mul_pos (mul_pos hB hα) (Real.cosh_pos _))
          hgrad_ρ (fun y u w ↦ by rw [hσ_hess y u w, hk_eq]; ring) (fun y w ↦ by
            have hd := (hasDerivAt_cosh_mul α (ρ y)).const_mul (B * α)
            have hcomp := mvfderiv_comp_apply_of_differentiableAt (I := I)
              (φ := fun r : ℝ ↦ B * α * Real.cosh (α * r)) (g := ρ)
              hd.differentiableAt ((hρ_sm.mdifferentiable (by simp)) y) w
            change mvfderiv I ((fun r : ℝ ↦ B * α * Real.cosh (α * r)) ∘ ρ) y w = _
            rw [hcomp, hd.hasFDerivAt.fderiv]
            simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
              ← inner_mgradient_right (I := I) (f := ρ) w, ← hsinh_ρ y]
            ring) x v (by
              rw [← hsinh_ρ x]; field_simp [hch])
  · have hnorm_sq : ∀ x : M, ‖mgradient I σ x‖ ^ 2 = α ^ 2 * σ x ^ 2 := fun x ↦ by
      linarith [hcons x]
    have hσ_ne_zero : ∀ x : M, σ x ≠ 0 := fun x hx ↦ by
      have hclopen : IsClopen {z : M | σ z = 0} := by
        refine ⟨isClosed_singleton.preimage hσ_sm.continuous, isOpen_iff_mem_nhds.2 fun z hz ↦ ?_⟩
        change σ z = 0 at hz
        have hz_grad : mgradient I σ z = 0 :=
          norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [hnorm_sq z, hz]; ring))
        let f_exp := riemannianExp I M z
        have hf_exp_sm : ContMDiff 𝓘(ℝ, TangentSpace I z) I ∞ f_exp :=
          contMDiffOn_univ.1 ((expDomain_eq_univ_iff.2 (hcomp z)) ▸
            contMDiffOn_riemannianExp (I := I) z)
        have hloc := isLocalDiffeomorphAt_of_injective_mfderiv hf_exp_sm.contMDiffOn isOpen_univ
          (mem_univ (0 : TangentSpace I z)) BoundarylessManifold.isInteriorPoint (by simp)
          (by rw [(hasMFDerivAt_riemannianExp_zero (I := I) z).mfderiv]
              exact (ContinuousLinearEquiv.refl ℝ (TangentSpace I z)).injective)
          (by simp [TauCeti.finrank_tangentSpace])
        have hsrc : hloc.localInverse.source ∈ 𝓝 z := by
          simpa [f_exp, riemannianExp_zero] using
            hloc.localInverse.open_source.mem_nhds hloc.localInverse_mem_source
        filter_upwards [hsrc] with y hy
        rw [← hloc.localInverse_right_inv hy]
        dsimp only [f_exp]
        rw [riemannianExp_def,
          comp_maximalGeodesic_eq_of_hessian_eq_sq_mul hcomp hσ_sm hα
            (fun w u v ↦ by rw [hσ_hess w u v, hk_eq]; ring) z (hloc.localInverse y) 1]
        split_ifs <;> simp [hz, hz_grad]
      have huniv := hclopen.eq_univ ⟨x, hx⟩
      obtain ⟨y₁, y₂, hy12⟩ := hσ_nc
      have hy1 : σ y₁ = 0 := by change y₁ ∈ {z : M | σ z = 0}; rw [huniv]; trivial
      have hy2 : σ y₂ = 0 := by change y₂ ∈ {z : M | σ z = 0}; rw [huniv]; trivial
      exact hy12 (hy1.trans hy2.symm)
    have hσ_sign : (∀ x : M, 0 < σ x) ∨ (∀ x : M, σ x < 0) := by
      rcases lt_trichotomy 0 (σ x₀) with hpos | h0 | hneg
      · left; intro x; by_contra hle; push Not at hle
        have h0_mem : (0 : ℝ) ∈ σ '' univ :=
          (isConnected_univ.image σ hσ_sm.continuous.continuousOn).Icc_subset
            (mem_image_of_mem σ (mem_univ x)) (mem_image_of_mem σ (mem_univ x₀)) ⟨hle, hpos.le⟩
        obtain ⟨z, -, hz⟩ := h0_mem
        exact hσ_ne_zero z hz
      · exact absurd h0.symm (hσ_ne_zero x₀)
      · right; intro x; by_contra hge; push Not at hge
        have h0_mem : (0 : ℝ) ∈ σ '' univ :=
          (isConnected_univ.image σ hσ_sm.continuous.continuousOn).Icc_subset
            (mem_image_of_mem σ (mem_univ x₀)) (mem_image_of_mem σ (mem_univ x)) ⟨hneg.le, hge⟩
        obtain ⟨z, -, hz⟩ := h0_mem
        exact hσ_ne_zero z hz
    obtain ⟨s, hs_sm, hs_pos, hs_norm, hs_hess⟩ :
        ∃ s : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ s ∧ (∀ x : M, 0 < s x) ∧
          (∀ x : M, ‖mgradient I s x‖ ^ 2 = α ^ 2 * s x ^ 2) ∧
          (∀ (x : M) (u v : TangentSpace I x), hessian I s x u v = α ^ 2 * s x * inner ℝ u v) := by
      rcases hσ_sign with hpos | hneg
      · exact ⟨σ, hσ_sm, hpos, hnorm_sq, fun x u v ↦ by rw [hσ_hess x u v, hk_eq]; ring⟩
      · exact ⟨-σ, hσ_sm.neg, fun x ↦ neg_pos.mpr (hneg x), fun x ↦ by
          simp [mgradient_neg, hnorm_sq x],
          fun x u v ↦ by
            rw [show (-σ : M → ℝ) = (-1 : ℝ) • σ from funext fun _ ↦ by simp,
              hessian_smul I (-1) (hσ_sm.of_le (by simp)), hσ_hess x u v, hk_eq]
            simp⟩
    let ρ : M → ℝ := fun x ↦ α⁻¹ * Real.log (s x)
    have hρ_sm : ContMDiff I 𝓘(ℝ) ∞ ρ :=
      contMDiff_const.mul fun x ↦
        (Real.contDiffAt_log.mpr (hs_pos x).ne').contMDiffAt.comp x hs_sm.contMDiffAt
    have hs_exp : ∀ x : M, s x = Real.exp (α * ρ x) := fun x ↦ by
      dsimp only [ρ]; rw [← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul, Real.exp_log (hs_pos x)]
    have hgrad_s : ∀ x : M, mgradient I s x = (α * s x) • mgradient I ρ x := fun x ↦ by
      apply ext_inner_right ℝ; intro w
      have hd := hasDerivAt_exp_mul α (ρ x)
      have hcomp := mvfderiv_comp_apply_of_differentiableAt (I := I)
        (φ := fun r : ℝ ↦ Real.exp (α * r)) (g := ρ)
        hd.differentiableAt ((hρ_sm.mdifferentiable (by simp)) x) w
      rw [inner_mgradient, real_inner_smul_left, inner_mgradient]
      have hmv_s : mvfderiv I s x w =
          mvfderiv I ((fun r : ℝ ↦ Real.exp (α * r)) ∘ ρ) x w := by
        rw [show s = fun y : M ↦ Real.exp (α * ρ y) from funext hs_exp]
        rfl
      rw [hmv_s, hcomp, hd.hasFDerivAt.fderiv]
      simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, ← hs_exp x]
      ring
    have hρ_norm : ∀ x : M, ‖mgradient I ρ x‖ = 1 := fun x ↦ by
      have hpos : 0 < α * s x := mul_pos hα (hs_pos x)
      have h1 : (α * s x * ‖mgradient I ρ x‖) ^ 2 = (α * s x * 1) ^ 2 := by
        have h2 := congrArg (fun u ↦ ‖u‖ ^ 2) (hgrad_s x)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, hs_norm x] at h2; linarith
      have h2 : α * s x * ‖mgradient I ρ x‖ = α * s x * 1 :=
        (sq_eq_sq₀ (mul_nonneg hpos.le (norm_nonneg _)) (mul_nonneg hpos.le zero_le_one)).mp h1
      exact mul_left_cancel₀ hpos.ne' h2
    let f : ℝ → ℝ := fun r ↦ Real.exp (α * r)
    have hf_sm : ContDiff ℝ ∞ f := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
    have hf_der : ∀ r : ℝ, deriv f r = α * f r := fun r ↦ (hasDerivAt_exp_mul α r).deriv
    have hf_d2 : deriv (deriv f) 0 = α ^ 2 := by
      rw [funext hf_der, ((hf_sm.differentiable (by simp) 0).hasDerivAt.const_mul α).deriv,
        hf_der 0]; simp [f]; ring
    exact exists_neg_einstein_warpedProd_of_unit_gradient hdim hcomp hk_eq hRic hρ_sm hρ_norm
      zero_le_one (le_refl 0) (by norm_num) (fun r ↦ by simp [f]) hf_sm (fun _ ↦ Real.exp_pos _)
      (by simp [f]) hf_d2 (by simp [hf_der 0, f]) fun x v ↦ by
        rw [hf_der, mul_div_cancel_right₀ α (Real.exp_pos _).ne']
        exact leviCivitaConnection_unit_gradient_of_hessian_eq_sq_mul
          (s := s) (κ_fn := fun y ↦ α * s y) (α := α) (c_κ := α)
          hρ_sm (contMDiff_const.mul hs_sm) (fun y ↦ mul_pos hα (hs_pos y))
          hgrad_s hs_hess (fun y w ↦ by
            have hcm := congrArg (fun L ↦ L w)
              (mvfderiv_const_smul (c := α) ((hs_sm.mdifferentiable (by simp)) y))
            change mvfderiv I (fun z : M ↦ α • s z) y w = _
            rw [hcm, smul_apply, smul_eq_mul, ← inner_mgradient_right (I := I) (f := s) w,
              hgrad_s y, real_inner_smul_right]; ring) x v (by ring)
  · set B : ℝ := Real.sqrt (-C₁) / α
    have hB : 0 < B := div_pos (Real.sqrt_pos.mpr (by linarith)) hα
    have hB_sq : α ^ 2 * B ^ 2 = -C₁ := by
      dsimp only [B]
      rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hα.ne'), Real.sq_sqrt (by linarith)]
    have hσ_ge_sq : ∀ x : M, B ^ 2 ≤ σ x ^ 2 := fun x ↦ by
      have h1 : 0 ≤ ‖mgradient I σ x‖ ^ 2 := sq_nonneg _; have h2 := hcons x
      nlinarith [sq_pos_of_pos hα]
    have hσ_sign : (∀ x : M, B ≤ σ x) ∨ (∀ x : M, σ x ≤ -B) := by
      rcases le_total 0 (σ x₀) with h0 | h0
      · have hB0 : B ≤ σ x₀ := by nlinarith [hσ_ge_sq x₀, hB]
        left; intro x; by_contra hlt; push Not at hlt
        have hx_le : σ x ≤ -B := by nlinarith [hσ_ge_sq x, hB]
        have h0_mem : (0 : ℝ) ∈ σ '' univ :=
          (isConnected_univ.image σ hσ_sm.continuous.continuousOn).Icc_subset
            (mem_image_of_mem σ (mem_univ x)) (mem_image_of_mem σ (mem_univ x₀))
            ⟨by linarith, by linarith⟩
        obtain ⟨z, -, hz⟩ := h0_mem
        have hzb := hσ_ge_sq z; rw [hz] at hzb; nlinarith [sq_pos_of_pos hB]
      · have hB0 : σ x₀ ≤ -B := by nlinarith [hσ_ge_sq x₀, hB]
        right; intro x; by_contra hgt; push Not at hgt
        have hx_ge : B ≤ σ x := by nlinarith [hσ_ge_sq x, hB]
        have h0_mem : (0 : ℝ) ∈ σ '' univ :=
          (isConnected_univ.image σ hσ_sm.continuous.continuousOn).Icc_subset
            (mem_image_of_mem σ (mem_univ x₀)) (mem_image_of_mem σ (mem_univ x))
            ⟨by linarith, by linarith⟩
        obtain ⟨z, -, hz⟩ := h0_mem
        have hzb := hσ_ge_sq z; rw [hz] at hzb; nlinarith [sq_pos_of_pos hB]
    obtain ⟨s, hs_sm, hs_ge, hs_norm, hs_hess⟩ :
        ∃ s : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ s ∧ (∀ x : M, B ≤ s x) ∧
          (∀ x : M, ‖mgradient I s x‖ ^ 2 = α ^ 2 * (s x ^ 2 - B ^ 2)) ∧
          (∀ (x : M) (u v : TangentSpace I x), hessian I s x u v = α ^ 2 * s x * inner ℝ u v) := by
      rcases hσ_sign with hpos | hneg
      · exact ⟨σ, hσ_sm, hpos, fun x ↦ by linarith [hcons x],
          fun x u v ↦ by rw [hσ_hess x u v, hk_eq]; ring⟩
      · exact ⟨-σ, hσ_sm.neg, fun x ↦ by dsimp only [Pi.neg_apply]; linarith [hneg x],
          fun x ↦ by simp [mgradient_neg]; linarith [hcons x],
          fun x u v ↦ by
            rw [show (-σ : M → ℝ) = (-1 : ℝ) • σ from funext fun _ ↦ by simp,
              hessian_smul I (-1) (hσ_sm.of_le (by simp)), hσ_hess x u v, hk_eq]
            simp⟩
    obtain ⟨N, _, _, hT2N, hConnN, hManN, _, _, g_warp, hg_warp_inner, Φ, hcomp_N, hRicN⟩ :=
      exists_hyperbolic_warpedProd_of_min_point hdim hcomp hs_sm hα hB hs_hess hs_norm hs_ge
    exact ⟨N, inferInstance, inferInstance, hT2N, hConnN, hManN, inferInstance, inferInstance,
      1, 0, g_warp, zero_le_one, le_refl 0, by norm_num,
      fun p v w ↦ by simpa using hg_warp_inner p v w,
      Φ, hcomp_N, 0, le_refl 0, fun y u v ↦ by simp [hRicN y u v]⟩

end NegativeEinsteinAndDichotomy
end Manifold
end
