public section

namespace PaperLib.GeometricFlow

open Filter Function InnerProductSpace Matrix Metric Set TauCeti Topology TranslatingSoliton

open scoped ContDiff Gradient Matrix RealInnerProductSpace

theorem two_mul_graphSecondFFNormSq_mul_parabolicOp_le_at_grad_zero {n : ℕ}
    {w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {t₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hw : ContDiffAt ℝ 4 (Function.uncurry w) (t₀, x₀))
    (hpde : ∀ᶠ y in 𝓝 x₀,
      deriv (fun s ↦ w s y) t₀ = graphAreaElement (w t₀) y * graphMeanCurvature (w t₀) y)
    (hgrad0 : ∇ (w t₀) x₀ = 0) :
    2 * graphSecondFFNormSq (w t₀) x₀ *
        graphicalParabolicOp w (fun s y ↦ graphSecondFFNormSq (w s) y) t₀ x₀ +
      invMetricGradNormSq (∇ (w t₀) x₀) (∇ (graphSecondFFNormSq (w t₀)) x₀) ≤
      4 * graphSecondFFNormSq (w t₀) x₀ ^ 3 := by
  have hwt4 : ContDiffAt ℝ 4 (w t₀) x₀ := contDiffAt_time_slice' hw
  have hwt3 : ContDiffAt ℝ 3 (w t₀) x₀ := hwt4.of_le (by norm_num)
  have hwt2 : ContDiffAt ℝ 2 (w t₀) x₀ := hwt4.of_le (by norm_num)
  let H : Fin n → Fin n → ℝ := fun a b ↦ graphHessianMatrix (w t₀) x₀ a b
  let D3 : Fin n → Fin n → Fin n → ℝ := fun a b c ↦
    fderiv ℝ (fun y ↦ graphHessianMatrix (w t₀) y a b) x₀ (EuclideanSpace.single c 1)
  let D4 : Fin n → Fin n → Fin n → Fin n → ℝ := fun a b c d ↦
    graphHessianMatrix (fun y ↦ graphHessianMatrix (w t₀) y a b) x₀ c d
  have hH_sym : ∀ a b, H a b = H b a := fun a b ↦ graphHessianMatrix_symm_apply hwt2 a b
  have hD3_sym : ∀ a b c, D3 a b c = D3 b a c := fun a b c ↦ by
    have hev : (fun y ↦ graphHessianMatrix (w t₀) y a b) =ᶠ[𝓝 x₀]
        fun y ↦ graphHessianMatrix (w t₀) y b a := by
      filter_upwards [hwt2.eventually (by simp)] with y hy
      exact graphHessianMatrix_symm_apply hy a b
    exact congrArg
      (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L (EuclideanSpace.single c 1))
      hev.fderiv_eq
  have hA2 : graphSecondFFNormSq (w t₀) x₀ = ∑ a : Fin n, ∑ b : Fin n, H a b ^ 2 :=
    graphSecondFFNormSq_at_grad_zero hwt2 hgrad0
  have hG0 (i j : Fin n) :
      invGraphMetricMatrix (∇ (w t₀) x₀) i j = if i = j then 1 else 0 := by
    rw [invGraphMetricMatrix_apply, hgrad0]; simp
  -- Step 1: Time derivative of `H_{ab}` at `(t₀, x₀)`.
  have hdt_H (a b : Fin n) : HasDerivAt (fun s ↦ graphHessianMatrix (w s) x₀ a b)
      ((∑ i : Fin n, D4 a b i i) -
        2 * ∑ i : Fin n, ∑ j : Fin n, H a i * H i j * H j b) t₀ := by
    have h1 := hasDerivAt_hessian_eq_hessian_deriv (hw.of_le (by norm_num)) a b
    have hev_pde : (fun y ↦ deriv (fun s ↦ w s y) t₀) =ᶠ[𝓝 x₀]
        fun y ↦ ∑ i : Fin n, ∑ j : Fin n,
          invGraphMetricMatrix (∇ (w t₀) y) i j * graphHessianMatrix (w t₀) y i j := by
      filter_upwards [hpde, hwt3.eventually (by simp)] with y hy hy3
      have hy2 : ContDiffAt ℝ 2 (w t₀) y := hy3.of_le (by norm_num)
      rw [hy, graphMeanCurvature_eq_sum hy2,
        mul_inv_cancel_left₀ (graphAreaElement_ne_zero (w t₀) y)]
      simp only [graphHessianMatrix_apply]
    have hrhs : graphHessianMatrix (fun y ↦ deriv (fun s ↦ w s y) t₀) x₀ a b =
        (∑ i : Fin n, D4 a b i i) -
          2 * ∑ i : Fin n, ∑ j : Fin n, H a i * H i j * H j b := by
      have hheq : graphHessianMatrix (fun y ↦ deriv (fun s ↦ w s y) t₀) x₀ a b =
          graphHessianMatrix (fun y ↦ ∑ i : Fin n, ∑ j : Fin n,
            invGraphMetricMatrix (∇ (w t₀) y) i j *
              graphHessianMatrix (w t₀) y i j) x₀ a b := by
        rw [graphHessianMatrix_apply, graphHessianMatrix_apply,
          (Filter.EventuallyEq.fderiv hev_pde).fderiv_eq]
      rw [hheq]
      have hG_cd (i j : Fin n) :
          ContDiffAt ℝ 2 (fun y ↦ invGraphMetricMatrix (∇ (w t₀) y) i j) x₀ :=
        contDiffAt_invGraphMetricMatrix_entry (k := 2) (by simpa using hwt3) i j
      have hH_cd (i j : Fin n) :
          ContDiffAt ℝ 2 (fun y ↦ graphHessianMatrix (w t₀) y i j) x₀ :=
        contDiffAt_graphHessianMatrix_entry (k := 2) (by simpa using hwt4) i j
      rw [graphHessianMatrix_sum Finset.univ
        (fun i _ ↦ ContDiffAt.sum fun j _ ↦ (hG_cd i j).mul (hH_cd i j)) a b]
      have hinner (i : Fin n) :
          graphHessianMatrix (fun y ↦ ∑ j : Fin n,
            invGraphMetricMatrix (∇ (w t₀) y) i j *
              graphHessianMatrix (w t₀) y i j) x₀ a b =
          D4 a b i i - ∑ j : Fin n, (H a i * H b j + H b i * H a j) * H i j := by
        rw [graphHessianMatrix_sum Finset.univ (fun j _ ↦ (hG_cd i j).mul (hH_cd i j)) a b]
        have hterm (j : Fin n) :
            graphHessianMatrix (fun y ↦
              invGraphMetricMatrix (∇ (w t₀) y) i j *
                graphHessianMatrix (w t₀) y i j) x₀ a b =
            (if i = j then D4 i i a b else 0) - (H a i * H b j + H b i * H a j) * H i j := by
          rw [graphHessianMatrix_mul (hG_cd i j) (hH_cd i j) a b,
            (invGraphMetric_derivs_at_grad_zero hwt3 hgrad0 i j).1,
            (invGraphMetric_derivs_at_grad_zero hwt3 hgrad0 i j).2 a b, hG0 i j]
          split_ifs with hij
          · subst hij; simp [H, D4]; ring
          · simp [H]; ring
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        dsimp only [D4]
        rw [graphHessianMatrix_fourth_symm hwt4 i a b]
      simp_rw [hinner, Finset.sum_sub_distrib]
      congr 1
      have hsplit : (∑ i : Fin n, ∑ j : Fin n, (H a i * H b j + H b i * H a j) * H i j) =
          (∑ i : Fin n, ∑ j : Fin n, H a i * H i j * H j b) +
          (∑ i : Fin n, ∑ j : Fin n, H a j * H j i * H i b) := by
        simp_rw [add_mul, Finset.sum_add_distrib]
        congr 1
        · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [hH_sym b j]; ring
        · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [hH_sym b i, hH_sym i j]; ring
      rw [hsplit]
      have hswap : (∑ i : Fin n, ∑ j : Fin n, H a j * H j i * H i b) =
          ∑ i : Fin n, ∑ j : Fin n, H a i * H i j * H j b := Finset.sum_comm
      rw [hswap]; ring
    rwa [hrhs] at h1
  -- Step 2: Time derivative of `|A_w|²` at `(t₀, x₀)`.
  have hdt_gk (k : Fin n) : DifferentiableAt ℝ (fun s ↦ (∇ (w s) x₀) k) t₀ := by
    have hev : (fun s ↦ (∇ (w s) x₀) k) =ᶠ[𝓝 t₀]
        fun s ↦ fderiv ℝ (Function.uncurry w) (s, x₀) (0, EuclideanSpace.single k 1) := by
      have hc : ContinuousAt (fun s : ℝ ↦ (s, x₀)) t₀ :=
        continuousAt_id.prodMk continuousAt_const
      filter_upwards [hc.tendsto.eventually (hw.eventually (by simp))] with s hs
      have h : HasFDerivAt (w s) _ x₀ := (hs.differentiableAt (by norm_num)).hasFDerivAt.comp x₀
        ((hasFDerivAt_const (𝕜 := ℝ) s x₀).prodMk (hasFDerivAt_id (𝕜 := ℝ) x₀))
      rw [gradient_euclidean_apply, h.fderiv]; rfl
    have hfd : DifferentiableAt ℝ
        (fun s ↦ fderiv ℝ (Function.uncurry w) (s, x₀)
          (0, EuclideanSpace.single k 1)) t₀ := by
      have h1 : DifferentiableAt ℝ
          (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
            fderiv ℝ (Function.uncurry w) p (0, EuclideanSpace.single k 1)) (t₀, x₀) :=
        ((hw.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)).clm_apply
          (differentiableAt_const (0, EuclideanSpace.single k (1 : ℝ)))
      have h2 : DifferentiableAt ℝ (fun s : ℝ ↦ (s, x₀)) t₀ :=
        differentiableAt_id.prodMk (differentiableAt_const x₀)
      exact h1.comp t₀ h2
    exact hfd.congr_of_eventuallyEq hev
  have hdt_invV2 : HasDerivAt (fun s ↦ (1 + ‖∇ (w s) x₀‖ ^ 2)⁻¹) 0 t₀ := by
    have heq : (fun s ↦ (1 + ‖∇ (w s) x₀‖ ^ 2)⁻¹) =
        fun s ↦ (1 + ∑ k : Fin n, (∇ (w s) x₀) k * (∇ (w s) x₀) k)⁻¹ :=
      funext fun s ↦ by
        rw [EuclideanSpace.real_norm_sq_eq]; congr 2
        exact Finset.sum_congr rfl fun k _ ↦ sq _
    rw [heq]
    have hsum : HasDerivAt
        (fun s ↦ 1 + ∑ k : Fin n, (∇ (w s) x₀) k * (∇ (w s) x₀) k) 0 t₀ := by
      have h := (HasDerivAt.fun_sum (u := Finset.univ) fun (k : Fin n) _ ↦
        (hdt_gk k).hasDerivAt.fun_mul (hdt_gk k).hasDerivAt).const_add 1
      convert h using 1; simp [hgrad0]
    have hinv := hsum.fun_inv (by
      have : (∑ k : Fin n, (∇ (w t₀) x₀) k * (∇ (w t₀) x₀) k) = 0 := by simp [hgrad0]
      rw [this]; norm_num)
    simpa using hinv
  have hdt_G (i j : Fin n) :
      HasDerivAt (fun s ↦ invGraphMetricMatrix (∇ (w s) x₀) i j) 0 t₀ := by
    have heq : (fun s ↦ invGraphMetricMatrix (∇ (w s) x₀) i j) =
        fun s ↦ (if i = j then (1 : ℝ) else 0) -
          ((∇ (w s) x₀) i * (∇ (w s) x₀) j) * (1 + ‖∇ (w s) x₀‖ ^ 2)⁻¹ :=
      funext fun s ↦ by rw [invGraphMetricMatrix_apply, div_eq_mul_inv]
    rw [heq]
    have hq : HasDerivAt (fun s ↦ (∇ (w s) x₀) i * (∇ (w s) x₀) j) 0 t₀ := by
      have h := (hdt_gk i).hasDerivAt.fun_mul (hdt_gk j).hasDerivAt
      convert h using 1; simp [hgrad0]
    have h := (hasDerivAt_const t₀ (if i = j then (1 : ℝ) else 0)).fun_sub
      (hq.fun_mul hdt_invV2)
    simpa [hgrad0] using h
  have hdt_A2 : deriv (fun s ↦ graphSecondFFNormSq (w s) x₀) t₀ =
      2 * (∑ a : Fin n, ∑ b : Fin n, ∑ i : Fin n, H a b * D4 a b i i) -
      4 * ∑ a : Fin n, ∑ b : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        H a b * H a i * H i j * H j b := by
    have heq : (fun s ↦ graphSecondFFNormSq (w s) x₀) =
        fun s ↦ (1 + ‖∇ (w s) x₀‖ ^ 2)⁻¹ *
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            (invGraphMetricMatrix (∇ (w s) x₀) i k *
              invGraphMetricMatrix (∇ (w s) x₀) j l) *
              (graphHessianMatrix (w s) x₀ k j * graphHessianMatrix (w s) x₀ l i) :=
      funext fun s ↦ graphSecondFFNormSq_eq_expanded_sum (w s) x₀
    rw [heq]
    have hsum_d := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
      HasDerivAt.fun_sum fun l (_ : l ∈ Finset.univ) ↦
        ((hdt_G i k).fun_mul (hdt_G j l)).fun_mul ((hdt_H k j).fun_mul (hdt_H l i))
    have htot := hdt_invV2.fun_mul hsum_d
    rw [htot.deriv]
    simp only [zero_mul, zero_add, hgrad0, norm_zero, zero_pow two_ne_zero, add_zero, inv_one,
      one_mul, mul_zero]
    have hsimp : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        invGraphMetricMatrix 0 i k * invGraphMetricMatrix 0 j l *
          (((∑ m : Fin n, D4 k j m m) - 2 * ∑ m : Fin n, ∑ p : Fin n, H k m * H m p * H p j) *
              graphHessianMatrix (w t₀) x₀ l i +
            graphHessianMatrix (w t₀) x₀ k j *
              ((∑ m : Fin n, D4 l i m m) -
                2 * ∑ m : Fin n, ∑ p : Fin n, H l m * H m p * H p i))) =
        2 * (∑ a : Fin n, ∑ b : Fin n, ∑ i : Fin n, H a b * D4 a b i i) -
        4 * ∑ a : Fin n, ∑ b : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          H a b * H a i * H i j * H j b := by
      have h0 (p q : Fin n) : invGraphMetricMatrix (0 : EuclideanSpace ℝ (Fin n)) p q =
          if p = q then 1 else 0 := by rw [invGraphMetricMatrix_apply]; simp
      simp only [h0, ite_mul, one_mul, zero_mul]
      have hred : ∀ i j : Fin n,
          (∑ k : Fin n, ∑ l : Fin n,
            (if i = k then if j = l then
              (((∑ m : Fin n, D4 k j m m) -
                  2 * ∑ m : Fin n, ∑ p : Fin n, H k m * H m p * H p j) *
                  graphHessianMatrix (w t₀) x₀ l i +
                graphHessianMatrix (w t₀) x₀ k j *
                  ((∑ m : Fin n, D4 l i m m) -
                    2 * ∑ m : Fin n, ∑ p : Fin n, H l m * H m p * H p i))
            else 0 else 0)) =
          2 * H i j * ((∑ m : Fin n, D4 i j m m) -
            2 * ∑ m : Fin n, ∑ p : Fin n, H i m * H m p * H p j) := fun i j ↦ by
        rw [Finset.sum_comm]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        have hD4_sym : (∑ m : Fin n, D4 j i m m) = ∑ m : Fin n, D4 i j m m :=
          Finset.sum_congr rfl fun m _ ↦ by
            have hev : (fun y ↦ graphHessianMatrix (w t₀) y j i) =ᶠ[𝓝 x₀]
                fun y ↦ graphHessianMatrix (w t₀) y i j := by
              filter_upwards [hwt2.eventually (by simp)] with y hy
              exact graphHessianMatrix_symm_apply hy j i
            dsimp only [D4]
            rw [graphHessianMatrix_apply, graphHessianMatrix_apply,
              (Filter.EventuallyEq.fderiv hev).fderiv_eq]
        have hH3_sym : (∑ m : Fin n, ∑ p : Fin n, H j m * H m p * H p i) =
            ∑ m : Fin n, ∑ p : Fin n, H i m * H m p * H p j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun m _ ↦ by
            rw [hH_sym j m, hH_sym m p, hH_sym p i]; ring
        change ((∑ m : Fin n, D4 i j m m) -
            2 * ∑ m : Fin n, ∑ p : Fin n, H i m * H m p * H p j) * H j i +
          H i j * ((∑ m : Fin n, D4 j i m m) -
            2 * ∑ m : Fin n, ∑ p : Fin n, H j m * H m p * H p i) = _
        rw [hH_sym j i, hD4_sym, hH3_sym]; ring
      simp_rw [hred, mul_sub, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ ↦ by ring
    exact hsimp
  -- Step 3: Spatial gradient of `|A_w|²` at `(t₀, x₀)`.
  have hgrad_A2 (c : Fin n) :
      (∇ (graphSecondFFNormSq (w t₀)) x₀) c =
        2 * ∑ a : Fin n, ∑ b : Fin n, H a b * D3 a b c := by
    rw [gradient_euclidean_apply]
    have heq : graphSecondFFNormSq (w t₀) =
        fun y ↦ (1 + ‖∇ (w t₀) y‖ ^ 2)⁻¹ *
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            (invGraphMetricMatrix (∇ (w t₀) y) i k *
              invGraphMetricMatrix (∇ (w t₀) y) j l) *
              (graphHessianMatrix (w t₀) y k j * graphHessianMatrix (w t₀) y l i) :=
      funext fun y ↦ graphSecondFFNormSq_eq_expanded_sum (w t₀) y
    rw [heq]
    have hG_d (i j : Fin n) :
        HasFDerivAt (fun y ↦ invGraphMetricMatrix (∇ (w t₀) y) i j)
          (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x₀ := by
      have h := ((contDiffAt_invGraphMetricMatrix_entry (k := 2)
        (by simpa using hwt3) i j).differentiableAt (by norm_num)).hasFDerivAt
      rwa [(invGraphMetric_derivs_at_grad_zero hwt3 hgrad0 i j).1] at h
    have hH_d (i j : Fin n) :
        DifferentiableAt ℝ (fun y ↦ graphHessianMatrix (w t₀) y i j) x₀ :=
      (contDiffAt_graphHessianMatrix_entry (k := 2) (by simpa using hwt4) i j).differentiableAt
        (by norm_num)
    have hinv_d :
        HasFDerivAt (fun y ↦ (1 + ‖∇ (w t₀) y‖ ^ 2)⁻¹)
          (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x₀ := by
      have h := (contDiffAt_invV2 (k := 2) (by simpa using hwt3)).differentiableAt (by norm_num)
      have h1 := h.hasFDerivAt
      rwa [(invV2_derivs_at_grad_zero hwt3 hgrad0).1] at h1
    have hsum_d := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
      HasFDerivAt.fun_sum fun l (_ : l ∈ Finset.univ) ↦
        ((hG_d i k).fun_mul (hG_d j l)).fun_mul
          ((hH_d k j).hasFDerivAt.fun_mul (hH_d l i).hasFDerivAt)
    have htot := hinv_d.fun_mul hsum_d
    rw [htot.fderiv]
    simp only [add_apply, smul_apply, zero_apply, FunLike.coe_sum, Finset.sum_apply,
      smul_eq_mul, mul_zero, add_zero, hgrad0, norm_zero, zero_pow two_ne_zero, inv_one,
      one_mul]
    have h0 (p q : Fin n) : invGraphMetricMatrix (0 : EuclideanSpace ℝ (Fin n)) p q =
        if p = q then 1 else 0 := by rw [invGraphMetricMatrix_apply]; simp
    simp only [h0, ite_mul, one_mul, zero_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    change H a b * D3 b a c + H b a * D3 a b c = 2 * (H a b * D3 a b c)
    rw [hH_sym b a, hD3_sym b a c]; ring
  -- Step 4: Spatial Laplacian of `|A_w|²` at `(t₀, x₀)`.
  have hlap_A2 :
      (∑ i : Fin n, ∑ j : Fin n,
        invGraphMetricMatrix (∇ (w t₀) x₀) i j *
          graphHessianMatrix (graphSecondFFNormSq (w t₀)) x₀ i j) =
      -2 * graphSecondFFNormSq (w t₀) x₀ ^ 2 -
      4 * (∑ a : Fin n, ∑ b : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        H a b * H a i * H i j * H j b) +
      2 * (∑ c : Fin n, ∑ a : Fin n, ∑ b : Fin n, D3 a b c ^ 2) +
      2 * (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, H a b * D4 a b c c) := by
    simp_rw [hG0, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have heq : graphSecondFFNormSq (w t₀) =
        fun y ↦ (1 + ‖∇ (w t₀) y‖ ^ 2)⁻¹ *
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            (invGraphMetricMatrix (∇ (w t₀) y) i k *
              invGraphMetricMatrix (∇ (w t₀) y) j l) *
              (graphHessianMatrix (w t₀) y k j * graphHessianMatrix (w t₀) y l i) :=
      funext fun y ↦ graphSecondFFNormSq_eq_expanded_sum (w t₀) y
    have hinv_cd : ContDiffAt ℝ 2 (fun y ↦ (1 + ‖∇ (w t₀) y‖ ^ 2)⁻¹) x₀ :=
      contDiffAt_invV2 (k := 2) (by simpa using hwt3)
    have hG_cd (i j : Fin n) :
        ContDiffAt ℝ 2 (fun y ↦ invGraphMetricMatrix (∇ (w t₀) y) i j) x₀ :=
      contDiffAt_invGraphMetricMatrix_entry (k := 2) (by simpa using hwt3) i j
    have hH_cd (i j : Fin n) :
        ContDiffAt ℝ 2 (fun y ↦ graphHessianMatrix (w t₀) y i j) x₀ :=
      contDiffAt_graphHessianMatrix_entry (k := 2) (by simpa using hwt4) i j
    have hT_cd : ContDiffAt ℝ 2 (fun y ↦
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          (invGraphMetricMatrix (∇ (w t₀) y) i k * invGraphMetricMatrix (∇ (w t₀) y) j l) *
            (graphHessianMatrix (w t₀) y k j * graphHessianMatrix (w t₀) y l i)) x₀ :=
      ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦ ContDiffAt.sum fun k _ ↦
        ContDiffAt.sum fun l _ ↦ ((hG_cd i k).mul (hG_cd j l)).mul ((hH_cd k j).mul (hH_cd l i))
    have hT0 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (invGraphMetricMatrix (∇ (w t₀) x₀) i k *
          invGraphMetricMatrix (∇ (w t₀) x₀) j l) *
          (graphHessianMatrix (w t₀) x₀ k j * graphHessianMatrix (w t₀) x₀ l i)) =
        graphSecondFFNormSq (w t₀) x₀ := by
      have h := graphSecondFFNormSq_eq_expanded_sum (w t₀) x₀
      rw [hgrad0] at h; simpa [hgrad0] using h.symm
    have hdiag (c : Fin n) :
        graphHessianMatrix (graphSecondFFNormSq (w t₀)) x₀ c c =
          (-2 * ∑ m : Fin n, H c m ^ 2) * graphSecondFFNormSq (w t₀) x₀ -
          4 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, H c i * H c k * H k j * H j i) +
          2 * (∑ a : Fin n, ∑ b : Fin n, D3 a b c ^ 2) +
          2 * (∑ a : Fin n, ∑ b : Fin n, H a b * D4 a b c c) := by
      conv_lhs => rw [heq]
      rw [graphHessianMatrix_mul hinv_cd hT_cd c c,
        (invV2_derivs_at_grad_zero hwt3 hgrad0).1,
        (invV2_derivs_at_grad_zero hwt3 hgrad0).2 c c, hT0]
      simp only [zero_apply, zero_mul, add_zero, hgrad0, norm_zero, zero_pow two_ne_zero, inv_one,
        one_mul]
      have hsq_m : (∑ m : Fin n, H c m * H c m) = ∑ m : Fin n, H c m ^ 2 :=
        Finset.sum_congr rfl fun m _ ↦ (sq _).symm
      rw [show (∑ m : Fin n, graphHessianMatrix (w t₀) x₀ c m *
          graphHessianMatrix (w t₀) x₀ c m) = ∑ m : Fin n, H c m ^ 2 from hsq_m]
      have hHT : graphHessianMatrix (fun y ↦
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            (invGraphMetricMatrix (∇ (w t₀) y) i k *
              invGraphMetricMatrix (∇ (w t₀) y) j l) *
              (graphHessianMatrix (w t₀) y k j * graphHessianMatrix (w t₀) y l i)) x₀ c c =
          -4 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, H c i * H c k * H k j * H j i) +
          2 * (∑ a : Fin n, ∑ b : Fin n, D3 a b c ^ 2) +
          2 * (∑ a : Fin n, ∑ b : Fin n, H a b * D4 a b c c) := by
        rw [graphHessianMatrix_sum Finset.univ (fun i _ ↦
          ContDiffAt.sum fun j _ ↦ ContDiffAt.sum fun k _ ↦ ContDiffAt.sum fun l _ ↦
            ((hG_cd i k).mul (hG_cd j l)).mul ((hH_cd k j).mul (hH_cd l i))) c c]
        have h1 (i : Fin n) : graphHessianMatrix (fun y ↦
            ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              (invGraphMetricMatrix (∇ (w t₀) y) i k *
                invGraphMetricMatrix (∇ (w t₀) y) j l) *
                (graphHessianMatrix (w t₀) y k j * graphHessianMatrix (w t₀) y l i)) x₀ c c =
            ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              graphHessianMatrix (fun y ↦
                (invGraphMetricMatrix (∇ (w t₀) y) i k *
                  invGraphMetricMatrix (∇ (w t₀) y) j l) *
                  (graphHessianMatrix (w t₀) y k j *
                    graphHessianMatrix (w t₀) y l i)) x₀ c c := by
          rw [graphHessianMatrix_sum Finset.univ (fun j _ ↦
            ContDiffAt.sum fun k _ ↦ ContDiffAt.sum fun l _ ↦
              ((hG_cd i k).mul (hG_cd j l)).mul ((hH_cd k j).mul (hH_cd l i))) c c]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [graphHessianMatrix_sum Finset.univ (fun k _ ↦
            ContDiffAt.sum fun l _ ↦
              ((hG_cd i k).mul (hG_cd j l)).mul ((hH_cd k j).mul (hH_cd l i))) c c]
          refine Finset.sum_congr rfl fun k _ ↦
            graphHessianMatrix_sum Finset.univ (fun l _ ↦
              ((hG_cd i k).mul (hG_cd j l)).mul ((hH_cd k j).mul (hH_cd l i))) c c
        simp_rw [h1]
        have hterm (i j k l : Fin n) :
            graphHessianMatrix (fun y ↦
              (invGraphMetricMatrix (∇ (w t₀) y) i k *
                invGraphMetricMatrix (∇ (w t₀) y) j l) *
                (graphHessianMatrix (w t₀) y k j * graphHessianMatrix (w t₀) y l i)) x₀ c c =
            ((-2 * H c i * H c k) * (if j = l then 1 else 0) +
              (if i = k then 1 else 0) * (-2 * H c j * H c l)) * (H k j * H l i) +
            ((if i = k then 1 else 0) * (if j = l then 1 else 0)) *
              (D4 k j c c * H l i + 2 * D3 k j c * D3 l i c + H k j * D4 l i c c) := by
          have hGG_fd : fderiv ℝ (fun y ↦
              invGraphMetricMatrix (∇ (w t₀) y) i k *
                invGraphMetricMatrix (∇ (w t₀) y) j l) x₀ = 0 := by
            have hfd := ((hG_cd i k).differentiableAt (by norm_num)).hasFDerivAt.fun_mul
              ((hG_cd j l).differentiableAt (by norm_num)).hasFDerivAt
            rw [hfd.fderiv, (invGraphMetric_derivs_at_grad_zero hwt3 hgrad0 i k).1,
              (invGraphMetric_derivs_at_grad_zero hwt3 hgrad0 j l).1]
            ext v; simp
          rw [graphHessianMatrix_mul ((hG_cd i k).mul (hG_cd j l)) ((hH_cd k j).mul (hH_cd l i))
            c c, hGG_fd, graphHessianMatrix_mul (hG_cd i k) (hG_cd j l) c c,
            (invGraphMetric_derivs_at_grad_zero hwt3 hgrad0 i k).1,
            (invGraphMetric_derivs_at_grad_zero hwt3 hgrad0 j l).1,
            (invGraphMetric_derivs_at_grad_zero hwt3 hgrad0 i k).2 c c,
            (invGraphMetric_derivs_at_grad_zero hwt3 hgrad0 j l).2 c c,
            graphHessianMatrix_mul (hH_cd k j) (hH_cd l i) c c, hG0 i k, hG0 j l]
          simp only [zero_apply, zero_mul, mul_zero, add_zero]
          change ((-(H c i * H c k + H c i * H c k)) * (if j = l then 1 else 0) +
              (if i = k then 1 else 0) * (-(H c j * H c l + H c j * H c l))) * (H k j * H l i) +
            ((if i = k then 1 else 0) * (if j = l then 1 else 0)) *
              (D4 k j c c * H l i + D3 k j c * D3 l i c + D3 k j c * D3 l i c +
                H k j * D4 l i c c) = _
          ring
        simp_rw [hterm, Finset.sum_add_distrib]
        have hpart1 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            ((-2 * H c i * H c k) * (if j = l then 1 else 0) +
              (if i = k then 1 else 0) * (-2 * H c j * H c l)) * (H k j * H l i)) =
            -4 * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, H c i * H c k * H k j * H j i := by
          simp_rw [add_mul, Finset.sum_add_distrib]
          have ha : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              -2 * H c i * H c k * (if j = l then 1 else 0) * (H k j * H l i)) =
              -2 * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, H c i * H c k * H k j * H j i := by
            simp_rw [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
              Finset.mem_univ, ite_true]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
          have hb : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              (if i = k then 1 else 0) * (-2 * H c j * H c l) * (H k j * H l i)) =
              -2 * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, H c i * H c k * H k j * H j i := by
            simp_rw [ite_mul, one_mul, zero_mul]
            have hred (i j : Fin n) : (∑ k : Fin n, ∑ l : Fin n,
                (if i = k then -2 * H c j * H c l * (H k j * H l i) else 0)) =
                ∑ l : Fin n, -2 * H c j * H c l * (H i j * H l i) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ ↦ by simp
            simp_rw [hred]
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun l _ ↦ by
              rw [hH_sym i j, hH_sym l i]; ring
          rw [ha, hb]; ring
        have hpart2 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            (if i = k then 1 else 0) * (if j = l then 1 else 0) *
              (D4 k j c c * H l i + 2 * D3 k j c * D3 l i c + H k j * D4 l i c c)) =
            2 * (∑ a : Fin n, ∑ b : Fin n, D3 a b c ^ 2) +
            2 * (∑ a : Fin n, ∑ b : Fin n, H a b * D4 a b c c) := by
          have hred (a b : Fin n) : (∑ k : Fin n, ∑ l : Fin n,
              (if a = k then 1 else 0) * (if b = l then 1 else 0) *
                (D4 k b c c * H l a + 2 * D3 k b c * D3 l a c + H k b * D4 l a c c)) =
              2 * D3 a b c ^ 2 + 2 * (H a b * D4 a b c c) := by
            simp only [ite_mul, one_mul, zero_mul]
            rw [Finset.sum_comm]
            simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
            have hD4_sym : D4 b a c c = D4 a b c c := by
              have hev : (fun y ↦ graphHessianMatrix (w t₀) y b a) =ᶠ[𝓝 x₀]
                  fun y ↦ graphHessianMatrix (w t₀) y a b := by
                filter_upwards [hwt2.eventually (by simp)] with y hy
                exact graphHessianMatrix_symm_apply hy b a
              dsimp only [D4]
              rw [graphHessianMatrix_apply, graphHessianMatrix_apply,
                (Filter.EventuallyEq.fderiv hev).fderiv_eq]
            rw [hH_sym b a, hD3_sym b a c, hD4_sym]; ring
          have hstep : (∑ a : Fin n, ∑ b : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              (if a = k then 1 else 0) * (if b = l then 1 else 0) *
                (D4 k b c c * H l a + 2 * D3 k b c * D3 l a c + H k b * D4 l a c c)) =
              2 * (∑ a : Fin n, ∑ b : Fin n, D3 a b c ^ 2) +
              2 * (∑ a : Fin n, ∑ b : Fin n, H a b * D4 a b c c) := by
            simp_rw [hred, Finset.sum_add_distrib, ← Finset.mul_sum]
          exact hstep
        rw [hpart1, hpart2]; ring
      rw [hHT]; ring
    simp_rw [hdiag, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hA_term :
        (∑ c : Fin n, (-2 * ∑ m : Fin n, H c m ^ 2) * graphSecondFFNormSq (w t₀) x₀) =
        -2 * graphSecondFFNormSq (w t₀) x₀ ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, ← hA2]; ring
    have hH4_term : (∑ c : Fin n, 4 * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        H c i * H c k * H k j * H j i) =
        4 * ∑ a : Fin n, ∑ b : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          H a b * H a i * H i j * H j b := by
      rw [← Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      exact Finset.sum_comm
    have hD3_term : (∑ c : Fin n, 2 * ∑ a : Fin n, ∑ b : Fin n, D3 a b c ^ 2) =
        2 * ∑ c : Fin n, ∑ a : Fin n, ∑ b : Fin n, D3 a b c ^ 2 :=
      (Finset.mul_sum _ _ _).symm
    have hD4_term : (∑ c : Fin n, 2 * ∑ a : Fin n, ∑ b : Fin n, H a b * D4 a b c c) =
        2 * ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, H a b * D4 a b c c := by
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    rw [hA_term, hH4_term, hD3_term, hD4_term]
  -- Step 5: Combine `L_w(|A|²)` and Cauchy–Schwarz on `|∇(|A|²)|²`.
  have hL_A2 : graphicalParabolicOp w (fun s y ↦ graphSecondFFNormSq (w s) y) t₀ x₀ =
      2 * graphSecondFFNormSq (w t₀) x₀ ^ 2 -
      2 * ∑ c : Fin n, ∑ a : Fin n, ∑ b : Fin n, D3 a b c ^ 2 := by
    rw [graphicalParabolicOp_eq, hdt_A2, hlap_A2]; ring
  have hgrad_norm :
      invMetricGradNormSq (∇ (w t₀) x₀) (∇ (graphSecondFFNormSq (w t₀)) x₀) ≤
      4 * graphSecondFFNormSq (w t₀) x₀ *
        ∑ c : Fin n, ∑ a : Fin n, ∑ b : Fin n, D3 a b c ^ 2 := by
    rw [invMetricGradNormSq_eq_norm_sq_sub, hgrad0, inner_zero_left, zero_pow two_ne_zero, zero_div,
      sub_zero, EuclideanSpace.real_norm_sq_eq]
    simp_rw [hgrad_A2]
    have hcs (c : Fin n) : (2 * ∑ a : Fin n, ∑ b : Fin n, H a b * D3 a b c) ^ 2 ≤
        4 * (∑ a : Fin n, ∑ b : Fin n, H a b ^ 2) *
          (∑ a : Fin n, ∑ b : Fin n, D3 a b c ^ 2) := by
      have hsq : (∑ p : Fin n × Fin n, H p.1 p.2 * D3 p.1 p.2 c) ^ 2 ≤
          (∑ p : Fin n × Fin n, H p.1 p.2 ^ 2) * (∑ p : Fin n × Fin n, D3 p.1 p.2 c ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun p : Fin n × Fin n ↦ H p.1 p.2) (fun p : Fin n × Fin n ↦ D3 p.1 p.2 c)
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at hsq
      nlinarith
    calc (∑ c : Fin n, (2 * ∑ a : Fin n, ∑ b : Fin n, H a b * D3 a b c) ^ 2)
        ≤ ∑ c : Fin n, 4 * (∑ a : Fin n, ∑ b : Fin n, H a b ^ 2) *
            (∑ a : Fin n, ∑ b : Fin n, D3 a b c ^ 2) := Finset.sum_le_sum fun c _ ↦ hcs c
      _ = 4 * graphSecondFFNormSq (w t₀) x₀ *
            ∑ c : Fin n, ∑ a : Fin n, ∑ b : Fin n, D3 a b c ^ 2 := by
          rw [← Finset.mul_sum, ← hA2]
  rw [hL_A2]
  linarith

end PaperLib.GeometricFlow
end
