public section

open Filter Function InnerProductSpace Matrix MeasureTheory Metric Module Set Topology

open scoped ContDiff ENNReal Gradient Matrix NNReal RealInnerProductSpace

namespace TauCeti

section JacobiEquation

theorem grad_coord_elliptic_pde {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 3 u x)
    (hH : ∀ᶠ y in 𝓝 x, graphMeanCurvature u y = 0) (k : Fin n) :
    let p := ∇ u x
    let H := graphHessianMatrix u x
    let v2 := 1 + ‖p‖ ^ 2
    let q : Fin n → ℝ := fun j ↦ ∑ l : Fin n, p l * H l j
    let b : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 fun i ↦
        -2 * v2⁻¹ * q i + 2 * v2⁻¹ ^ 2 * (∑ j : Fin n, p j * q j) * p i
    (∑ i : Fin n, ∑ j : Fin n,
        invGraphMetricMatrix (∇ u x) i j *
          fderiv ℝ (fderiv ℝ (fun y ↦ (∇ u y) k)) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
      fderiv ℝ (fun y ↦ (∇ u y) k) x b = 0 := by
  intro p H v2 q b
  have hu2 : ContDiffAt ℝ 2 u x := hu.of_le (by norm_num)
  have hgk_cd : ContDiffAt ℝ 2 (fun y ↦ (∇ u y) k) x :=
    contDiffAt_grad_coord (k := 2) (by simpa using hu) k
  have hlap := graphLaplacian_grad_coord hu hH k
  rw [graphLaplacian_eq_sum_of_minimal hu2 hgk_cd hH.self_of_nhds] at hlap
  have hb_exp : b = ∑ i : Fin n, b i • EuclideanSpace.single i (1 : ℝ) := by
    ext i; simp [Pi.single_apply]
  have hfb : fderiv ℝ (fun y ↦ (∇ u y) k) x b = ∑ i : Fin n, b i * H i k := by
    conv_lhs => rw [hb_exp]
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, fderiv_grad_coord_eq_graphHessianMatrix hu2 i k]
  have hfb_val : fderiv ℝ (fun y ↦ (∇ u y) k) x b =
      -2 * v2⁻¹ * (∑ i : Fin n, H k i * q i) +
        2 * v2⁻¹ ^ 2 * (∑ j : Fin n, p j * q j) * q k := by
    rw [hfb]
    have h1 : ∀ i : Fin n, b i * H i k =
        (-2 * v2⁻¹) * (H k i * q i) +
          (2 * v2⁻¹ ^ 2 * (∑ j : Fin n, p j * q j)) * (p i * H i k) := fun i ↦ by
      have hsym : H i k = H k i := graphHessianMatrix_symm_apply hu2 i k
      rw [hsym]; change (-2 * v2⁻¹ * q i + 2 * v2⁻¹ ^ 2 * (∑ j : Fin n, p j * q j) * p i) *
        H k i = _; ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
  simp only [← graphHessianMatrix_apply]; linarith

end JacobiEquation
end TauCeti
end
