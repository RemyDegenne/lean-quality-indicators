public section

noncomputable section

open MeasureTheory Matrix Real Metric Module TauCeti.Probability

open scoped BigOperators Matrix.Norms.L2Operator RealInnerProductSpace

namespace ProbabilityTheory

section QuadraticOuter

theorem integral_quadratic_smul_centeredOuter_uniformSphereMeasure
    {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    (∫ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
      ⟪(u : EuclideanSpace ℝ ι), Matrix.toEuclideanLin M (u : EuclideanSpace ℝ ι)⟫ •
        (Matrix.of (fun i j ↦ (u : EuclideanSpace ℝ ι) i * (u : EuclideanSpace ℝ ι) j) -
          (1 / ((Fintype.card ι : ℝ) + 2)) • (1 : Matrix ι ι ℝ))
          ∂uniformSphereMeasure (EuclideanSpace ℝ ι)) =
      (1 / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 2))) • (M + Mᵀ) := by
  let C : Matrix ι ι ℝ := (1 / ((Fintype.card ι : ℝ) + 2)) • (1 : Matrix ι ι ℝ)
  let F : Sphere (Euc ι) → Matrix ι ι ℝ := fun u ↦
    ⟪(u : Euc ι), Matrix.toEuclideanLin M (u : Euc ι)⟫ •
      ((Matrix.of fun i j ↦ (u : Euc ι) i * (u : Euc ι) j) - C)
  ext a b; rw [eval_int (F := F) (integrable_continuous_uniformSphereMeasure
    ((cont_quad M).smul (cont_outer.sub (continuous_const (y := C))))) a b]
  rw [show (fun u ↦ F u a b) = fun u : Sphere (Euc ι) ↦
      ⟪(u : Euc ι), Matrix.toEuclideanLin M (u : Euc ι)⟫ *
        ((u : Euc ι) a * (u : Euc ι) b - if a = b then 1 / ((Fintype.card ι : ℝ) + 2) else 0)
      from funext fun u ↦ by by_cases hab : a = b <;> simp [F, C, hab],
    integral_quadratic_mul_centeredCoord_uniformSphereMeasure]; simp [div_eq_inv_mul]

end QuadraticOuter
end ProbabilityTheory
end
end
