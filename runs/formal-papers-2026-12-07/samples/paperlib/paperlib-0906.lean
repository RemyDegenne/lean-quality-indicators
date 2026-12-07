public section

open Finset Matrix MeasureTheory Polynomial

open scoped BigOperators Matrix Polynomial

namespace Quadrature

theorem splineQuasiInterpQuad_eq_evalInterval {n : ℕ} (hn : 1 ≤ n) (p : ℕ) (a b : ℝ)
    (g : ℝ → ℝ) :
    splineQuasiInterpQuad n p a b g =
      (splineQuasiInterpUnitRule n p).evalInterval a (b - a) g := by
  rw [splineQuasiInterpQuad_apply, UnitRule.evalInterval_apply]
  simp only [dotProduct, splineQuasiInterpUnitRule_weights, splineQuasiInterpUnitRule_nodes,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [splineQuasiInterpWeights_eq_mul_unit hn p a b r, uniformBreakpoint_eq_affine,
    mul_comm (b - a) (equidistantUnitNodes n r), mul_assoc]

end Quadrature
end
