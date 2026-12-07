public section

namespace Papers.arxiv_2410_14604

open Finset Matrix

open scoped Matrix.Norms.Frobenius InnerProductSpace

section ConnectedSmoothnessFormulas

variable {V : Type*} [Fintype V] [DecidableEq V]

variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem norm_sq_shiftedVec (hconn : G.Connected) (z : EuclideanSpace ℝ V) (α : ℝ) :
    ‖shiftedVec G z α‖ ^ 2 =
      ‖projVecMPerp G z‖ ^ 2 + (⟪G.augConstEigenvector, z⟫_ℝ - α) ^ 2 := by
  have hne : Nonempty V := hconn.nonempty
  rw [norm_sq_eq_projVecM_add_projVecMPerp G (shiftedVec G z α), shiftedVec_projVecMPerp G hconn,
    shiftedVec_projVecM G hconn, projVecM_eq_of_connected hconn z, ← sub_smul, norm_smul,
    Real.norm_eq_abs, G.norm_augConstEigenvector, mul_one, sq_abs]
  ring

end ConnectedSmoothnessFormulas
end Papers.arxiv_2410_14604
end
