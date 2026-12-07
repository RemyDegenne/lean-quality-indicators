@[expose] public section

noncomputable section

open Set Module Topology

open scoped InnerProductSpace ENNReal Matrix

namespace MeasureTheory

section OrthAction

theorem orthConj_mem_projectionGrassmannian {n k : ℕ}
    (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    {P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hP : P ∈ projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k) :
    (orthToLinearIsometryEquiv Q).toContinuousLinearMap.comp
        (P.comp (orthToLinearIsometryEquiv Q).symm.toContinuousLinearMap) ∈
      projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k := by
  let U := orthToLinearIsometryEquiv Q
  refine ⟨?_, ?_, ?_⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪U (P (U.symm x)), y⟫_ℝ = ⟪x, U (P (U.symm y))⟫_ℝ
    calc ⟪U (P (U.symm x)), y⟫_ℝ = ⟪P (U.symm x), U.symm y⟫_ℝ := U.inner_map_eq_flip _ _
      _ = ⟪U.symm x, P (U.symm y)⟫_ℝ :=
          (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hP.1) (U.symm x) (U.symm y)
      _ = ⟪U (U.symm x), U (P (U.symm y))⟫_ℝ := (U.inner_map_map _ _).symm
      _ = ⟪x, U (P (U.symm y))⟫_ℝ := by rw [U.apply_symm_apply]
  · refine ContinuousLinearMap.ext fun x ↦ ?_
    have hPP : P (P (U.symm x)) = P (U.symm x) := congr($(hP.2.1.eq) (U.symm x))
    change U (P (U.symm (U (P (U.symm x))))) = U (P (U.symm x))
    rw [U.symm_apply_apply, hPP]
  · rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.trace_comp_comm',
      ContinuousLinearMap.toLinearMap_comp, LinearMap.comp_assoc]
    have hlin : U.symm.toContinuousLinearMap.toLinearMap.comp
        U.toContinuousLinearMap.toLinearMap = LinearMap.id := by ext x; simp
    rw [hlin, LinearMap.comp_id]; exact hP.2.2

end OrthAction
end MeasureTheory
end
end
