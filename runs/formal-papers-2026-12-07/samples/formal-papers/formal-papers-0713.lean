public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Real Set Filter

open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Topology

namespace Papers.arxiv_1005_4002

section LinearObservation

section MultivariateLinear

variable {m k : ℕ}

theorem isImplicitSampleMap_linearImplicitVecMap (m₀ : EuclideanSpace ℝ (Fin m))
    {S_x : Matrix (Fin m) (Fin m) ℝ} {S_b : Matrix (Fin k) (Fin k) ℝ}
    (hSx : S_x.PosDef) (hSb : S_b.PosDef) (H : Matrix (Fin k) (Fin m) ℝ)
    (h₀ b : EuclideanSpace ℝ (Fin k)) :
    IsImplicitSampleMap (linearObsTargetVecF m₀ S_x S_b H h₀ b)
      (fun _ ↦ linearPostMinPhi m₀ S_x S_b H h₀ b)
      (linearImplicitVecMap m₀ S_x S_b H h₀ b) Set.univ := by
  let C := linearPostCov S_x S_b H
  let R := CFC.sqrt C
  have hC : C.PosDef := posDef_linearPostCov hSx hSb H
  have hDetR : R.det = √C.det := by simpa [R] using hC.posSemidef.det_sqrt
  have hDetRPos : 0 < R.det := by rw [hDetR]; exact Real.sqrt_pos.mpr hC.det_pos
  have hDetRNe : R.det ≠ 0 := hDetRPos.ne'
  let e := R.toEuclideanCLE hDetRNe
  have hBij : Function.Bijective (linearImplicitVecMap m₀ S_x S_b H h₀ b) := by
    refine ⟨fun ξ₁ ξ₂ hEq ↦ ?_, fun y ↦ ⟨e.symm (y - linearPostMean m₀ S_x S_b H h₀ b), ?_⟩⟩
    · rw [linearImplicitVecMap_apply, linearImplicitVecMap_apply, add_right_inj,
        ← Matrix.toEuclideanCLE_apply R hDetRNe, ← Matrix.toEuclideanCLE_apply R hDetRNe] at hEq
      exact e.injective hEq
    · rw [linearImplicitVecMap_apply, ← Matrix.toEuclideanCLE_apply R hDetRNe]
      change linearPostMean m₀ S_x S_b H h₀ b +
        e (e.symm (y - linearPostMean m₀ S_x S_b H h₀ b)) = y
      rw [e.apply_symm_apply, add_sub_cancel]
  exact IsImplicitSampleMap.of_univ hBij
    (fun ξ ↦ (hasFDerivAt_linearImplicitVecMap m₀ S_x S_b H h₀ b ξ).differentiableAt)
    (linearObsTargetVecF_linearImplicitVecMap_sub_phi m₀ hSx hSb H h₀ b)

end MultivariateLinear
end LinearObservation
end Papers.arxiv_1005_4002
end
end
