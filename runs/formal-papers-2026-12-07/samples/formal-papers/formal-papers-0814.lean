@[expose] public section

namespace Papers.arxiv_2501_15342

open ComplexConjugate EuclideanGeometry Filter Function MeasureTheory Set TauCeti
  TauCeti.CircleSobolev

open scoped ContDiff RealInnerProductSpace Topology

local notation "E2" => EuclideanSpace ℝ (Fin 2)

local notation "PairFn" => (ℝ → ℝ) × (ℝ → ℝ)

local notation "rAng" => reconstructedAngle

local notation "sAnti" => surfaceAntideriv (E := ℝ)

local notation "sAdj" => surfaceAntiderivAdj (E := ℝ)

local notation "pIn" => surfacePairInner

local notation "Sob" => MemCircleSobolevPos

local notation "sGrad" => surfaceGrad

local notation "sLap" => surfaceLaplacian

local notation "sHelm" => surfaceHelmholtz

local notation "angT" => angleTangent

local notation "angN" => angleNormal

local notation "π" => Real.pi

local notation "iCongr" => intervalIntegral.integral_congr

local notation "iAdd" => intervalIntegral.integral_add

local notation "iSub" => intervalIntegral.integral_sub

local notation "iCMul" => intervalIntegral.integral_const_mul

local notation "iFTC" => intervalIntegral.integral_eq_sub_of_hasDerivAt

local notation "iNN" => intervalIntegral.integral_nonneg (μ := volume)

local notation "hDA_θ" => hasDerivAt_reconstructedAngle

local notation "hDA_D" => hasDerivAt_surfaceAntideriv (E := ℝ)

local notation "hDA_Da" => hasDerivAt_surfaceAntiderivAdj (E := ℝ)

local notation "pIn_comm" => surfacePairInner_comm

local notation "cGV" => constraintGradVec

local notation "cG₁" => constraintGrad₁

local notation "cG₂" => constraintGrad₂

local notation "cG₃" => constraintGrad₃

local notation "aTS" => admissibleTangentSpace

local notation "a3" => MemCircleSobolevPos.antideriv_three

local notation "qP" => quadPerturb

local notation "cHV" => constraintHessianVec

local notation "cH₃" => constraintHessian₃

local notation "cCon" => closureConstraint

local notation "e2i" => extrinsicToIntrinsic

local notation "e2iA" => extrinsicToIntrinsicAdj

theorem extrinsicToIntrinsicAdj_constraintGrad₃ {κ g : ℝ → ℝ} (hg_ne : ∀ s, g s ≠ 0) :
    e2iA κ g (cG₃ κ g) = 0 := by
  have hgk : (fun u ↦ g u * (cG₃ κ g).2 u) = κ :=
    funext fun u ↦ by simp [mul_div_cancel₀ _ (hg_ne u)]
  ext s
  · rw [extrinsicToIntrinsicAdj_fst_apply]; change sHelm κ g (fun _ ↦ 1) s + _ = 0
    rw [surfaceHelmholtz_def, surfaceLaplacian_def, funext (surfaceGrad_const g (1 : ℝ)),
      surfaceGrad_const, constraintGrad₃_snd_apply]; field_simp [hg_ne s]; ring
  · rw [extrinsicToIntrinsicAdj_snd_apply, hgk]; simp

end Papers.arxiv_2501_15342
end
