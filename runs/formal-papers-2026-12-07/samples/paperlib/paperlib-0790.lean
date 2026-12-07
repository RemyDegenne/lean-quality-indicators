@[expose] public section

open Filter Topology PaperLib.Quaternion

open scoped Quaternion RealInnerProductSpace

namespace Quaternion

section SliceExtension

theorem isLeftSliceRegularOn_sliceExtend {U : Set ℍ} (hsym : IsAxiallySymmetric U)
    {I : ℍ} (hI : I ∈ imaginaryUnitSphere) {φ : ℂ → ℍ}
    (hφ : ∀ z ∈ slicePreimage I U,
      DifferentiableAt ℝ φ z ∧ fderiv ℝ φ z 1 + I * fderiv ℝ φ z Complex.I = 0) :
    IsLeftSliceRegularOn (sliceExtend I φ) U := by
  intro K hK w hw
  have hwI : w ∈ slicePreimage I U := (slicePreimage_eq_of_isAxiallySymmetric hsym hK hI) ▸ hw
  have hswI : star w ∈ slicePreimage I U := (star_mem_slicePreimage_iff hsym hI).mpr hwI
  have hb₁ : HasFDerivAt φ (sliceRightMulCLM I (fderiv ℝ φ w 1)) w :=
    hasFDerivAt_sliceRightMulCLM_of_cullen hI (hφ w hwI).1 (hφ w hwI).2
  have hb₂ : HasFDerivAt φ (sliceRightMulCLM I (fderiv ℝ φ (star w) 1)) (star w) :=
    hasFDerivAt_sliceRightMulCLM_of_cullen hI (hφ (star w) hswI).1 (hφ (star w) hswI).2
  set ψ : ℂ → ℍ := fun u ↦ φ (star u)
  set Lφ : ℂ →L[ℝ] ℍ := sliceRightMulCLM I (fderiv ℝ φ w 1)
  set Lψ : ℂ →L[ℝ] ℍ :=
    (sliceRightMulCLM I (fderiv ℝ φ (star w) 1)).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have hψ_fd : HasFDerivAt ψ Lψ w := HasFDerivAt.comp w hb₂ Complex.conjCLE.hasFDerivAt
  have hα_fd : HasFDerivAt (fun u ↦ (2⁻¹ : ℝ) • (φ u + ψ u)) ((2⁻¹ : ℝ) • (Lφ + Lψ)) w :=
    (hb₁.add hψ_fd).const_smul (2⁻¹ : ℝ)
  have hβ_fd : HasFDerivAt (fun u ↦ (2⁻¹ : ℝ) • (K * (I * (ψ u - φ u))))
      ((2⁻¹ : ℝ) • ((ContinuousLinearMap.mul ℝ ℍ K).comp
        ((ContinuousLinearMap.mul ℝ ℍ I).comp (Lψ - Lφ)))) w := by
    have hsub : HasFDerivAt (fun u ↦ ψ u - φ u) (Lψ - Lφ) w := hψ_fd.sub hb₁
    have hIsub := (ContinuousLinearMap.mul ℝ ℍ I).hasFDerivAt.comp w hsub
    have hKIsub := (ContinuousLinearMap.mul ℝ ℍ K).hasFDerivAt.comp w hIsub
    exact hKIsub.const_smul (2⁻¹ : ℝ)
  set LK : ℂ →L[ℝ] ℍ :=
    (2⁻¹ : ℝ) • (Lφ + Lψ) +
      (2⁻¹ : ℝ) • ((ContinuousLinearMap.mul ℝ ℍ K).comp
        ((ContinuousLinearMap.mul ℝ ℍ I).comp (Lψ - Lφ)))
  have hsum_fd : HasFDerivAt
      (fun u : ℂ ↦ (2⁻¹ : ℝ) • (φ u + ψ u) + (2⁻¹ : ℝ) • (K * (I * (ψ u - φ u)))) LK w :=
    hα_fd.add hβ_fd
  have hII : I * I = -1 := mul_self_eq_neg_one_of_mem_imaginaryUnitSphere hI
  have hKK : K * K = -1 := mul_self_eq_neg_one_of_mem_imaginaryUnitSphere hK
  have hLK_eq : LK = sliceRightMulCLM K (LK 1) := by
    refine ext_clm_complex_real (by simp) ?_
    simp only [LK, Lφ, Lψ, add_apply, smul_apply, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.mul_apply', ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
      map_one, Complex.conj_I, sliceRightMulCLM_apply, sliceEmbed_one, sliceEmbed_neg,
      sliceEmbed_I, one_mul, neg_mul]
    simp only [mul_add, mul_smul_comm, mul_sub, mul_neg, neg_mul, ← mul_assoc, hII, hKK,
      one_mul, neg_neg, sub_neg_eq_add, ← smul_add]
    exact congrArg ((2⁻¹ : ℝ) • ·) (by abel)
  exact ⟨LK 1, hasLeftSliceDerivAt_iff.mpr (hLK_eq ▸
    hsum_fd.congr_of_eventuallyEq (Eventually.of_forall fun u ↦
      sliceExtend_sliceEmbed_eq I φ hK u))⟩

end SliceExtension
end Quaternion
end
