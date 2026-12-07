public section

namespace Papers.arxiv_2312_00730

open InnerProductGeometry

open scoped RealInnerProductSpace

section TokamakEquilibrium

open TauCeti.PDE InnerProductSpace

open scoped ContDiff Gradient

theorem exists_tokamak_offAxis_orthogonality_witness :
    let x₀ : E3 := (6 / 5 : ℝ) • EuclideanSpace.basisFun (Fin 3) ℝ 0
    let ψ := solovevFlux2 300 0 1 0
    let K : ℝ := 1 / 100
    cylRadius x₀ = 6 / 5 ∧ gradShafranovOp ψ (cylCoords x₀) = 300 * (6 / 5) ^ 2 ∧
      ∇ (axisymmetricScalarField ψ) x₀ ≠ 0 ∧ tokamakBField ψ 800 x₀ ≠ 0 ∧
      tokamakEField ψ K x₀ ≠ 0 ∧
      ⟪tokamakBField ψ 800 x₀, ∇ (axisymmetricScalarField ψ) x₀⟫ = 0 ∧
      ⟪tokamakEField ψ K x₀, tokamakBField ψ 800 x₀⟫ = 0 ∧
      pointwiseDiv (tokamakBField ψ 800) x₀ = 0 := by
  intro x₀ ψ K
  have hx0_coord : x₀ 0 = 6 / 5 := by simp [x₀, EuclideanSpace.basisFun_apply]
  have hx1_coord : x₀ 1 = 0 := by simp [x₀, EuclideanSpace.basisFun_apply]
  have hx2_coord : x₀ 2 = 0 := by simp [x₀, EuclideanSpace.basisFun_apply]
  have hrad : cylRadius x₀ = 6 / 5 := by
    rw [cylRadius_def, hx0_coord, hx1_coord, zero_pow two_ne_zero, add_zero,
      Real.sqrt_sq (by norm_num)]
  have hρ : cylRadius x₀ ≠ 0 := by rw [hrad]; norm_num
  have hdiff : DifferentiableAt ℝ ψ (cylCoords x₀) :=
    (contDiff_solovevFlux2 300 0 1 0).contDiffAt.differentiableAt (by simp)
  have hgrad_ne : ∇ (axisymmetricScalarField ψ) x₀ ≠ 0 := by
    rw [gradient_axisymmetricScalarField hρ hdiff]
    intro h0
    have hzr : ⟪cylBasisZ, cylBasisRho x₀⟫ = 0 := by rw [real_inner_comm, inner_cylBasisRho_z]
    have hd := congrArg (⟪·, cylBasisRho x₀⟫) h0
    rw [inner_zero_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_cylBasisRho_self hρ, hzr, mul_zero, add_zero, mul_one, cylCoords_apply, hrad,
      hx2_coord, partialRho_solovevFlux2] at hd
    norm_num at hd
  have hB_ne : tokamakBField ψ 800 x₀ ≠ 0 := by
    intro h0
    have hd := congrArg (⟪·, cylBasisPhi x₀⟫) h0
    rw [inner_zero_left, tokamakBField_def, axisymmetricPoloidalSwirlVelocity_def,
      inner_axisymmetricVecField_cylBasisPhi hρ, poloidalUPhi_def, cylCoords_apply, hrad] at hd
    norm_num at hd
  have hE_ne : tokamakEField ψ K x₀ ≠ 0 := by
    have hK : K ≠ 0 := by dsimp only [K]; norm_num
    rw [tokamakEField_eq_smul_grad hK hρ hdiff]
    have harg_pos : 0 < K * axisymmetricScalarField ψ x₀ := by
      rw [axisymmetricScalarField_apply, show ψ = solovevFlux2 300 0 1 0 from rfl,
        solovevFlux2_def, solovevFlux_def, hrad, hx2_coord]
      dsimp only [K]; norm_num
    have harg_lt : K * axisymmetricScalarField ψ x₀ < Real.pi / 2 := by
      rw [axisymmetricScalarField_apply, show ψ = solovevFlux2 300 0 1 0 from rfl,
        solovevFlux2_def, solovevFlux_def, hrad, hx2_coord]
      have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      dsimp only [K]; norm_num at *; linarith
    have hcos_pos : 0 < Real.cos (K * axisymmetricScalarField ψ x₀) :=
      Real.cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr (div_pos Real.pi_pos two_pos)).trans harg_pos,
        harg_lt⟩
    exact smul_ne_zero (mul_ne_zero (by norm_num) hcos_pos.ne') hgrad_ne
  obtain ⟨hgs, _, hBp, hEB, hdiv⟩ := solovevTokamak_properties 300 0 1 0 800 K hρ
  exact ⟨hrad, by simpa [cylCoords_apply, hrad, hx2_coord] using hgs, hgrad_ne, hB_ne, hE_ne, hBp,
    hEB, hdiv⟩

end TokamakEquilibrium
end Papers.arxiv_2312_00730
end
