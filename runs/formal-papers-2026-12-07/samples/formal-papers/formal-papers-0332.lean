public section

noncomputable section

namespace Papers.arxiv_2005_10878

open Matrix Submodule

open scoped InnerProductSpace Matrix.Norms.L2Operator

section PrincipalBasis

theorem exists_isPrincipalAlignedBasis {n r r' : ℕ}
    (U U_tilde : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hU : Module.finrank ℝ U = r) (hUt : Module.finrank ℝ U_tilde = r') (hr : r ≤ r') :
    ∃ U_prior : Matrix (Fin n) (Fin r') ℝ, IsPrincipalAlignedBasis r U U_tilde U_prior := by
  classical
  let S : U →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := (U.sinThetaEmbedding U_tilde).toLinearMap
  have hS_sv : S.singularValues = U.principalSines U_tilde :=
    Submodule.singularValues_sinThetaEmbedding U U_tilde
  let bU : OrthonormalBasis (Fin r) ℝ U := S.rightSingularBasis.reindex (finCongr hU)
  let u : Fin r → EuclideanSpace ℝ (Fin n) := fun i ↦ (bU i : EuclideanSpace ℝ (Fin n))
  let U_true : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun l i ↦ (u i).ofLp l
  let θ : Fin r → ℝ := fun i ↦ U.principalAngles U_tilde i.1
  let p : Fin r → U_tilde := fun i ↦
    ⟨U_tilde.starProjection (u i), U_tilde.starProjection_apply_mem (u i)⟩
  have hp_inner : ∀ i m : Fin r,
      ⟪p i, p m⟫_ℝ = if i = m then Real.cos (θ i) ^ 2 else 0 := by
    intro i m
    let i₀ : Fin (Module.finrank ℝ U) := (finCongr hU).symm i
    let m₀ : Fin (Module.finrank ℝ U) := (finCongr hU).symm m
    have hbU_i : bU i = S.rightSingularBasis i₀ := by simp [bU, i₀]
    have hbU_m : bU m = S.rightSingularBasis m₀ := by simp [bU, m₀]
    have hSu_i : U_tildeᗮ.starProjection (u i) = S (S.rightSingularBasis i₀) := by
      rw [← hbU_i]
      exact (Submodule.sinThetaEmbedding_apply U U_tilde (bU i)).symm
    have hSu_m : U_tildeᗮ.starProjection (u m) = S (S.rightSingularBasis m₀) := by
      rw [← hbU_m]
      exact (Submodule.sinThetaEmbedding_apply U U_tilde (bU m)).symm
    have hsplit_i := (starProjection_add_orthogonal_apply U_tilde (u i)).symm
    have hsplit_m := (starProjection_add_orthogonal_apply U_tilde (u m)).symm
    have horth1 : ⟪U_tilde.starProjection (u i), U_tildeᗮ.starProjection (u m)⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (U_tilde.starProjection_apply_mem _)
        (U_tildeᗮ.starProjection_apply_mem _)
    have horth2 : ⟪U_tildeᗮ.starProjection (u i), U_tilde.starProjection (u m)⟫_ℝ = 0 :=
      Submodule.inner_left_of_mem_orthogonal (U_tilde.starProjection_apply_mem _)
        (U_tildeᗮ.starProjection_apply_mem _)
    have huu : ⟪u i, u m⟫_ℝ = if i = m then 1 else 0 := bU.inner_eq_ite i m
    have hSS : ⟪S (S.rightSingularBasis i₀), S (S.rightSingularBasis m₀)⟫_ℝ =
        S.singularValues i₀ ^ 2 * (if i = m then 1 else 0) := by
      rw [LinearMap.inner_apply_rightSingularBasis, S.rightSingularBasis.inner_eq_ite]
      have him : (i₀ = m₀) ↔ (i = m) := (finCongr hU).symm.injective.eq_iff
      simp [him]
    have hsv_eq : S.singularValues i₀ = Real.sin (θ i) := by
      have hi₀ : (i₀ : ℕ) = i.1 := rfl
      rw [hi₀, hS_sv, ← Submodule.sin_principalAngles]
    have hpyth : ⟪u i, u m⟫_ℝ =
        ⟪p i, p m⟫_ℝ + ⟪S (S.rightSingularBasis i₀), S (S.rightSingularBasis m₀)⟫_ℝ := by
      have h1 : ⟪(p i : EuclideanSpace ℝ (Fin n)), (p m : EuclideanSpace ℝ (Fin n))⟫_ℝ =
          ⟪p i, p m⟫_ℝ := rfl
      conv_lhs => rw [hsplit_i, hsplit_m]
      rw [inner_add_left, inner_add_right, inner_add_right, horth1, horth2, hSu_i, hSu_m, ← h1]
      ring
    rw [huu, hSS, hsv_eq] at hpyth
    by_cases him : i = m
    · subst him
      simp only [↓reduceIte] at hpyth ⊢
      linarith [Real.cos_sq_add_sin_sq (θ i)]
    · simp only [him, ↓reduceIte, mul_zero] at hpyth ⊢
      linarith
  let s : Set (Fin r') := {j : Fin r' | ∃ hj : j.1 < r, Real.cos (θ ⟨j.1, hj⟩) ≠ 0}
  let v : Fin r' → U_tilde := fun j ↦
    if hj : j.1 < r then (Real.cos (θ ⟨j.1, hj⟩))⁻¹ • p ⟨j.1, hj⟩ else 0
  have hv_orth : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨j₁, hj₁, hcos₁⟩ ⟨j₂, hj₂, hcos₂⟩
    simp only [Set.domRestrict_apply, v, hj₁, hj₂, ↓reduceDIte, Subtype.mk.injEq, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, hp_inner, Fin.ext_iff]
    by_cases h12 : j₁.1 = j₂.1
    · have hj_eq : j₁ = j₂ := Fin.ext h12
      subst hj_eq
      simp only [↓reduceIte]
      field_simp [hcos₁]
    · simp [h12]
  have hcard : Module.finrank ℝ U_tilde = Fintype.card (Fin r') := by simp [hUt]
  obtain ⟨bUt, hbUt⟩ := hv_orth.exists_orthonormalBasis_extension_of_card_eq hcard
  let U_prior : Matrix (Fin n) (Fin r') ℝ :=
    Matrix.of fun l j ↦ (bUt j : EuclideanSpace ℝ (Fin n)).ofLp l
  refine ⟨U_prior, ?_⟩
  rw [isPrincipalAlignedBasis_def]
  refine ⟨hr, matrix_of_orthonormalBasis_isOrthonormalCols bUt,
    colSubspace_matrix_of_orthonormalBasis bUt, U_true,
    matrix_of_orthonormalBasis_isOrthonormalCols bU,
    colSubspace_matrix_of_orthonormalBasis bU, fun i j ↦ ?_⟩
  rw [← inner_cols_eq_transpose_mul_apply]
  have hcol_u : (WithLp.toLp 2 fun l ↦ U_true l i) = u i := by
    ext l
    simp [U_true]
  have hcol_up : (WithLp.toLp 2 fun l ↦ U_prior l j) = (bUt j : EuclideanSpace ℝ (Fin n)) := by
    ext l
    simp [U_prior]
  rw [hcol_u, hcol_up]
  have hproj : ⟪u i, (bUt j : EuclideanSpace ℝ (Fin n))⟫_ℝ = ⟪p i, bUt j⟫_ℝ := by
    have hsplit := (starProjection_add_orthogonal_apply U_tilde (u i)).symm
    have horth : ⟪U_tildeᗮ.starProjection (u i), (bUt j : EuclideanSpace ℝ (Fin n))⟫_ℝ = 0 :=
      Submodule.inner_left_of_mem_orthogonal (bUt j).2 (U_tildeᗮ.starProjection_apply_mem _)
    conv_lhs => rw [hsplit]
    rw [inner_add_left, horth, add_zero]
    rfl
  rw [hproj]
  by_cases hcos0 : Real.cos (θ i) = 0
  · have hp0 : p i = 0 := by
      have hsq : ‖p i‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, hp_inner i i]
        simp [hcos0]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    rw [hp0, inner_zero_left]
    change (0 : ℝ) = if i.1 = j.1 then Real.cos (θ i) else 0
    rw [hcos0, ite_self]
  · let i' : Fin r' := ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩
    have hi'_mem : i' ∈ s := ⟨i.2, hcos0⟩
    have hb_eq : bUt i' = (Real.cos (θ i))⁻¹ • p i := by
      simpa [v, i', i.2] using hbUt i' hi'_mem
    have hp_eq : p i = Real.cos (θ i) • bUt i' := by
      rw [hb_eq, smul_smul, mul_inv_cancel₀ hcos0, one_smul]
    rw [hp_eq, inner_smul_left, RCLike.conj_to_real, bUt.inner_eq_ite]
    have hij : (i' = j) ↔ (i.1 = j.1) := by simp [i', Fin.ext_iff]
    simp only [hij]
    change Real.cos (θ i) * (if i.1 = j.1 then 1 else 0) =
      if i.1 = j.1 then Real.cos (θ i) else 0
    split_ifs <;> ring

end PrincipalBasis
end Papers.arxiv_2005_10878
end
end
