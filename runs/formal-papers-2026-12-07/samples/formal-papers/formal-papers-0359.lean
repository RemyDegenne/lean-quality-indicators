public section

open Filter Set Topology

open scoped ENNReal Topology

namespace Papers.arxiv_2102_12170

section HilbertSpaceTransport

theorem recurrentCounterexampleCLM_hyperplane_not_isRecurrentOperator :
    ∀ hinv : ∀ x ∈ LinearMap.ker recurrentCounterexampleDual.toLinearMap,
      ((1 : ℂ)⁻¹ • recurrentCounterexampleCLM) x ∈
        LinearMap.ker recurrentCounterexampleDual.toLinearMap,
      ¬ IsRecurrentOperator
        (((1 : ℂ)⁻¹ • recurrentCounterexampleCLM).restrict hinv) := by
  intro hinv hrec
  let X₀ := LinearMap.ker recurrentCounterexampleDual.toLinearMap
  have hzero_mem : ∀ p : H2 × ℂ, equivH2 (0, p) ∈ X₀ := fun p ↦ by
    simp [X₀, LinearMap.mem_ker, recurrentCounterexampleDual]
  let φ_to : (H2 × ℂ) →L[ℂ] X₀ :=
    { toFun := fun p ↦ ⟨equivH2 (0, p), hzero_mem p⟩
      map_add' := fun p q ↦ Subtype.ext (by simp [← map_add])
      map_smul' := fun a p ↦ Subtype.ext (by simp [← map_smul])
      cont :=
        (equivH2.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _ }
  let φ_inv : X₀ →L[ℂ] (H2 × ℂ) :=
    { toFun := fun w ↦ (equivH2.symm (w : H2)).2
      map_add' := fun u v ↦ by simp [map_add]
      map_smul' := fun a u ↦ by simp [map_smul]
      cont :=
        continuous_snd.comp (equivH2.symm.continuous.comp continuous_subtype_val) }
  let iso : (H2 × ℂ) ≃L[ℂ] X₀ :=
    { toFun := φ_to
      invFun := φ_inv
      left_inv := fun p ↦ by simp [φ_to, φ_inv]
      right_inv := fun ⟨w, hw⟩ ↦ by
        refine Subtype.ext ?_
        have hw1 : (equivH2.symm w).1 = 0 := by
          simpa [X₀, LinearMap.mem_ker, recurrentCounterexampleDual] using hw
        calc equivH2 (0, (equivH2.symm w).2)
            = equivH2 ((equivH2.symm w).1, (equivH2.symm w).2) := by rw [hw1]
          _ = w := equivH2.apply_symm_apply w
      map_add' := φ_to.map_add
      map_smul' := φ_to.map_smul
      continuous_toFun := φ_to.continuous
      continuous_invFun := φ_inv.continuous }
  have hconj : ∀ p : H2 × ℂ,
      iso.symm (((((1 : ℂ)⁻¹ • recurrentCounterexampleCLM).restrict hinv)) (iso p)) =
        nonRecRestrictOp p := fun ⟨h, t⟩ ↦ by
    change (equivH2.symm ((1 : ℂ)⁻¹ • recurrentCounterexampleCLM (equivH2 (0, h, t)))).2 =
      nonRecRestrictOp (h, t)
    simp only [inv_one, one_smul, recurrentCounterexampleCLM, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
    simp [modelS_apply, nonRecRestrictOp]
  exact not_isRecurrentOperator_nonRecRestrictOp
    (isRecurrentOperator_of_conjugate iso.symm
      (fun w ↦ by
        have := hconj (iso.symm w)
        simpa only [ContinuousLinearEquiv.apply_symm_apply] using this.symm) hrec)

end HilbertSpaceTransport
end Papers.arxiv_2102_12170
end
