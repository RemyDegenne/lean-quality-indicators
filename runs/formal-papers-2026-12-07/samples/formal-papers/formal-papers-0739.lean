public section

namespace Papers.arxiv_2311_16724

section EigenspaceDecomposition

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem conj_half_one_add_eq_blockIdempotent {U : X →L[ℂ] X} (hU : U ^ 2 = 1) :
    (ContinuousLinearMap.equivEigenspaceProd U (involutive_of_sq_eq_one hU) :
      X →L[ℂ] _).comp
      (((1 / 2 : ℂ) • (1 + U)).comp ((ContinuousLinearMap.equivEigenspaceProd U
        (involutive_of_sq_eq_one hU)).symm : _ →L[ℂ] X)) =
      blockIdempotent (Module.End.eigenspace (U : Module.End ℂ X) 1)
        (Module.End.eigenspace (U : Module.End ℂ X) (-1)) := by
  set hUinv : Function.Involutive U := involutive_of_sq_eq_one hU
  set e := ContinuousLinearMap.equivEigenspaceProd U hUinv
  refine ContinuousLinearMap.ext fun ⟨x₁, x₂⟩ => ?_
  have hx1 : U (x₁ : X) = (x₁ : X) := by
    have hmem := x₁.property
    rw [Module.End.mem_eigenspace_iff] at hmem
    simpa using hmem
  have hx2 : U (x₂ : X) = -(x₂ : X) := by
    have hmem := x₂.property
    rw [Module.End.mem_eigenspace_iff] at hmem
    simpa using hmem
  have hstep :
      ((1 / 2 : ℂ) • (1 + U)) (e.symm (x₁, x₂)) = e.symm (x₁, 0) := by
    rw [ContinuousLinearMap.equivEigenspaceProd_symm_apply,
      ContinuousLinearMap.equivEigenspaceProd_symm_apply]
    have h1 : ((1 / 2 : ℂ) • (1 + U)) ((x₁ : X) + x₂) =
        (1 / 2 : ℂ) • (((x₁ : X) + x₂) + U ((x₁ : X) + x₂)) := rfl
    have hsum : ((x₁ : X) + x₂) + ((x₁ : X) + -x₂) = (2 : ℂ) • (x₁ : X) := by
      rw [add_add_add_comm, add_neg_cancel, add_zero, ← two_smul ℂ (x₁ : X)]
    rw [h1, map_add, hx1, hx2, hsum, smul_smul, ZeroMemClass.coe_zero, add_zero]
    norm_num
  calc
    ((e : X →L[ℂ] _).comp (((1 / 2 : ℂ) • (1 + U)).comp (e.symm : _ →L[ℂ] X))) (x₁, x₂)
        = e (((1 / 2 : ℂ) • (1 + U)) (e.symm (x₁, x₂))) := rfl
    _ = e (e.symm (x₁, 0)) := by rw [hstep]
    _ = blockIdempotent _ _ (x₁, x₂) := by
          rw [e.apply_symm_apply]; rfl

end EigenspaceDecomposition
end Papers.arxiv_2311_16724
end
