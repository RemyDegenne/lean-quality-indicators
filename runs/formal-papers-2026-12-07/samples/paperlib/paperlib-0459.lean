@[expose] public section

open scoped NonUnitalAlgEquiv

namespace CommJordan

section Witnesses

theorem exists_actions_not_isMatchedPair_rat :
    ∃ (actR : ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ) (actL : ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ),
      IsRightAction actR ∧ IsLeftAction actL ∧ ¬ IsMatchedPair actR actL := by
  let actR : ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ :=
    LinearMap.mk₂ ℚ (fun x a ↦ 2 * x * a)
      (fun _ _ _ ↦ by ring) (fun _ _ _ ↦ by ring) (fun _ _ _ ↦ by ring) (fun _ _ _ ↦ by ring)
  have hR : IsRightAction actR := fun x a ↦ by simp [actR]; ring
  refine ⟨actR, 0, hR, isLeftAction_zero, fun hMP ↦ ?_⟩
  have h3 := hMP.mp3 1 1 1
  simp [actR] at h3
  norm_num at h3

end Witnesses
end CommJordan
end
