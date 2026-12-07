@[expose] public section

namespace Matrix

section RealControllabilityGramian

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

theorem range_controllabilityGramian_eq_reachableSubmoduleUpTo (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (N : ℕ) :
    LinearMap.range (controllabilityGramian A B N).mulVecLin = reachableSubmoduleUpTo A B N := by
  let S := reachableSubmoduleUpTo A B N
  let W := controllabilityGramian A B N
  have hWS : LinearMap.range W.mulVecLin ≤ S :=
    range_controllabilityGramian_le_reachableSubmoduleUpTo A B N
  refine le_antisymm hWS fun y hy ↦ ?_
  let f : S →ₗ[ℝ] S :=
    (W.mulVecLin.comp S.subtype).codRestrict S fun z ↦ hWS (LinearMap.mem_range_self _ z.1)
  have hfinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    have horth :=
      (controllabilityGramian_mulVec_eq_zero_iff_forall_dotProduct_eq_zero.mp
        (congrArg Subtype.val hz)) z.1 z.2
    exact Subtype.ext (dotProduct_self_eq_zero.mp horth)
  obtain ⟨z, hz⟩ := LinearMap.injective_iff_surjective.mp hfinj ⟨y, hy⟩
  exact ⟨z.1, congrArg Subtype.val hz⟩

end RealControllabilityGramian
end Matrix
end
