namespace Papers.arxiv_2511_05003

open QuantumInformation

open scoped Matrix ComplexOrder

public section

theorem isSteeringBreakingAB_iff_exists_ne_zero {μ : Type*} [Fintype μ] [DecidableEq μ]
    (φ : GaussianChannel μ) :
    IsSteeringBreakingAB φ ↔ ∃ r : ℝ, r ≠ 0 ∧ IsUnsteerableAB (choiSqueezedState φ r) :=
  ⟨fun h ↦ ⟨1, one_ne_zero, isUnsteerableAB_choi_of_isSteeringBreakingAB h 1⟩,
    fun ⟨_, hr, h⟩ ↦ (isSteeringBreakingAB_iff φ).mpr (posSemidef_sub_I_of_choi_AB hr h)⟩

end
end Papers.arxiv_2511_05003
