public section

namespace Dynamics

open Set Filter Topology Metric

section PersistenceCorollaries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem fenichel_criticalManifold_localPersistence_invariantSubmanifold
    {F : E → E} {M₀ K Ω Λ : Set E} {d r : ℕ}
    (hr : 1 ≤ r) (hΩ_open : IsOpen Ω) (hΛ_comp : IsCompact Λ) (hΛ_sub : Λ ⊆ Ω)
    (hF_smooth : ContDiffOn ℝ r F Ω)
    (hM₀_sub : IsCkSubmanifold r Set.univ M₀ d)
    (hM₀_nh : IsNormallyHyperbolicEquilSet F M₀ d)
    (hK_sub : K ⊆ M₀) (hK_comp : IsCompact K) (hK_int : K ⊆ interior Λ) :
    ∃ θ > (0 : ℝ), ∀ F' : E → E,
      ContDiffOn ℝ r F' Ω → IsC1CloseOn F F' Λ θ →
      ∃ M' K' : Set E,
        K' ⊆ M' ∧
        M' ⊆ interior Λ ∧
        IsCkInvariantSubmanifold r Ω M' d F' ∧
        IsLocallyFlowInvariantSet F' M' ∧
        IsCompact K' ∧
        Nonempty (SubspaceCkDiffeomorph r K K') ∧
        Nonempty (SubspaceC1Diffeomorph K K') := by
  obtain ⟨θ, hθ, hpers⟩ := fenichel_criticalManifold_localPersistence hr hΩ_open hΛ_comp hΛ_sub
    hF_smooth hM₀_sub hM₀_nh hK_sub hK_comp hK_int 1 zero_lt_one
  refine ⟨θ, hθ, fun F' hF' hclose ↦ ?_⟩
  obtain ⟨M', K', hdiff, hK'M', hM'_int, hM'_sub, hM'_loc, -, -⟩ := hpers F' hF' hclose
  have hM'_subΩ : M' ⊆ Ω := hM'_int.trans (interior_subset.trans hΛ_sub)
  have hF'1 : ContDiffOn ℝ 1 F' Ω := hF'.of_le (by exact_mod_cast hr)
  have hM'_sub_on : IsCkSubmanifold r Ω M' d := hM'_sub.of_subset_isOpen hΩ_open hM'_subΩ
  have hM'_inv : IsCkInvariantSubmanifold r Ω M' d F' :=
    hM'_loc.isCkInvariantSubmanifold_of_contDiffOn hM'_subΩ hF'1 hM'_sub_on
  exact ⟨M', K', hK'M', hM'_int, hM'_inv, hM'_loc, hdiff.isCompact_right hK_comp, ⟨hdiff⟩,
    ⟨hdiff.toSubspaceC1Diffeomorph (by exact_mod_cast hr)⟩⟩

end PersistenceCorollaries
end Dynamics
end
