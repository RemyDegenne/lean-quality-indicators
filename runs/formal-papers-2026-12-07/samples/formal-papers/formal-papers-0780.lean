namespace Papers.arxiv_2403_10938

open Filter Set Topology

public section

noncomputable section

theorem ns_existsUnique_globalForward {eC eD : ℝ} (heC1 : eC < 1) (heD1 : 1 ≤ eD)
    {R₀' x₀ : ℝ} (h₀ : (R₀', x₀) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    ∃ γ : ℝ → ℝ × ℝ, γ 0 = (R₀', x₀) ∧
      (∀ t ∈ Ici (0 : ℝ),
        γ t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧ HasDerivAt γ (nsVectorField eC eD (γ t)) t) ∧
      ∀ δ : ℝ → ℝ × ℝ, δ 0 = (R₀', x₀) →
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt δ (nsVectorField eC eD (δ t)) (Ici 0) t) →
        EqOn δ γ (Ici 0) := by
  obtain ⟨γ, hγ0, hγ_sol, huniq⟩ := ODE.existsUnique_globalForward_of_compactTrapping
    isOpen_univ (nsVectorField_contDiff eC eD).contDiffOn (mem_univ (R₀', x₀))
    (isCompact_Icc.prod isCompact_Icc) (subset_univ _)
    (fun T γ _ hγ0' hγ' t ht ↦
      ns_box_invariant heC1 heD1 (hγ0' ▸ h₀) (fun s hs ↦ (hγ' s hs).2) t ht)
  exact ⟨γ, hγ0, fun t ht ↦ ⟨(hγ_sol t ht).2.1, (hγ_sol t ht).2.2⟩,
    fun δ hδ0 hδ ↦ huniq δ hδ0 (fun t ht ↦ ⟨mem_univ _, hδ t ht⟩)⟩

end
end
end Papers.arxiv_2403_10938
