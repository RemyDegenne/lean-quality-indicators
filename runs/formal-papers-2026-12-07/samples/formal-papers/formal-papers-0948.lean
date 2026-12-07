@[expose] public section

namespace Papers.arxiv_2111_01580

open Filter Set Topology

open scoped InnerProductSpace RealInnerProductSpace

theorem isAlphaAxialHyperbolicHarmonicPotentialOn_of_axialSymm {α : ℝ}
    {h : EuclideanSpace ℝ (Fin 4) → ℝ} {Λ : Set (EuclideanSpace ℝ (Fin 4))}
    (hh : IsAlphaHyperbolicHarmonicPotentialOn α h Λ)
    (hax : ∀ x ∈ Λ, IsAxialSymmAt (gradient h) x) :
    IsAlphaAxialHyperbolicHarmonicPotentialOn α h Λ := by
  refine ⟨hh.1, hh.2.1, fun x hx ↦ ?_⟩
  obtain ⟨hx3, hw⟩ := hh.2.2 x hx
  have hsym := hax x hx
  change gradient h x 1 * x 2 = gradient h x 2 * x 1 ∧
    gradient h x 1 * x 3 = gradient h x 3 * x 1 ∧
    gradient h x 2 * x 3 = gradient h x 3 * x 2 at hsym
  rw [← partialDeriv_eq_gradient h x 1, ← partialDeriv_eq_gradient h x 2,
    ← partialDeriv_eq_gradient h x 3] at hsym
  refine ⟨cylRho_pos_of_three_pos hx3,
    isAxialWeinsteinHarmonicAt_of_weinstein_of_axialSymm hx3 hw ?_ ?_⟩
  · linarith [hsym.2.1]
  · linarith [hsym.2.2]

end Papers.arxiv_2111_01580
end
