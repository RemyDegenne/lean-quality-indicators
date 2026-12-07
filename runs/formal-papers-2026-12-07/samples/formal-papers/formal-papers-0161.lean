public section

noncomputable section

namespace Papers.arxiv_2407_06661

open MeasureTheory Set Filter TopologicalSpace intervalIntegral

open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology

theorem exists_hilbertBasis_eigenvectors_starWeightedSymOperator {N : ℕ} (hN : 1 ≤ N)
    (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) (D : ℕ) {kMinus : ℝ} (hkM : 0 < kMinus) :
    ∃ (b : HilbertBasis ℕ ℝ (StarL2 L)) (eig : ℕ → ℝ),
      ∀ n : ℕ, ∃ h : b n ∈ (starWeightedSymOperator L hL D hkM).domain,
        starWeightedSymOperator L hL D hkM ⟨b n, h⟩ = eig n • b n := by
  have : SeparableSpace (StarL2 L) := separableSpace_starL2 L
  obtain ⟨R, hR, hcomp⟩ :=
    exists_isResolventAt_zero_isCompactOperator_starWeightedSymOperator hN L hL D hkM
  exact exists_hilbertBasis_nat_eigenvectors_of_isResolventAt
    (not_finiteDimensional_starL2 hN hL) (isFormalAdjoint_starWeightedSymOperator L hL D hkM)
    hR hcomp

end Papers.arxiv_2407_06661
end
end
