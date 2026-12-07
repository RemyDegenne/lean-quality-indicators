public section

open Finset TauCeti UniformHypergraph

namespace Papers.arxiv_2604_10467

section DoubleCountingAndBounds

theorem linearExtremalNumber_crown_le_of_attains {r k n : ℕ}
    (hr : 2 ≤ r) (hk1 : 1 ≤ k) (hk : k ≤ r)
    {H : UniformHypergraph r (Fin n)} (hH : H.IsLinear)
    (hfree : ¬ (crownHypergraph r k hr hk).Embeds H)
    (hatt : #H.edges = linearExtremalNumber (crownHypergraph r k hr hk) n) :
    (linearExtremalNumber (crownHypergraph r k hr hk) n : ℝ) ≤
      (((k - 1) * (r - 1) + 1 : ℕ) : ℝ) *
        ((n - highDegCount H ((k - 1) * (r - 1) + 2) : ℕ) : ℝ) / (r : ℝ) := by
  rw [← hatt]
  simpa only [Fintype.card_fin] using card_edges_le_crown_bound hr hk1 hk hH hfree

end DoubleCountingAndBounds
end Papers.arxiv_2604_10467
end
