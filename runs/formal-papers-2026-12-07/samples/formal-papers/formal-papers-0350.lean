public section

namespace Papers.arxiv_2606_25854

open Set Finset

open scoped RealInnerProductSpace

theorem steiner_covering_minicenter_steinerPoints_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {d : ℕ} (v : Fin (d + 1) → E)
    (c₀ : E) {δ : ℝ} (hδ : 0 ≤ δ) (hv : ∀ i, ‖v i - c₀‖ ≤ δ)
    {y : E} (hy : y ∈ convexHull ℝ (Set.range v)) :
    ∃ x ∈ Set.range v ∪ euclideanSteinerPoints .minicenter v,
      ‖x - y‖ ≤ coveringAlpha .minicenter d * δ := by
  rw [euclideanSteinerPoints_minicenter, coveringAlpha_minicenter]
  exact steiner_covering_minicenter_ball v c₀ hδ hv hy

end Papers.arxiv_2606_25854
end
