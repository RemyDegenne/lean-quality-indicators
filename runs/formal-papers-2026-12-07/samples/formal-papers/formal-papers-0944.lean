public section

open scoped InnerProductSpace

namespace Papers.arxiv_2609_18342

section ShiftedVertices

section LinearMinimization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem le_minLinearScore_shiftedVertices_iff_forall_mem {K : Set E} (hK : Convex.IsPolytope K)
    {x_star : E} (hx_star : x_star ∈ K) {c : E} {c_T : vectorSpan ℝ K}
    (hc : ∀ u : vectorSpan ℝ K, ⟪c_T, u⟫_ℝ = ⟪c, (u : E)⟫_ℝ) {a : ℝ} :
    a ≤ minLinearScore (shiftedVertices hK hx_star) c_T ↔
      ∀ s ∈ K, a ≤ ⟪c, s - x_star⟫_ℝ := by
  refine ⟨fun h s hs ↦ h.trans (minLinearScore_shiftedVertices_le_inner_sub hK hx_star hc hs),
    fun h ↦ (le_minLinearScore_iff (shiftedVertices_nonempty hK hx_star)).mpr fun u hu ↦ ?_⟩
  rw [hc u]
  simpa [add_sub_cancel_right] using h ((u : E) + x_star) (coe_add_mem_of_mem_shiftedVertices hu)

end LinearMinimization
end ShiftedVertices
end Papers.arxiv_2609_18342
end
