@[expose] public section

open Filter Finset Real

open scoped ENNReal Topology

namespace EuclideanSpace

section Subgradient

variable {α : Type*} {ι : α → Type*} [Fintype α] [∀ j, Fintype (ι j)]

theorem blockLpNorm_top_ge_add_inner_blockTopSubgrad [DecidableEq α]
    {x : EuclideanSpace ℝ (Σ j : α, ι j)} (hx : x ≠ 0) {j₀ : α}
    (hj₀ : ‖blockSlice x j₀‖ = blockLpNorm x ⊤)
    (y : EuclideanSpace ℝ (Σ j : α, ι j)) :
    blockLpNorm y ⊤ ≥ blockLpNorm x ⊤ + inner ℝ (blockTopSubgrad x j₀) (y - x) := by
  have htop_pos : 0 < ‖blockSlice x j₀‖ := by
    rw [hj₀]
    exact (blockLpNorm_pos_iff (by simp) x).mpr hx
  have hslice_sub : blockSlice (blockTopSubgrad x j₀) j₀ =
      (1 / ‖blockSlice x j₀‖) • blockSlice x j₀ := by
    ext i; simp [blockSlice_apply]
  have hslice_ne : ∀ j ≠ j₀, blockSlice (blockTopSubgrad x j₀) j = 0 := by
    intro j hj
    ext i; simp [hj]
  have hinner_self : inner ℝ (blockTopSubgrad x j₀) x = blockLpNorm x ⊤ := by
    rw [inner_eq_sum_inner_blockSlice, Finset.sum_eq_single j₀]
    · rw [hslice_sub, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        one_div_mul_eq_div, sq, mul_div_cancel_right₀ _ htop_pos.ne', hj₀]
    · intro j _ hj
      rw [hslice_ne j hj, inner_zero_left]
    · intro hnot
      exact (hnot (Finset.mem_univ j₀)).elim
  have hinner_y : inner ℝ (blockTopSubgrad x j₀) y ≤ blockLpNorm y ⊤ := by
    rw [inner_eq_sum_inner_blockSlice, Finset.sum_eq_single j₀]
    · rw [hslice_sub, inner_smul_left, RCLike.conj_to_real]
      calc (1 / ‖blockSlice x j₀‖) * inner ℝ (blockSlice x j₀) (blockSlice y j₀)
          ≤ (1 / ‖blockSlice x j₀‖) * (‖blockSlice x j₀‖ * ‖blockSlice y j₀‖) := by
            gcongr
            exact real_inner_le_norm _ _
        _ = ‖blockSlice y j₀‖ := by
            rw [← mul_assoc, one_div_mul_cancel htop_pos.ne', one_mul]
        _ ≤ blockLpNorm y ⊤ := norm_blockSlice_le_blockLpNorm (by simp) y j₀
    · intro j _ hj
      rw [hslice_ne j hj, inner_zero_left]
    · intro hnot
      exact (hnot (Finset.mem_univ j₀)).elim
  rw [inner_sub_right, hinner_self]
  linarith

end Subgradient
end EuclideanSpace
end
