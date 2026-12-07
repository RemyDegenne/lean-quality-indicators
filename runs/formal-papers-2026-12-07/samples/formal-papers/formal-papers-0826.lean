public section

namespace Papers.arxiv_2309_04867

noncomputable section

section LowerBounds

theorem linfBetaU_pos {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    0 < linfBetaU θ :=
  lt_of_lt_of_le (pow_pos (linfBetaL_pos hθ) (pseudoPeriod θ)) (linfBetaL_pow_le_linfBetaU hθ)

end LowerBounds
end
end Papers.arxiv_2309_04867
end
