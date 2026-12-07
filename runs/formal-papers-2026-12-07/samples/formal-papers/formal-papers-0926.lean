public section

namespace Papers.arxiv_2212_00745

open SimpleGraph

section BasisSeparation

theorem a_ne_b {M : ℕ} {N : ℝ} {a b : Fin M → ℝ}
    (hli : LinearIndependent ℚ (Fin.cons N a : Fin (M + 1) → ℝ))
    (hb : ∀ i, b i = N - a i) (i j : Fin M) : a i ≠ b j := by
  intro heq
  by_cases hij : i = j
  · subst hij
    exact mem_range_ab_ne_half_N hli hb (Or.inl ⟨i, rfl⟩) (by linarith [hb i])
  · exact unique_idx_coeff_zero_contradiction hli hb ![i, j] ![a i, b j]
      (fun m ↦ by fin_cases m <;> simp) ![1, -1] 0
      (by simp only [Fin.sum_univ_two]; norm_num; linarith)
      (k₀ := 0) (by decide) fun m hm ↦ by fin_cases m <;> simp_all

end BasisSeparation
end Papers.arxiv_2212_00745
end
