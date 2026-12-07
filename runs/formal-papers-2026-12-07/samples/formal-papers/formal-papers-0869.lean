public section

namespace Papers.arxiv_2601_07862

open Filter Matrix PaperLib Topology

open scoped Matrix

section CompleteQuotientsProof

theorem cfErr_geom_ratio_eq_conj {ξ : ℝ} {N : ℕ} (h : Real.IsPurelyPeriodicWith ξ N)
    (hqi : Real.IsQuadraticIrrational ξ) {ρ : ℝ}
    (hgeom : ∀ m : ℕ, cfErr ξ (m * N : ℕ) = cfErr ξ 0 * ρ ^ m) :
    let u := (cfDenZ ξ ((N : ℤ) - 1) : ℝ) * ξ + (cfDenZ ξ ((N : ℤ) - 2) : ℝ)
    let uConj := (cfDenZ ξ ((N : ℤ) - 1) : ℝ) * hqi.conj + (cfDenZ ξ ((N : ℤ) - 2) : ℝ)
    ρ = (-1 : ℝ) ^ N / u ∧ u = Real.periodUnit ξ N ∧ ρ = uConj := by
  dsimp only
  have hρ := cfErr_geom_ratio_eq h hgeom
  have hu_eq : Real.periodUnit ξ N =
      (cfDenZ ξ ((N : ℤ) - 1) : ℝ) * ξ + (cfDenZ ξ ((N : ℤ) - 2) : ℝ) :=
    periodUnit_eq_cfDenZ (ξ := ξ) h.period_pos
  have hu_ne : Real.periodUnit ξ N ≠ 0 := (zero_lt_one.trans (Real.one_lt_periodUnit h)).ne'
  obtain ⟨hprod, _, _⟩ := lemma1_periodUnit_conj h hqi
  refine ⟨?_, hu_eq.symm, ?_⟩
  · rw [hρ, hu_eq]
  · rw [hρ, div_eq_iff hu_ne, mul_comm]
    exact hprod.symm

end CompleteQuotientsProof
end Papers.arxiv_2601_07862
end
