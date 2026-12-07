public section

namespace Papers.arxiv_2203_04267

open YoungDiagram

open scoped BigOperators Finset

@[simp]
theorem pairLen_phiStep (j : ℕ) (p : ℕ × YoungDiagram) :
    pairLen (phiStep j p) = pairLen p := by
  rcases p with ⟨k, la⟩
  by_cases hla : ¬ la.AvoidsFrobeniusTop (j + 2 * k)
  · obtain ⟨hd_pos, _⟩ := (not_avoidsFrobeniusTop_iff la (j + 2 * k)).mp hla
    have hd_le := frobeniusCritIdx_le_colLen_zero la (j + 2 * k)
    rw [phiStep_of_not_avoidsFrobeniusTop j k hla, pairLen_mk, pairLen_mk, phiCase1Diag_def,
      colLen_joinParts, colLen_zero_raiseCrit hla, colLen_zero_singlePart]
    omega
  · push Not at hla
    rcases k with _ | k
    · rw [phiStep_zero_of_avoidsFrobeniusTop j (by simpa using hla)]
    · have hla' : la.AvoidsFrobeniusTop (j + 2 * k + 2) := by
        simpa [show j + 2 * (k + 1) = j + 2 * k + 2 by omega] using hla
      have hla'' : la.AvoidsFrobeniusTop ((1 + (j + 2 * k)) + 1) := by
        simpa [show (1 + (j + 2 * k)) + 1 = j + 2 * k + 2 by omega] using hla'
      rw [phiStep_succ_of_avoidsFrobeniusTop j k hla', pairLen_mk, pairLen_mk, phiCase2Diag_def,
        colLen_joinParts, colLen_zero_lowerCrit hla'', colLen_zero_singlePart]
      omega

end Papers.arxiv_2203_04267
end
