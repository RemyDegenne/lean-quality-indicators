@[expose] public section

noncomputable section

open Filter MeasureTheory Set

open scoped BigOperators ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2506_16930

section AlternatingHarmonicPiecewise

theorem altHarmonicSum_mem_Icc {n : ℕ} (hn : 1 ≤ n) :
    altHarmonicSum n ∈ Set.Icc (1 / 2 : ℝ) 1 := by
  have hpair : ∀ m : ℕ, 1 / 2 ≤ altHarmonicSum (2 * m + 2) ∧ altHarmonicSum (2 * m + 1) ≤ 1 := by
    intro m
    induction m with
    | zero =>
      simp only [mul_zero, zero_add, altHarmonicSum_two, altHarmonicSum_one]
      exact ⟨le_rfl, le_rfl⟩
    | succ m ih =>
      refine ⟨?_, ?_⟩
      · have hstep := altHarmonicSum_add_two_sub (2 * m + 2)
        rw [Even.neg_one_pow ⟨m + 1, by ring⟩] at hstep
        have hpos :
            0 ≤ (1 : ℝ) / ((((2 * m + 2 : ℕ) : ℝ) + 1) * (((2 * m + 2 : ℕ) : ℝ) + 2)) := by
          positivity
        rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 2 by ring]
        linarith [ih.1]
      · have hstep := altHarmonicSum_add_two_sub (2 * m + 1)
        rw [Odd.neg_one_pow ⟨m, rfl⟩] at hstep
        have hneg : (-1 : ℝ) / ((((2 * m + 1 : ℕ) : ℝ) + 1) * (((2 * m + 1 : ℕ) : ℝ) + 2)) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
        rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring]
        linarith [ih.2]
  have hgap : ∀ k : ℕ, altHarmonicSum (2 * k + 2) ≤ altHarmonicSum (2 * k + 1) := by
    intro k
    have hdiff := altHarmonicSum_succ_sub (2 * k + 1)
    rw [Odd.neg_one_pow ⟨k, rfl⟩] at hdiff
    have hneg : (-1 : ℝ) / (((2 * k + 1 : ℕ) : ℝ) + 1) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
    linarith
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [show k + 1 + (k + 1) = 2 * k + 2 by ring]
    exact ⟨(hpair k).1, (hgap k).trans (hpair k).2⟩
  · exact ⟨(hpair m).1.trans (hgap m), (hpair m).2⟩

end AlternatingHarmonicPiecewise
end Papers.arxiv_2506_16930
end
end
