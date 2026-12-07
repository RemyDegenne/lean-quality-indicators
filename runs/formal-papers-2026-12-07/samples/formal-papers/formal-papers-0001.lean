@[expose] public section

namespace Papers.arxiv_2505_09162

open Real Set

theorem gratingLobeSpacingBound_le_lam_and_half_lam {d lam θ_max : ℝ} (hlam : 0 < lam)
    (h : GratingLobeSpacingBound d lam θ_max) :
    d ≤ lam ∧ (θ_max = Real.pi / 2 → d ≤ lam / 2) := by
  unfold GratingLobeSpacingBound at h
  constructor
  · have hdenom : (1 : ℝ) ≤ 1 + |Real.sin θ_max| := by
      linarith [abs_nonneg (Real.sin θ_max)]
    have h1 : lam / (1 + |Real.sin θ_max|) ≤ lam / 1 :=
      div_le_div_of_nonneg_left (le_of_lt hlam) zero_lt_one hdenom
    linarith
  · rintro rfl
    simpa [Real.sin_pi_div_two, one_add_one_eq_two] using h

end Papers.arxiv_2505_09162
end
