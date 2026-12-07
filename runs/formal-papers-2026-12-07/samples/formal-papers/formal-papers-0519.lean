@[expose] public section

noncomputable section

open scoped ENNReal

namespace Papers.arxiv_2309_05425

theorem card_hyperbolicCross_eq_sum_snd {r n : ℕ} (hr : 1 ≤ r) {γ : ℝ} (hγ : 1 ≤ γ) :
    (hyperbolicCross r n γ).card =
      ∑ j ∈ Finset.Icc 0 ⌊((n : ℝ) / (r : ℝ)) ^ (1 / γ)⌋₊,
        (Finset.Icc r ⌊(n : ℝ) / underlineNat j ^ γ⌋₊).card := by
  simpa using sum_hyperbolicCross_eq_sum_snd hr hγ (fun _ ↦ (1 : ℕ))

end Papers.arxiv_2309_05425
end
end
