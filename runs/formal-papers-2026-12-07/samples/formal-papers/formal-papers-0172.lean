public section

open scoped Matrix

open PaperLib

namespace Papers.arxiv_2105_08495

section GenMultiBounds

theorem genMultiIrsHopUppGain_nonneg (p : GeneralChannelParams) {H₁ H₂ d : ℝ}
    (hH₁ : 0 < H₁) (hH₂ : 0 < H₂) (hd : 0 < d) (M_end M₂ : ℕ) :
    0 ≤ genMultiIrsHopUppGain p H₁ H₂ d M_end M₂ :=
  (genMultiIrsHopUppGain_pos p hH₁ hH₂ hd M_end M₂).le

end GenMultiBounds
end Papers.arxiv_2105_08495
end
