@[expose] public section

namespace Papers.arxiv_2407_15585

open Set PaperLib

namespace DEA

section PhaseOneComparison

section LPCounts

variable {m : Type*} [Fintype m] [LinearOrder m]

theorem buildHull_totalLPCount_add_frame_sub_le_ehd [Nonempty m] {A A_S F_hat : Finset (m → ℝ)}
    {tr : ℕ → BuildHullState m} {T : ℕ}
    (hF_sub : F_hat ⊆ A_S) (hA_S : A_S ⊆ A) (htrace : IsBuildHullTrace A F_hat tr T) :
    T + ((frameFinset A).card - F_hat.card) ≤ ehdTotalLPCount A A_S F_hat := by
  rw [ehd_totalLPCount_eq_buildHull_add_step4 hF_sub hA_S htrace]
  exact Nat.add_le_add_left (frame_card_sub_le_ehdStep4Count hA_S) T

end LPCounts
end PhaseOneComparison
end DEA
end Papers.arxiv_2407_15585
end
