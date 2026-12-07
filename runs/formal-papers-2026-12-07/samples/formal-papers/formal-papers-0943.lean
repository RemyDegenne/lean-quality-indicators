public section

open Filter Finset

open scoped Pointwise Topology

namespace Papers.arxiv_2610_39637

theorem rem_q56easy {Φ : ℕ → Finset ℚ} (hΦ : IsDoubleFolnerSeqRat Φ) :
    (∃ B C : Set ℚ, B.Infinite ∧ C.Infinite ∧
      B + C ⊆ {x : ℚ | x < 0} ∧ B * C ⊆ {x : ℚ | x < 0}) ∧
    (Tendsto (fun N : ℕ ↦ AddCommGroup.folnerRelDensity (Φ N) {x : ℚ | x < 0}) atTop (𝓝 (1 / 2)) ∧
      ∀ B : Set ℚ, B.Infinite → ¬ restrictedMul B B ⊆ {x : ℚ | x < 0}) := by
  obtain ⟨hB, hC, hsum, hprod⟩ := rem_q56easy_ii
  obtain ⟨hdens, -, hno⟩ := rem_q56easy_iii hΦ
  exact ⟨⟨_, _, hB, hC, hsum, hprod⟩, ⟨hdens, fun B hBinf ↦ (hno B hBinf).2⟩⟩

end Papers.arxiv_2610_39637
end
