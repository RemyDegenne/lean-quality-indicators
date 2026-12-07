public section

open scoped BigOperators ENNReal

open Filter MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2607_22211

section FullMemoryConvergenceAndLayeredBound

section EscapeDefsAndBounds

variable {X : Type*} [Fintype X] [Nonempty X] {N M : ℕ} [NeZero N]

theorem fullSingleEscapeProb_pos (φ : X → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → GenKernelSpace X N)
    {α : ℝ} (hpos : HasFullUniformPositivity α F) {k : Fin (numLevels φ)}
    (hkt : k < targetLevel φ ε) (hk : ∃ P : Population X N, level φ ε P = k) :
    0 < fullSingleEscapeProb φ ε F k := by
  obtain ⟨x, hx⟩ := targetSet_nonempty φ hε; rw [mem_targetSet_iff] at hx
  have hncard_pos : 0 < Set.ncard (escapeSet φ k) := (Set.ncard_pos (Set.toFinite _)).mpr
    ⟨x, by rw [mem_escapeSet_iff]; exact ((lt_targetLevel_iff φ hε).mp hkt).trans_le hx⟩
  obtain ⟨P₀, hP₀⟩ := hk
  exact (mul_pos (hpos 0 (fun _ ↦ P₀)).pos (Nat.cast_pos.mpr hncard_pos)).trans_le
    (mul_ncard_le_fullSingleEscapeProb φ ε F hpos ⟨P₀, hP₀⟩)

end EscapeDefsAndBounds
end FullMemoryConvergenceAndLayeredBound
end Papers.arxiv_2607_22211
end
