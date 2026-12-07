@[expose] public section

open Finset Finpartition

namespace SimpleGraph

section IsEpsRegular

variable {V : Type*}

theorem IsEpsRegular.pos {G : SimpleGraph V} [DecidableRel G.Adj] {ε : ℝ}
    {X Y : Finset V} (h : G.IsEpsRegular ε X Y) : 0 < ε := by
  by_contra! hε
  obtain ⟨-, -, α, hα⟩ := h
  have hX : ε * (#X : ℝ) ≤ (#X : ℝ) := by
    nlinarith [show (0 : ℝ) ≤ #X from Nat.cast_nonneg _]
  have hY : ε * (#Y : ℝ) ≤ (#Y : ℝ) := by
    nlinarith [show (0 : ℝ) ≤ #Y from Nat.cast_nonneg _]
  obtain ⟨h1, h2⟩ := hα X Subset.rfl Y Subset.rfl hX hY
  linarith

end IsEpsRegular
end SimpleGraph
end
