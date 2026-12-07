public section

open scoped BigOperators

namespace Papers.arxiv_2404_04014

scoped instance instDecidableEqYoungDiagram : DecidableEq YoungDiagram :=
  fun μ ν ↦ decidable_of_iff (μ.cells = ν.cells)
    ⟨fun h ↦ by ext c; simpa [← YoungDiagram.mem_cells] using congrArg (c ∈ ·) h,
      congrArg YoungDiagram.cells⟩

scoped instance instDecidableInterlacedBy (μ ν : YoungDiagram) : Decidable (μ.InterlacedBy ν) :=
  decidable_of_iff (∀ i ∈ Finset.range (max (μ.colLen 0) (ν.colLen 0)),
    μ.rowLen (i + 1) ≤ ν.rowLen i ∧ ν.rowLen i ≤ μ.rowLen i)
    (by simp only [Finset.mem_range, ← interlacedBy_iff_lt])

scoped instance instDecidableIsVerticalStrip (μ ν : YoungDiagram) :
    Decidable (μ.IsVerticalStrip ν) :=
  decidable_of_iff (∀ i ∈ Finset.range (max (μ.colLen 0) (ν.colLen 0)),
    ν.rowLen i ≤ μ.rowLen i ∧ μ.rowLen i ≤ ν.rowLen i + 1)
    (by simp only [Finset.mem_range, ← isVerticalStrip_iff_lt])

theorem oddRowCount_eq_card_filter_of_le {lam : YoungDiagram} {N : ℕ} (hN : lam.colLen 0 ≤ N) :
    oddRowCount lam = ((Finset.range N).filter fun i ↦ Odd (lam.rowLen i)).card := by
  rw [oddRowCount_def]; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_range]
  refine ⟨fun ⟨hi, ho⟩ ↦ ⟨hi.trans_le hN, ho⟩, fun ⟨_, ho⟩ ↦ ⟨?_, ho⟩⟩
  by_contra hge; rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (not_lt.mp hge)] at ho
  exact Nat.not_odd_zero ho

end Papers.arxiv_2404_04014
end
