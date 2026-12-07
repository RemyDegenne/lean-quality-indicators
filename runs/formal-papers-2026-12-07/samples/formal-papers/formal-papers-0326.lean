@[expose] public section

namespace Papers.arxiv_2506_01176

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory

open TauCeti TauCeti.Probability Set Filter

open scoped ENNReal NNReal Topology

section InfiniteQExchangeability

theorem toPerm_fixed_of_finitarySupportBound_le (g : FinitaryPerm) {m : ℕ}
    (hm : finitarySupportBound g ≤ m) : FinitaryPerm.toPerm g m = m := by
  by_contra hne
  have hmem : m ∈ (FinitaryPerm.finite_compl_fixedBy_toPerm g).toFinset := by
    simp [MulAction.mem_fixedBy, Equiv.Perm.smul_def, hne]
  have hle : m + 1 ≤ finitarySupportBound g := Finset.le_sup (f := (· + 1)) hmem
  omega

end InfiniteQExchangeability
end Papers.arxiv_2506_01176
end
