public section

open Finset MeasureTheory ProbabilityTheory SimpleGraph

namespace PaperLib.Combinatorics.RandomBipartite

section SimpleTwoCore

theorem isTwoCorePair_empty {m n k : ℕ} (ω : KLeftRegularConfig m n k) :
    IsTwoCorePair ω ∅ ∅ :=
  ⟨fun _ h ↦ (Finset.notMem_empty _ h).elim, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩

end SimpleTwoCore
end PaperLib.Combinatorics.RandomBipartite
end
