public section

noncomputable section

open scoped BigOperators Topology

open Filter Finset Set

namespace InformationTheory

section DefsAndBridges

@[simp, grind =] lemma realBinaryEntropyBits_one : realBinaryEntropyBits 1 = 0 := by
  simp [realBinaryEntropyBits_def]

end DefsAndBridges
end InformationTheory
end
end
