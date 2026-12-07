public section

namespace Papers.arxiv_2305_03012

open Finset AddCommGroup

open scoped BigOperators

section NormalFormDefs

lemma systemSupport_def {V : Type*} [DecidableEq V] (Φ : Finset (Finset V)) :
    systemSupport Φ = Φ.biUnion id := by rfl

end NormalFormDefs
end Papers.arxiv_2305_03012
end
