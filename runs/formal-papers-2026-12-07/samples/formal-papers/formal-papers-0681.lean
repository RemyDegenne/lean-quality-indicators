@[expose] public section

open Filter Set

open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2609_22058

section RegisterMachine

lemma RegMachine.haltsOn_def {k S : ℕ} (U : RegMachine k S) (n : ℕ) :
    U.HaltsOn n = ∃ T : ℕ, U.HaltsIn n T := rfl

end RegisterMachine
end Papers.arxiv_2609_22058
end
