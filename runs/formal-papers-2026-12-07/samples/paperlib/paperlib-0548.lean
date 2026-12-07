public section

namespace PaperLib.Real

theorem pairwiseDisjoint_sqrtMultiplesFinset (N : ℕ) :
    (Nat.sqfreeCoresUpTo N : Set ℕ).PairwiseDisjoint (sqrtMultiplesFinset N) :=
  fun _ _ _ _ hne ↦ disjoint_sqrtMultiplesFinset hne

end PaperLib.Real
end
