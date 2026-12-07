public section

universe u

namespace ZFSet

namespace IsGrothendieckUniverse

section ClosureAndStage

variable {U : ZFSet.{u}} [IsGrothendieckUniverse U]

theorem toZFSet_rank_mem {x : ZFSet.{u}} (hx : x ∈ U) : x.rank.toZFSet ∈ U := by
  rw [eq_vonNeumann_rank (U := U), mem_vonNeumann, Ordinal.rank_toZFSet]
  exact rank_lt_of_mem hx

end ClosureAndStage
end IsGrothendieckUniverse
end ZFSet
end
