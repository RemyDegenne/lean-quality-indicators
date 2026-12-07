public noncomputable section

open ContinuousMap Filter Topology

open scoped BigOperators

namespace Papers.arxiv_2012_15271

section Characters

theorem teichmullerChar_neg_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (K : Type*) [NormedField K] [NormedAlgebra ℚ_[p] K] :
    teichmullerChar p hp2 K (-1 : ZMod p) = -1 := by
  have h1 : ((ZMod.unitsMap (by rw [pow_one]) (PadicInt.unitsToZModPow 1 (-1 : ℤ_[p]ˣ)) :
      (ZMod p)ˣ) : ZMod p) = (-1 : ZMod p) := by
    rw [ZMod.unitsMap_val, PadicInt.coe_unitsToZModPow_apply]
    simp
  rw [← h1, teichmullerChar_unit, teichmullerUnit_neg_one hp2, Units.val_neg, Units.val_one,
    map_neg, map_one]

end Characters
end Papers.arxiv_2012_15271
end
