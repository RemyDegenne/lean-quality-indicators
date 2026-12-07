public section

open scoped BigOperators

namespace Finset

section MinNonzeroProb

theorem minNonzeroCubeProb_def (p : ℕ) (S : Finset (ZMod p)) :
    minNonzeroCubeProb p S =
      if 2 ≤ S.card then (S.card : ℝ) ^ (-(((p - 1) ⌈/⌉ (S.card - 1) : ℕ) : ℤ)) else 0 := by
  rfl

end MinNonzeroProb
end Finset
end
