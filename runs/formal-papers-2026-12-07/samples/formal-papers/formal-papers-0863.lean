@[expose] public section

namespace Papers.arxiv_2408_15193

open Finset

open scoped Matrix

section NumericalExample

theorem numSigmaHatW_mem_realizable :
    numSigmaHatW ∈ RealizableEmpiricalCovSet 1 numGamma := by
  rw [realizableEmpiricalCovSet_eq_nonneg]
  intro j
  norm_num [numSigmaHatW]

end NumericalExample
end Papers.arxiv_2408_15193
end
