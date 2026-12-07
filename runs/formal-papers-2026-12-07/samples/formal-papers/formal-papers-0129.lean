public section

namespace Papers.arxiv_2109_01635

open Metric Set Finset

open scoped BigOperators RealInnerProductSpace

namespace SymmetricNorm

variable {n : ℕ} (ℓ : SymmetricNorm n)

@[fun_prop]
theorem continuous : Continuous ℓ :=
  ℓ.toSeminorm.continuous_of_finiteDimensional

end SymmetricNorm
end Papers.arxiv_2109_01635
end
