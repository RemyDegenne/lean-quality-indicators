public section

open scoped Matrix

universe u v

namespace Matrix

namespace KroneckerForm

section WeyrAndDimensions

variable {K : Type*} (F : KroneckerForm K)

theorem jordanWeyr_eventually_zero (μ : OnePoint K) : ∃ N, ∀ i ≥ N, F.jordanWeyr μ i = 0 :=
  (F.jordanBlocks μ).weyrChar_eventually_zero

end WeyrAndDimensions
end KroneckerForm
end Matrix
end
