public section

open Finset Polynomial

open scoped PowerSeries

namespace Papers.arxiv_2607_13489

section EulerSeidel

open PaperLib

@[simp, grind =]
theorem eulerSeidel_zero {M : Type*} [AddCommMonoid M] (a : ℕ → M) (n : ℕ) :
    eulerSeidel a 0 n = a n := rfl

end EulerSeidel
end Papers.arxiv_2607_13489
end
