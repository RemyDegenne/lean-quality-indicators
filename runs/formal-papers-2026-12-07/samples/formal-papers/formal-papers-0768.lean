public section

namespace Papers.arxiv_2302_10830

open Finset Matrix ProbabilityTheory

open scoped Matrix.Norms.Elementwise

variable {S A₁ A₂ A B : Type*}

theorem isProbDist_sgPurePolicy_row [Fintype A] [DecidableEq A] (a : S → A) (s : S) :
    IsProbDist (sgPurePolicy a s) :=
  isProbDist_sgDiracDist (a s)

end Papers.arxiv_2302_10830
end
