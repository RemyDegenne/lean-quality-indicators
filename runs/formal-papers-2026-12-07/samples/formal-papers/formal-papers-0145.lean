@[expose] public section

open Filter Finset MeasureTheory Polynomial Set

open scoped Nat Topology

namespace Papers.arxiv_2111_09623

theorem hasDerivAt_mathieuExpTermMinus (μ : ℝ) (lam : ℝ) (n : ℕ) {z : ℂ}
    (hz : z ∈ Complex.openSector (Real.pi / 2)) :
    HasDerivAt (fun w : ℂ ↦ mathieuExpTermMinus μ w lam n)
      (-(2 * (μ : ℂ) * z) * mathieuExpTermMinus (μ + 1) z lam n) z :=
  hasDerivAt_const_div_natCast_sq_add_sq_cpow
    ((-1 : ℂ) ^ n * Complex.exp (-(lam : ℂ) * (n : ℂ))) μ n hz

end Papers.arxiv_2111_09623
end
