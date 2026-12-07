public section

noncomputable section

open Finset MeasureTheory

open scoped Pointwise Polynomial

namespace Quadrature

theorem duffyStdSimplex_two_mul_witness :
    ∑ idx : Fin 2 → Fin 2,
      duffyStdSimplexWeight 2 2 idx *
        (duffyStdSimplexNode 2 2 idx 0 * duffyStdSimplexNode 2 2 idx 1) = 1 / 8 := by
  let P : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 * MvPolynomial.X 1
  have hdeg : P.totalDegree < 2 * 2 := by
    have hle : P.totalDegree ≤ 2 := (MvPolynomial.totalDegree_mul _ _).trans (by simp)
    omega
  have heval : ∀ x : Fin 2 → ℝ, MvPolynomial.eval x P = x 0 * x 1 := fun x ↦ by simp [P]
  have hquad := duffyStdSimplex_exact (d := 2) (m := 2) hdeg
  simp_rw [heval] at hquad
  rw [← hquad, integral_orderedUnitSimplex_two_mul]

end Quadrature
end
end
