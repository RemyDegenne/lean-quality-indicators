public section

open Finset MeasureTheory ProbabilityTheory Filter Set Real

open scoped BigOperators Topology ENNReal

namespace Papers.arxiv_2301_03096

section HoeffdingComparison

theorem integral_worSupSq_le_integral_wrSupSq {n m : ℕ} [NeZero n]
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (hm : m ≤ n) {X : Set (Fin n → ℝ)} {M : ℝ}
    (hX : ∀ x ∈ X, ∀ j : Fin n, |x j| ≤ M) :
    (∫ σ : Equiv.Perm (Fin n), worSupSq hm X σ ∂Equiv.Perm.uniformMeasure (Fin n)) ≤
      ∫ J : Fin m → Fin n, wrSupSq X J ∂wrMeasure n m := by
  simp_rw [worSupSq_eq_worSup_sq, wrSupSq_eq_wrSup_sq]
  refine hoeffding_convex_increasing_worSup_le_wrSup hm (M := max M 0 ^ 2) ?_
    (convexOn_id convex_univ) monotone_id
  rintro _ ⟨x, hx, rfl⟩ j
  rw [abs_of_nonneg (sq_nonneg _)]
  have h1 := (hX x hx j).trans (le_max_left M 0)
  nlinarith [sq_abs (x j), abs_nonneg (x j), le_max_right M 0]

end HoeffdingComparison
end Papers.arxiv_2301_03096
end
