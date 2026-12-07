@[expose] public section

open Finset Polynomial

open scoped Topology PowerSeries

namespace Real

open Combinatorics

theorem tendsto_eval_hetBellPoly_zero (x : ℝ) (n : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ (hetBellPoly lam n).eval x) (𝓝 0)
      (𝓝 (∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : ℝ) * x ^ k)) := by
  simpa [eval_hetBellPoly] using (continuous_eval_hetBellPoly x n).tendsto 0

end Real
end
