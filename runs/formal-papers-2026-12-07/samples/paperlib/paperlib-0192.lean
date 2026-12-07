public section

open Filter Finset MeasureTheory Set

open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

namespace MeasureTheory

theorem integral_walshDirichletKernel {n : ℕ} (hn : 0 < n) :
    ∫ x, walshDirichletKernel n x ∂cantorMeasure = 1 := by
  have hunion : Finset.range n = insert 0 (Finset.Ico 1 n) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [show walshDirichletKernel n = fun x ↦ ∑ k ∈ Finset.range n, walshPaley k x from rfl,
    integral_finsetSum _ (fun k _ ↦ integrable_walshPaley k), hunion,
    Finset.sum_insert (by simp), integral_walshPaley 0]
  have hrest : ∑ k ∈ Finset.Ico 1 n, ∫ x, walshPaley k x ∂cantorMeasure = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hk0 : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
      rw [integral_walshPaley]; simp [hk0]
  simp [hrest]

end MeasureTheory
end
