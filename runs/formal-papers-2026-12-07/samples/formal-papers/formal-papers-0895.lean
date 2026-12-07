public section

open Filter Metric Set Topology Hypermatrix Hypergraph

open scoped Finset

namespace Papers.arxiv_2305_03875

section PlanarCubicBenchmark

theorem isOrthonormalVecBasis_example43Basis : IsOrthonormalVecBasis example43Basis := by
  rw [isOrthonormalVecBasis_iff_ite]; intro i j
  have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two] <;> nlinarith [h7, h2]

end PlanarCubicBenchmark
end Papers.arxiv_2305_03875
end
