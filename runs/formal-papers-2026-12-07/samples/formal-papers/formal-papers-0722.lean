public section

open Filter Set Topology

open scoped ContDiff Matrix

namespace Papers.arxiv_2512_22053

section SingularBenchmarks

theorem contDiffOn_dfdpMatrix_benchmarkFieldK :
    ∀ i j, ContDiffOn ℝ 1 (fun z ↦ dfdpMatrix benchmarkFieldK z i j) Set.univ :=
  (isRegularField_univ_and_dfdp_contDiffOn contDiff_benchmarkFieldK).2

end SingularBenchmarks
end Papers.arxiv_2512_22053
end
