public section

open scoped ExteriorAlgebra Matrix

open Superalgebra CliffordAlgebra

namespace Papers.arxiv_2101_08766

section BerezinAlgebra

theorem grassmannSoul_mem_zero {K : ℕ} {x : ComplexGrassmannAlgebra K}
    (hx : x ∈ grassmannGrading K 0) : grassmannSoul K x ∈ grassmannGrading K 0 :=
  sub_mem hx (SetLike.algebraMap_mem_graded (grassmannGrading K) (grassmannBody K x))

end BerezinAlgebra
end Papers.arxiv_2101_08766
end
