public section

open Filter MeasureTheory Set Topology

open scoped Matrix

namespace Papers.arxiv_0804_3628

section ExampleGraph

lemma exampleAdjMatrix_def :
    exampleAdjMatrix = Matrix.of ![![0, 1, 1], ![0, 0, 1], ![1, 0, 0]] := by rfl

end ExampleGraph
end Papers.arxiv_0804_3628
end
