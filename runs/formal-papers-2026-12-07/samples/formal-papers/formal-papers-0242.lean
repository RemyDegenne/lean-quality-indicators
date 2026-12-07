public section

open scoped Real InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2105_07689

section PolygonalTori

theorem embedsInto_modelMRRegularTorus_of_subsingleton {E : Type*} [PseudoMetricSpace E]
    {X : Set E} (hX : X.Subsingleton) {n m : ℕ} (hm : 1 ≤ m) (r : ℝ) :
    EmbedsInto X (modelMRRegularTorus n m r) :=
  embedsInto_of_subsingleton hX (modelMRRegularTorus_nonempty n hm r)

end PolygonalTori
end Papers.arxiv_2105_07689
end
