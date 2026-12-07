@[expose] public section

namespace Papers.arxiv_2609_17177

open scoped ENNReal NNReal

section QuasiIsometry

lemma isQuasiIsometry_iff {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {a b R : ℝ≥0} {f : X → Y} :
    IsQuasiIsometry a b R f ↔
      IsQuasiIsometricEmbedding a b f ∧ ∀ y : Y, ∃ x : X, edist (f x) y ≤ (R : ℝ≥0∞) :=
  Iff.rfl

end QuasiIsometry
end Papers.arxiv_2609_17177
end
