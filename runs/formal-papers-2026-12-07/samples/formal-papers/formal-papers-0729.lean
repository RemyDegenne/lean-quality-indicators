@[expose] public section

namespace Papers.arxiv_2403_15608

open Filter MeasureTheory Set TopologicalSpace

open scoped BigOperators BoundedContinuousFunction ENNReal NNReal Topology

section CodingMapAndSubfractal

section BiLipschitzCodingDotAPI

variable {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
  {f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {c cBar : Bool → ℝ}

theorem IsBiLipschitzIFS.ifsCodingMap_mem_ifsCell_of_mem_wordCylinder
    (h : IsBiLipschitzIFS K f c cBar) {w : List Bool} {ω : ℕ → Bool}
    (hω : ω ∈ PiNat.wordCylinder w) : ifsCodingMap K f ω ∈ Dynamics.ifsCell f K w :=
  Papers.arxiv_2403_15608.ifsCodingMap_mem_ifsCell_of_mem_wordCylinder
    h.isCompact_K h.nonempty_K h.mapsTo_K
    h.cBar_nonneg h.cBar_lt_one (fun i _ hx _ hy ↦ h.dist_le i hx hy) hω

end BiLipschitzCodingDotAPI
end CodingMapAndSubfractal
end Papers.arxiv_2403_15608
end
