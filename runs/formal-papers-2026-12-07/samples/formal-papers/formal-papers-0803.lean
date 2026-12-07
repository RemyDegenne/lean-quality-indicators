@[expose] public section

noncomputable section

open Complex Matrix Filter Metric Set

open scoped BigOperators Matrix.Norms.L2Operator InnerProductSpace Topology

namespace Papers.arxiv_2409_04297

section AlgorithmsAndCounterexample

theorem RectQuadraticMatrixPoly.crissCrossStep_le_pseudospectralAbscissa {m n : ℕ}
    (P : RectQuadraticMatrixPoly m n) (w : PerturbWeights) (ε x : ℝ)
    (hbdd : Bornology.IsBounded (P.svPseudospectrum w ε))
    (hx : x ≤ P.pseudospectralAbscissa w ε) :
    P.crissCrossStep w ε x ≤ P.pseudospectralAbscissa w ε := by
  have hcomp := Metric.isCompact_iff_isClosed_bounded.mpr ⟨P.isClosed_svPseudospectrum w ε, hbdd⟩
  refine csSup_le ⟨x, Set.mem_insert _ _⟩ fun r hr ↦ hr.elim (fun h0 ↦ h0 ▸ hx) ?_
  rintro ⟨_, _, z, hz, rfl⟩; exact re_le_pseudospectralAbscissa hcomp hz.1

end AlgorithmsAndCounterexample
end Papers.arxiv_2409_04297
end
end
