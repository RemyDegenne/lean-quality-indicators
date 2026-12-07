namespace Papers.arxiv_2601_11107

open Optimization

open scoped Matrix

@[expose] public section

section CuttingPlaneSurrogate

variable {Facility Level : Type*} [Fintype Facility] [Fintype Level]

theorem cuttingPlaneSurrogate_mono_cuts
    (L : ℝ) {cuts₁ cuts₂ : Finset (ℝ × NodeState Facility Level)}
    (hSub : cuts₁ ⊆ cuts₂) (y : NodeState Facility Level) :
    cuttingPlaneSurrogate L cuts₁ y ≤ cuttingPlaneSurrogate L cuts₂ y :=
  csInf_le_csInf (epigraph_cuttingPlane_bddBelow L cuts₁ y)
    (epigraph_cuttingPlane_nonempty L cuts₂ y) fun _ hθ ↦ ⟨hθ.1, fun c hc ↦ hθ.2 c (hSub hc)⟩

end CuttingPlaneSurrogate
end
end Papers.arxiv_2601_11107
