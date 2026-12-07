@[expose] public section

namespace PDE

open Filter MeasureTheory Set TauCeti.PDE TopologicalSpace

open scoped ContDiff ENNReal InnerProductSpace Topology

section DomainEllipticityInitialSharpness

theorem not_isWeakParabolicDivSolutionOn_const_one {d : ℕ} [NeZero d] {T : ℝ} (hT : 0 < T)
    (A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    ¬IsWeakParabolicDivSolutionOn T A (fun _ _ ↦ (1 : ℝ)) :=
  fun h ↦ not_memWholeSpaceSobolevH1_const_one (h.1 (T / 2) ⟨by linarith, by linarith⟩)

end DomainEllipticityInitialSharpness
end PDE
end
