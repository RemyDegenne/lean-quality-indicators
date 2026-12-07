public section

noncomputable section

namespace PaperLib.PDE

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti TauCeti.PDE

open TopologicalSpace

open scoped ContDiff Distributions ENNReal Gradient RealInnerProductSpace Topology

section BoundedExtension

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

namespace PolySobolevH0

variable {Ω : Opens E}

theorem partialDerivL_affineCoordMulL (hΩ : Bornology.IsBounded (Ω : Set E)) (r : ℕ)
    (q a v : E) (u : PolySobolevH0 Ω (r + 1)) :
    partialDerivL v r (affineCoordMulL hΩ (r + 1) q a u) =
      affineCoordMulL hΩ r q a (partialDerivL v r u) + ⟪q, v⟫_ℝ • toLowerL r u :=
  u.induction_on (isClosed_eq (by fun_prop) (by fun_prop)) fun φ ↦ by
    simp [lineDerivCLM_affineCoordMulTest]

end PolySobolevH0
end BoundedExtension
end PaperLib.PDE
end
end
