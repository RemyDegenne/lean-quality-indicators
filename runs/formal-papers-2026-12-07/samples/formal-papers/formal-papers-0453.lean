public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter LinearMap Manifold Module Set TauCeti
  TauCeti.Manifold Topology VectorField

open scoped Bundle ContDiff Manifold Matrix

namespace Papers.arxiv_2408_16513

section LeviCivitaCoords

variable {n : ℕ}

theorem chartMetricOfDiag_covDeriv_basis
    (U : TopologicalSpace.Opens (Fin n → ℝ))
    (d : (Fin n → ℝ) → Fin n → ℝ)
    (hd_smooth : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ d x i) U)
    (hd_ne : ∀ x ∈ U, ∀ i, d x i ≠ 0)
    (V : (Fin n → ℝ) → (Fin n → ℝ))
    (hV : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ V x i) U)
    (x : U) (ν μ : Fin n) :
    let g := chartMetricOfDiag U d hd_smooth hd_ne
    g x (g.leviCivitaConnection (chartVecSection U V hV) x (chartCoordBasis U x ν))
        (chartCoordBasis U x μ) =
      d x.1 μ * partialDeriv (fun y ↦ V y μ) ν x.1 +
        (2⁻¹ : ℝ) * (partialDeriv (fun y ↦ d y μ) ν x.1 * V x.1 μ +
          (if μ = ν then ∑ α : Fin n, partialDeriv (fun y ↦ d y μ) α x.1 * V x.1 α else 0) -
          partialDeriv (fun y ↦ d y ν) μ x.1 * V x.1 ν) :=
  chartMetricOfMatrix_diag_covDeriv_basis U (fun y ↦ Matrix.diagonal (d y)) d
    (fun _ _ ↦ rfl) _ _ _ V hV x ν μ

end LeviCivitaCoords
end Papers.arxiv_2408_16513
end
end
