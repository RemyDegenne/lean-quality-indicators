@[expose] public section

namespace Papers.arxiv_2112_01733.GPME

open WeightedGraph SimpleGraph

section MinimumPrinciple

variable {X : Type*} {w : X → X → ℝ} {κ μ σ : X → ℝ} {ψ : ℝ → ℝ} {lam : ℝ} {v : X → ℝ}

theorem comparison_dirichlet_finite (hw : IsGraphWeight w)
    (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) {A : Set X} (hA : A.Finite)
    (hψ : StrictMono ψ) (hψ0 : ψ 0 = 0) (hlam : 0 < lam) {v₁ v₂ : A → ℝ}
    (hle : ∀ x : A, ψ (v₂ x) + lam * dirichletSchrodinger w κ μ A v₂ x ≤
      ψ (v₁ x) + lam * dirichletSchrodinger w κ μ A v₁ x) :
    ∀ x : A, v₂ x ≤ v₁ x := by
  have hfin : Finite A := hA.to_subtype
  simp only [dirichletSchrodinger_def] at hle
  exact comparison_finite (isGraphWeight_restrict hw A) (dirichletKilling_nonneg hw hκ A)
    (fun x : A ↦ hμ x.1) hψ hψ0 hlam hle

end MinimumPrinciple
end Papers.arxiv_2112_01733.GPME
end
