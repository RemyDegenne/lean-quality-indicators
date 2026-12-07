@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2201_08308

section AccessQoS

theorem isAccessQoS_def {B U K : ℕ} (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (W : ℝ) (γ : Fin U → ℝ) (η : ℝ) :
    IsAccessQoS a p sinr W γ η =
      ∀ i : Fin U, γ i ≤ ∑ j : Fin (B + 1), accessRate a p sinr W η i j * a i j :=
  rfl

end AccessQoS
end Papers.arxiv_2201_08308
end
