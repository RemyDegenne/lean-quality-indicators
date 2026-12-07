@[expose] public section

namespace SimpleGraph

section HodgeLaplacianAndBochner

variable {V : Type*} [Fintype V] [LinearOrder V]

theorem sum_augmentedFormanCurvature_mul_sq_le_hodgeLaplacianOne (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : Finset (SimpleCycle G)) (x : G.edgeSet → ℝ) :
    (∑ e : G.edgeSet, (augmentedFormanCurvature G C e.1 : ℝ) * (x e) ^ 2) ≤
      ∑ e₁ : G.edgeSet, ∑ e₂ : G.edgeSet,
        (hodgeLaplacianOne G C e₁ e₂ : ℝ) * x e₁ * x e₂ := by
  let L : G.edgeSet → G.edgeSet → ℝ := fun e₁ e₂ ↦ (hodgeLaplacianOne G C e₁ e₂ : ℝ)
  have hcurv : ∀ e : G.edgeSet,
      (augmentedFormanCurvature G C e.1 : ℝ) = L e e - ∑ e' ∈ Finset.univ.erase e, |L e e'| := by
    intro e
    have hR : (augmentedFormanCurvature G C e.1 : ℝ) =
        ((hodgeLaplacianOne G C e e -
          ∑ e' ∈ Finset.univ.erase e, |hodgeLaplacianOne G C e e'| : ℤ) : ℝ) := by
      rw [hodgeLaplacianOne_diag_sub_sum_abs_offDiag_eq G C e]
    simpa [L] using hR
  have hquad :
      (∑ e₁ : G.edgeSet, ∑ e₂ : G.edgeSet, L e₁ e₂ * x e₁ * x e₂) =
        (∑ e : G.edgeSet, L e e * (x e) ^ 2) +
          ∑ e₁ : G.edgeSet, ∑ e₂ ∈ Finset.univ.erase e₁, L e₁ e₂ * x e₁ * x e₂ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ (fun e₂ ↦ L e₁ e₂ * x e₁ * x e₂) (Finset.mem_univ e₁)]
    ring
  have hswap :
      (∑ e₁ : G.edgeSet, ∑ e₂ ∈ Finset.univ.erase e₁, |L e₁ e₂| * (x e₂) ^ 2) =
        ∑ e₁ : G.edgeSet, (∑ e₂ ∈ Finset.univ.erase e₁, |L e₁ e₂|) * (x e₁) ^ 2 := by
    have h1 : ∀ e₁ : G.edgeSet,
        (∑ e₂ ∈ Finset.univ.erase e₁, |L e₁ e₂| * (x e₂) ^ 2) =
          ∑ e₂ : G.edgeSet, if e₂ ≠ e₁ then |L e₁ e₂| * (x e₂) ^ 2 else 0 := fun e₁ ↦ by
      rw [← Finset.sum_filter]; congr 1; ext e₂; simp
    simp_rw [h1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
    rw [Finset.sum_mul, ← Finset.sum_filter,
      show (Finset.univ.filter fun e₁ : G.edgeSet ↦ e₂ ≠ e₁) = Finset.univ.erase e₂ by
        ext e₁; simp [ne_comm]]
    exact Finset.sum_congr rfl fun e₁ _ ↦ by
      have : L e₁ e₂ = L e₂ e₁ := by dsimp [L]; exact_mod_cast hodgeLaplacianOne_symm G C e₁ e₂
      rw [this]
  have hnonneg :
      0 ≤ ∑ e₁ : G.edgeSet, ∑ e₂ ∈ Finset.univ.erase e₁,
        (|L e₁ e₂| * ((x e₁) ^ 2 + (x e₂) ^ 2) + 2 * L e₁ e₂ * x e₁ * x e₂) :=
    Finset.sum_nonneg fun e₁ _ ↦ Finset.sum_nonneg fun e₂ _ ↦
      (le_total 0 (L e₁ e₂)).elim
        (fun h ↦ by rw [abs_of_nonneg h]; nlinarith [sq_nonneg (x e₁ + x e₂)])
        (fun h ↦ by rw [abs_of_nonpos h]; nlinarith [sq_nonneg (x e₁ - x e₂)])
  have hexpand :
      (∑ e₁ : G.edgeSet, ∑ e₂ ∈ Finset.univ.erase e₁,
        (|L e₁ e₂| * ((x e₁) ^ 2 + (x e₂) ^ 2) + 2 * L e₁ e₂ * x e₁ * x e₂)) =
      2 * (∑ e₁ : G.edgeSet, (∑ e₂ ∈ Finset.univ.erase e₁, |L e₁ e₂|) * (x e₁) ^ 2) +
        2 * (∑ e₁ : G.edgeSet, ∑ e₂ ∈ Finset.univ.erase e₁, L e₁ e₂ * x e₁ * x e₂) := by
    have hsplit : ∀ e₁ : G.edgeSet,
        (∑ e₂ ∈ Finset.univ.erase e₁,
          (|L e₁ e₂| * ((x e₁) ^ 2 + (x e₂) ^ 2) + 2 * L e₁ e₂ * x e₁ * x e₂)) =
        (∑ e₂ ∈ Finset.univ.erase e₁, |L e₁ e₂|) * (x e₁) ^ 2 +
          (∑ e₂ ∈ Finset.univ.erase e₁, |L e₁ e₂| * (x e₂) ^ 2) +
          2 * (∑ e₂ ∈ Finset.univ.erase e₁, L e₁ e₂ * x e₁ * x e₂) := fun e₁ ↦ by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]; rw [hswap]; ring
  have hcurv_sum :
      (∑ e : G.edgeSet, (augmentedFormanCurvature G C e.1 : ℝ) * (x e) ^ 2) =
        (∑ e : G.edgeSet, L e e * (x e) ^ 2) -
          ∑ e : G.edgeSet, (∑ e' ∈ Finset.univ.erase e, |L e e'|) * (x e) ^ 2 := by
    simp_rw [hcurv, sub_mul, Finset.sum_sub_distrib]
  change _ ≤ ∑ e₁ : G.edgeSet, ∑ e₂ : G.edgeSet, L e₁ e₂ * x e₁ * x e₂
  linarith

end HodgeLaplacianAndBochner
end SimpleGraph
end
