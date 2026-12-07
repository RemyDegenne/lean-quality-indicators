public section

open Set Filter Topology Matrix

open scoped ContDiff RealInnerProductSpace

namespace Papers.arxiv_2108_05775

section EulerMaruyamaDelay

variable {dV dU : ℕ}

section EulerMaruyamaAPI

variable (Δ : ℝ)
  (f : EuclideanSpace ℝ (Fin dV ⊕ Fin dU) → ℝ → EuclideanSpace ℝ (Fin dV ⊕ Fin dU))
  (g : EuclideanSpace ℝ (Fin dV) → EuclideanSpace ℝ (Fin dU) → ℝ → EuclideanSpace ℝ (Fin dV))
  (h : EuclideanSpace ℝ (Fin dV) → EuclideanSpace ℝ (Fin dU) → ℝ → EuclideanSpace ℝ (Fin dU))
  (B : EuclideanSpace ℝ (Fin dV ⊕ Fin dU) → ℝ → Matrix (Fin dU) (Fin dU) ℝ)
  (t : ℕ → ℝ) (u : ℕ → EuclideanSpace ℝ (Fin dU))

@[simp, grind =] lemma emSmoothPartialRough_zero (i : ℕ) (l : Fin dV) (j : Fin dU)
    (z_i : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) :
    emSmoothPartialRough Δ g h B t u i 0 l j z_i = 0 := by simp [emSmoothPartialRough]

end EulerMaruyamaAPI
end EulerMaruyamaDelay
end Papers.arxiv_2108_05775
end
