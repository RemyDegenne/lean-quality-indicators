public section

open Filter Set Topology ProbabilityTheory MeasureTheory InformationTheory GameTheory

open scoped BigOperators ENNReal Matrix Matrix.Norms.Elementwise

namespace Papers.arxiv_2210_12812

section UnregularizedConnection

variable {A B : Type*} [Fintype A] [Fintype B]

theorem isEpsMatrixNE_of_regSaddle (Q : Matrix A B ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    {gStar g : A → ℝ} {hStar h : B → ℝ}
    (hgStar : IsProbDist gStar) (hhStar : IsProbDist hStar)
    (hg : IsProbDist g) (hh : IsProbDist h)
    (hs : IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q}
      (entrRegMatrixPayoff Q τ) gStar hStar) :
    IsEpsMatrixNE Q
      (τ * (Real.log (Fintype.card A) + Real.log (Fintype.card B)) +
        ‖Q‖ * (GameTheory.l1NormVec (g - gStar) + GameTheory.l1NormVec (h - hStar))) g h := by
  refine ⟨hg, hh, fun g' hg' h' hh' ↦ ?_⟩
  have hQ_left : ∀ (p₁ p₂ : A → ℝ) (q : B → ℝ), IsProbDist q →
      |matrixPayoff Q p₁ q - matrixPayoff Q p₂ q| ≤ ‖Q‖ * GameTheory.l1NormVec (p₁ - p₂) := by
    intro p₁ p₂ q hq
    have hrew : matrixPayoff Q p₁ q - matrixPayoff Q p₂ q =
        ∑ a, ∑ b, (p₁ a - p₂ a) * Q a b * q b := by
      simp only [matrixPayoff_def, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hrew]
    exact GameTheory.abs_bilin_sub_left_le Q p₁ p₂ hq
  have hQ_right : ∀ (p : A → ℝ) (q₁ q₂ : B → ℝ), IsProbDist p →
      |matrixPayoff Q p q₁ - matrixPayoff Q p q₂| ≤ ‖Q‖ * GameTheory.l1NormVec (q₁ - q₂) := by
    intro p q₁ q₂ hp
    have hrew : matrixPayoff Q p q₁ - matrixPayoff Q p q₂ =
        ∑ a, ∑ b, p a * Q a b * (q₁ b - q₂ b) := by
      simp only [matrixPayoff_def, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hrew]
    exact GameTheory.abs_bilin_sub_right_le Q hp q₁ q₂
  have hs_max : ∀ q : B → ℝ, IsProbDist q →
      matrixPayoff Q gStar q - matrixPayoff Q gStar hStar ≤ τ * Real.log (Fintype.card B) := by
    intro q hq
    have h1 := hs gStar hgStar q hq
    simp only [entrRegMatrixPayoff_def] at h1
    have hHb1 : 0 ≤ shannonEntropy q := shannonEntropy_nonneg hq
    have hHb2 : shannonEntropy hStar ≤ Real.log (Fintype.card B) :=
      shannonEntropy_le_log_card hhStar
    nlinarith
  have hs_min : ∀ p : A → ℝ, IsProbDist p →
      matrixPayoff Q gStar hStar - matrixPayoff Q p hStar ≤ τ * Real.log (Fintype.card A) := by
    intro p hp
    have h1 := hs p hp hStar hhStar
    simp only [entrRegMatrixPayoff_def] at h1
    have hHa1 : 0 ≤ shannonEntropy p := shannonEntropy_nonneg hp
    have hHa2 : shannonEntropy gStar ≤ Real.log (Fintype.card A) :=
      shannonEntropy_le_log_card hgStar
    nlinarith
  constructor
  · have h1 := (le_abs_self _).trans (hQ_left g gStar h' hh')
    have h2 := hs_max h' hh'
    have h3 := hs_min g hg
    have h4 := (le_abs_self _).trans (hQ_right g hStar h hg)
    rw [GameTheory.l1NormVec_sub_comm hStar h] at h4
    linarith
  · have h1 := (le_abs_self _).trans (hQ_left g gStar h hh)
    have h2 := hs_max h hh
    have h3 := hs_min g' hg'
    have h4 := (le_abs_self _).trans (hQ_right g' hStar h hg')
    rw [GameTheory.l1NormVec_sub_comm hStar h] at h4
    linarith

end UnregularizedConnection
end Papers.arxiv_2210_12812
end
