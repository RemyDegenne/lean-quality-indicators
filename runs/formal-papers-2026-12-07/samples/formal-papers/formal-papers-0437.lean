public section

noncomputable section

open MeasureTheory

open scoped ENNReal Polynomial

namespace Papers.arxiv_2305_04144

section Case2LinearSubcases

theorem case2_item1_sub4 {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) {ω : ℝ}
    (hσ₁ : trigSigma1 α₁ β₁ ω = 0) {θA : Fin 4 → ℝ}
    (hA01 : θA 0 ≠ 0 ∨ θA 1 ≠ 0) (hA3 : θA 3 = 0) (θB : Fin 4 → ℝ) :
    (case2System 0 0 (trigSigma2 α₁ β₁ ω) θA θB ↔ θB 1 = 0 ∧ θB 3 = 0) ∧
    (θB 1 = 0 ∧ θB 3 = 0 →
      trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB = 0) := by
  have hσ₂ : trigSigma2 α₁ β₁ ω ≠ 0 := (trigSigma2_pos hα₁β₁ ω).ne'
  have hω := omega_orthog_of_sigma1_zero hα₁β₁ hσ₁
  have hiff : case2System 0 0 (trigSigma2 α₁ β₁ ω) θA θB ↔ θB 1 = 0 ∧ θB 3 = 0 := by
    simp only [case2System_def, hA3, mul_zero, zero_mul, add_zero, zero_add]
    constructor
    · rintro ⟨he1, he2, he3, he4⟩
      rcases hA01 with h0 | h1
      · exact ⟨(mul_eq_zero.mp ((mul_eq_zero.mp he1).resolve_right hσ₂)).resolve_left h0,
          (mul_eq_zero.mp ((mul_eq_zero.mp he3).resolve_right hσ₂)).resolve_left h0⟩
      · exact ⟨(mul_eq_zero.mp ((mul_eq_zero.mp he2).resolve_right hσ₂)).resolve_left h1,
          (mul_eq_zero.mp ((mul_eq_zero.mp he4).resolve_right hσ₂)).resolve_left h1⟩
    · rintro ⟨hB1, hB3⟩; simp [hB1, hB3]
  exact ⟨hiff, fun hsol ↦
    case2_delta_zero_imp_comp_zero hα₁β₁.le hα hβ ω hω θA θB (hσ₁ ▸ hiff.mpr hsol)⟩

end Case2LinearSubcases
end Papers.arxiv_2305_04144
end
end
