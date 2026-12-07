@[expose] public section

namespace Papers.arxiv_2610_13964

open Filter MeasureTheory Set

open scoped Nat Topology

theorem schur_deg3 {a₁ a₂ a₃ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃) :
    (a₁ + a₂ + a₃) * (2 * (a₁ * a₂ + a₂ * a₃ + a₃ * a₁) - (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2)) ≤
      9 * a₁ * a₂ * a₃ := by
  rcases le_total a₁ a₂ with h12 | h21
  · rcases le_total a₂ a₃ with h23 | h32
    · have h := schur_deg3_ordered ha₁ h12 h23; linarith
    · rcases le_total a₁ a₃ with h13 | h31
      · have h := schur_deg3_ordered ha₁ h13 h32; linarith
      · have h := schur_deg3_ordered ha₃ h31 h12; linarith
  · rcases le_total a₁ a₃ with h13 | h31
    · have h := schur_deg3_ordered ha₂ h21 h13; linarith
    · rcases le_total a₂ a₃ with h23 | h32
      · have h := schur_deg3_ordered ha₂ h23 h31; linarith
      · have h := schur_deg3_ordered ha₃ h32 h21; linarith

end Papers.arxiv_2610_13964
end
