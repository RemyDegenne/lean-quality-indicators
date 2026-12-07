@[expose] public section

namespace Papers.arxiv_2503_19275

theorem det2_add_right (u w₁ w₂ : Fin 2 → ℝ) :
    det2 u (w₁ + w₂) = det2 u w₁ + det2 u w₂ := by simp [det2]; ring

end Papers.arxiv_2503_19275
end
