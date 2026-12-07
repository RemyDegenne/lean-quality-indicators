@[expose] public section

namespace Papers.arxiv_2203_02990.HarmonicBalance

section HarmonicDecomposition

theorem highHarmonicPart_def {N φ : ℕ} (hφ : 1 ≤ φ) {E : Type*}
    (hFull : Fin (2 * (φ * N) + 1) → E) :
    highHarmonicPart hφ hFull = fun j ↦ hFull ⟨2 * N + 1 + j.val, by
      have h1 : 2 * (φ - 1) * N = 2 * ((φ - 1) * N) := mul_assoc 2 (φ - 1) N
      have h2 : (φ - 1) * N + N = φ * N := by
        zify [hφ]
        ring
      omega⟩ := rfl

end HarmonicDecomposition
end Papers.arxiv_2203_02990.HarmonicBalance
end
