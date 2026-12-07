public section

namespace Papers.arxiv_2209_04244

namespace SMSOFormula

variable {α Ψ : Type*} {k m n : ℕ}

@[simp]
theorem realizeBlocks_ex (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (bs : List (Fin (k + 1) → α)) (φ : SMSOFormula Ψ (m + 1) n)
    (v : Fin m → Fin bs.length) (V : Fin n → Set (Fin bs.length)) :
    (ex φ).RealizeBlocks 𝒜 bs v V ↔
      ∃ i : Fin bs.length, φ.RealizeBlocks 𝒜 bs (Fin.snoc v i) V :=
  Iff.rfl

end SMSOFormula
end Papers.arxiv_2209_04244
end
