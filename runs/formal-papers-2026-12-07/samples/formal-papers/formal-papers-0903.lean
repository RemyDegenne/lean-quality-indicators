public section

namespace Papers.arxiv_2411_08284

open Matrix PaperLib.Matrix

open scoped InnerProductSpace Matrix

namespace Matrix

open _root_.Matrix

section RICAndBasicIneq

variable {m n : ℕ}

lemma HasRIPOfOrder.mono {A : Matrix (Fin m) (Fin n) ℝ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (h : HasRIPOfOrder A k₂) : HasRIPOfOrder A k₁ := (ric_mono A hk).trans_lt h

end RICAndBasicIneq
end Matrix
end Papers.arxiv_2411_08284
end
