public section

namespace PaperLib.Polynomial

open _root_.Polynomial

section DiffMatrix

lemma pieceSquareDerivControlPoints_apply {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (N : ℕ) (a b : ℝ) (c : Fin (N + 1) → E) (m : Fin (N + 1)) :
    pieceSquareDerivControlPoints N a b c m =
      ∑ i : Fin (N + 1), bernsteinSquareDiffMatrix N a b i m • c i := by rfl

end DiffMatrix
end PaperLib.Polynomial
end
