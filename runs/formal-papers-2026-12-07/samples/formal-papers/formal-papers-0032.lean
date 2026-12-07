@[expose] public section

namespace Papers.arxiv_2411_05391

open scoped Polynomial

@[simp, grind =]
lemma simplexHomeomorphCoords_apply_coe (s : Convexity.StdSimplex ℝ (Fin 2)) :
    (simplexHomeomorphCoords s : ℝ × ℝ) = (s.weights 0, s.weights 1) := rfl

end Papers.arxiv_2411_05391
end
