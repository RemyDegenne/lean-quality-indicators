@[expose] public section

open Matrix Complex

open scoped Kronecker Real

namespace Papers.arxiv_2211_07568

theorem normalVec1_dot_normal {n t : Fin 2 → ℝ} (hnt : n ⬝ᵥ t = 0) (Θ : ℝ) :
    normalVec1 t Θ ⬝ᵥ ![n 0, n 1, 0] = 0 := by
  have hnt' : n 0 * t 0 + n 1 * t 1 = 0 := by
    simpa [dotProduct, Fin.sum_univ_two] using hnt
  simp only [normalVec1, dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one,
    cons_val_two, tail_cons, head_cons]
  linear_combination Real.cos Θ * hnt'

end Papers.arxiv_2211_07568
end
