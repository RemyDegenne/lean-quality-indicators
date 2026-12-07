public section

open scoped Matrix ContDiff

open TauCeti

namespace Papers.arxiv_1308_1092

noncomputable section

theorem ymFieldStrength_grassmannianConn_eq_zero_of_eq_dim {d N : ℕ}
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℂ N N}
    (hf : ContDiff ℝ 2 (fun y ↦ (f y).1)) (μ ν : Fin d) (x : Fin d → ℝ) :
    ymFieldStrength (grassmannianConn f) μ ν x = 0 := by
  rw [ymFieldStrength_grassmannianConn_eq_proj_commutator hf μ ν x]
  have hP : (fun y ↦ frameProjectorMat (f y)) = fun _ ↦ (1 : Matrix (Fin N) (Fin N) ℂ) :=
    funext fun y ↦ frameProjectorMat_eq_one_of_eq rfl (f y)
  have hd0 : ∀ α : Fin d, matPartialDeriv (fun y ↦ frameProjectorMat (f y)) α x = 0 := by
    intro α
    rw [hP]
    ext i j
    simp [matPartialDeriv_apply]
  rw [hd0 μ, hd0 ν]
  simp

end
end Papers.arxiv_1308_1092
end
