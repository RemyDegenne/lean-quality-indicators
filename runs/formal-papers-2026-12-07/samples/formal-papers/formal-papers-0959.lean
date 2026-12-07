public section

noncomputable section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2409_08898

section RieschJirauschek

theorem rieschIF4_taylor6_isCompletelyPositive (J : Matrix (Fin 6) (Fin 6) ℂ)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    Matrix.IsCompletelyPositive
      (ifRKSuperop (taylorFlow J 6) rieschJumpSuperop rk4Tableau Δt) :=
  rieschIF4_isCompletelyPositive (taylorFlow J 6) hΔt

end RieschJirauschek
end Papers.arxiv_2409_08898
end
end
