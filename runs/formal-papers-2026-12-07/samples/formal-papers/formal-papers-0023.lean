public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2507_04358

theorem IsEDM.diag_eq_zero {ι : Type*} {D : Matrix ι ι ℝ} (hD : IsEDM D) (i : ι) :
    D i i = 0 := by
  rw [isEDM_iff] at hD; rcases hD with ⟨_, p, rfl⟩; exact distMatrix_apply_self p i

end Papers.arxiv_2507_04358
end
