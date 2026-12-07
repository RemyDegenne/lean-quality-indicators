public section

noncomputable section

open Set

namespace Papers.arxiv_2605_19992

@[simp] theorem partialX_refLiftH_one {N : ℕ} (P : MASParams N) (r : ℝ → ℝ) (t : ℝ) :
    partialX (refLiftH P r) 1 t = -P.l * refLiftH P r 1 t := by
  rw [refLiftH_one, refLiftH_eq_quadLift, partialX_quadLift _ _ ⟨zero_le_one, le_rfl⟩]; ring

end Papers.arxiv_2605_19992
end
end
