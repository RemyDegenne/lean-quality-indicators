public section

namespace Papers.arxiv_2602_14037

open Matrix Cslib.Logic.RealArithmetic Cslib.Complexity Turing.MultiTapeTM

open Turing.MultiTapeTM.ComputableInPolyTime

theorem evalGatesList_at_mul {n : ℕ} (y : Fin n → ℝ) (gs newGs : List ArithGate)
    {idx l r : ℕ} (hidx : idx < newGs.length) (hg : newGs[idx] = .mul l r)
    (hl : l < gs.length + idx) (hr : r < gs.length + idx) :
    (evalGatesList y (gs ++ newGs)).getD (gs.length + idx) 0 =
      (evalGatesList y (gs ++ newGs)).getD l 0 * (evalGatesList y (gs ++ newGs)).getD r 0 := by
  rw [evalGatesList_append_step y gs newGs idx hidx, hg]
  simp [List.getD_eq_getElem?_getD, hl, hr]

end Papers.arxiv_2602_14037
end
