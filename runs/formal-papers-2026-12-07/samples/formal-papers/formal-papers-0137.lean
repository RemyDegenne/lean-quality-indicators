@[expose] public section

namespace Papers.arxiv_2107_05139

theorem cellHeight_eq_faceMidpoint_sub (P : TMPParams) (p : EuclideanSpace ℝ (Fin 2))
    (s : CellPhase) :
    cellHeight P s = (faceMidpoint P p s faceTop - faceMidpoint P p s faceBottom) 1 := by
  simp only [cellHeight_def, faceMidpoint_zero, faceMidpoint_three, PiLp.sub_apply,
    PiLp.add_apply, PiLp.smul_apply, horizVec_one, smul_eq_mul, mul_zero, add_zero, greenVec_one,
    blueVec_one]
  ring

end Papers.arxiv_2107_05139
end
