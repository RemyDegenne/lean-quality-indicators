namespace Papers.arxiv_2507_18434

open Asymptotics Filter

public section

noncomputable section

theorem polyEval_apply (x s u : ℝ) (ts : List (ℝ × ℕ × ℕ × ℕ)) :
    polyEval x s u ts =
      (ts.map fun t ↦ t.1 * x ^ t.2.1 * s ^ t.2.2.1 * u ^ t.2.2.2).sum := by rfl

end
end
end Papers.arxiv_2507_18434
