public section

namespace Papers.arxiv_2605_18885

section CounterexamplesG2

theorem literalAlg1_equal_extrema_counterexample :
    runLiteralAlg1 counterexampleEqualExtremaSeq =
      [(.val g2One, .negInf), (.val g2One, .val g2Zero), (.val g2One, .val g2Zero)] ∧
    extremumStackStrict counterexampleEqualExtremaSeq =
      [(g2One, g2Zero), (g2One, g2Zero)] ∧
    ¬ IsValidExtremumStack (extremumStackStrict counterexampleEqualExtremaSeq) ∧
    extremumStack counterexampleEqualExtremaSeq = [(g2One, g2Zero)] ∧
    IsValidExtremumStack (extremumStack counterexampleEqualExtremaSeq) := by
  have hlit : runLiteralAlg1 counterexampleEqualExtremaSeq =
      [(.val g2One, .negInf), (.val g2One, .val g2Zero), (.val g2One, .val g2Zero)] := by
    rw [runLiteralAlg1_def, runLiteralAlg1State_def, counterexampleEqualExtremaSeq_def]
    simp [GridSeq.head_def, GridSeq.tail_def, litStep_flat_up, litStep_up_down, litStep_down_one,
      litStep_up_down_loop]
  have hstr : extremumStackStrict counterexampleEqualExtremaSeq =
      [(g2One, g2Zero), (g2One, g2Zero)] := by
    rw [extremumStackStrict_def, runStackStrict_def, counterexampleEqualExtremaSeq_def]
    simp [GridSeq.head_def, GridSeq.tail_def, stepStrict_flat_up, stepStrict_up_down,
      stepStrict_down_one, stepStrict_up_down_loop, finalizeStackStrict_def, popWhileMinStrict_cons]
  have hnotval : ¬ IsValidExtremumStack (extremumStackStrict counterexampleEqualExtremaSeq) := by
    rw [hstr, isValidExtremumStack_iff]
    rintro ⟨hmax, -, -⟩
    simp only [List.map_cons, List.pairwise_cons, List.mem_cons] at hmax
    exact lt_irrefl _ (hmax.1 _ (Or.inl rfl))
  have hext : extremumStack counterexampleEqualExtremaSeq = [(g2One, g2Zero)] := by
    rw [extremumStack_def, runStack_def, counterexampleEqualExtremaSeq_def]
    simp [GridSeq.head_def, GridSeq.tail_def, step_flat_up, step_up_down, step_down_one,
      step_up_down_loop, finalizeStack_def]
  exact ⟨hlit, hstr, hnotval, hext, extremumStack_isValid counterexampleEqualExtremaSeq⟩

end CounterexamplesG2
end Papers.arxiv_2605_18885
end
