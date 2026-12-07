public section

noncomputable section

namespace Papers.arxiv_2509_22860

open MeasureTheory Set

theorem stepEvent_def {n : ℕ} (arrival : ℕ → Fin n) (sMin : ℝ) (k : ℕ) :
    stepEvent arrival sMin k =
      sInf {e : ℕ | k + 1 ≤ (ctrlTrace arrival sMin (e + 1)).iter} := by rfl

end Papers.arxiv_2509_22860
end
end
