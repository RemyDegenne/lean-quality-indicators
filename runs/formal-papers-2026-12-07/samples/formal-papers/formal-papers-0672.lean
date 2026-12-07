public section

open Filter MeasureTheory PaperLib.MeasureTheory Set

open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2110_02761

section OrliczOfTail

lemma orliczOfTail_def (T : ℝ → ℝ) :
    orliczOfTail T = fun u ↦ if u ≤ 0 then 0 else if u < 1 then u ^ 2 / T u else 1 / T u := by
  rfl

end OrliczOfTail
end Papers.arxiv_2110_02761
end
