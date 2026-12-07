public section

open MeasureTheory Set Filter

open scoped Topology ENNReal

namespace Papers.arxiv_2102_04398

theorem supNormPos_add_le {f g : ℝ → ℝ} (hf : IsBoundedOnPos f) (hg : IsBoundedOnPos g) :
    supNormPos (f + g) ≤ supNormPos f + supNormPos g := by
  refine (supNormPos_le_iff (hf.add hg)
    (add_nonneg (supNormPos_nonneg hf) (supNormPos_nonneg hg))).mpr fun x hx ↦ ?_
  exact (abs_add_le (f x) (g x)).trans
    (add_le_add (abs_le_supNormPos hf hx) (abs_le_supNormPos hg hx))

end Papers.arxiv_2102_04398
end
