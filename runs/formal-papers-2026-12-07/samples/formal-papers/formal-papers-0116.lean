public section

open MeasureTheory Set Filter

open scoped ENNReal

namespace Papers.arxiv_2607_04361

theorem memLinfIci0_const (c : ℝ) : MemLinfIci0 (fun _ ↦ c) := by
  rw [memLinfIci0_def]; exact memLp_top_const c

end Papers.arxiv_2607_04361
end
