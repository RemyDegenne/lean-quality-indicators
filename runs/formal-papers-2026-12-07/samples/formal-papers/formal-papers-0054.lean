public section

open Finset Matrix MeasureTheory Set

open Cslib.GameTheory

namespace Papers.arxiv_2608_18067

section Normalization

theorem gadgetScaleC_pos {n : ℕ} (hn : 1 ≤ n) (M : ℕ) : 0 < gadgetScaleC n M := by
  rw [gadgetScaleC_eq_poly hn]
  positivity

end Normalization
end Papers.arxiv_2608_18067
end
