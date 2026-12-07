public section

namespace Papers.pascal_triangle_arithmetique_1654

open Finset

theorem consequence_1_perp (g p : ℕ) (hp : 1 ≤ p) : pascalCell g p 1 = g := by
  induction p with
  | zero => omega
  | succ p' ih =>
    cases p' with
    | zero => simp [pascalCell]
    | succ p'' => simp [pascalCell, ih (by omega)]

end Papers.pascal_triangle_arithmetique_1654
end
