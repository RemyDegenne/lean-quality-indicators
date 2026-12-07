public section

namespace PaperLib.Computability

open scoped BigOperators ENNReal

open Cslib.Probability

section SupportAndNorm

@[simp]
lemma mem_l0Support_iff {N : ℕ} {X : Fin N → ℤ} {j : Fin N} :
    j ∈ l0Support X ↔ X j ≠ 0 := by
  simp only [l0Support, Finset.mem_filter, Finset.mem_univ, true_and]

end SupportAndNorm
end PaperLib.Computability
end
