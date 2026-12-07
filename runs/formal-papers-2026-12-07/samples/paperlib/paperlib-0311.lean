public section

open scoped Polynomial

namespace PaperLib.Polynomial

open _root_.Polynomial

section BasicDefs

variable {P : ℝ[X]}

lemma pairwise_le_sortedRootsAsc (P : ℝ[X]) : (sortedRootsAsc P).Pairwise (· ≤ ·) :=
  Multiset.pairwise_sort P.roots (· ≤ ·)

end BasicDefs
end PaperLib.Polynomial
end
