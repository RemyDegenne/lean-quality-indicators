public section

namespace PaperLib.Nat

open _root_.Nat

theorem IsErdosMoserSolution.one_le_exp {k m : ℕ} (h : IsErdosMoserSolution k m) : 1 ≤ k :=
  h.1

end PaperLib.Nat
end
