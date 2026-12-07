public section

namespace PaperLib.Nat

open _root_.Nat

@[simp]
theorem chungGrahamEval_single (i c : ℕ) :
    chungGrahamEval (Finsupp.single i c) = c * fib (i + 2) := by
  simp [chungGrahamEval_def]

end PaperLib.Nat
end
