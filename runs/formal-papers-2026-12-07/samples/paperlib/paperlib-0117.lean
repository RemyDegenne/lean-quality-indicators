@[expose] public section

namespace NumericalAnalysis

noncomputable section

namespace IntervalMatrix

section Rect

variable {m n : Type*}

@[simp, grind =]
theorem entry_ofEntry (f : m → n → RealInterval) (i : m) (j : n) :
    (ofEntry f).entry i j = f i j := by
  ext <;> simp

end Rect
end IntervalMatrix
end
end NumericalAnalysis
end
