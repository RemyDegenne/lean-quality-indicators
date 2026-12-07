@[expose] public section

noncomputable section

open scoped BigOperators TensorProduct

namespace TauCeti

section PolyBarComplex

@[simp, grind =]
theorem NonzeroExp.totalDeg_single {n : ℕ} (i : Fin n) : (NonzeroExp.single i).totalDeg = 1 := by
  simp [NonzeroExp.totalDeg, NonzeroExp.single, Finsupp.single_apply]

end PolyBarComplex
end TauCeti
end
end
