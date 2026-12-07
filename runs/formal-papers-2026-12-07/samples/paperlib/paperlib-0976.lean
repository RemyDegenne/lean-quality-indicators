public section

open scoped TensorProduct DirectSum

namespace TauCeti.Hodge

universe u v w

section TateMixed

@[simp, grind =]
theorem tateMixed_WQ (m k : ℤ) :
    (tateMixed m).WQ k = concentratedWeightFiltration ℚ (-2 * m) k := by
  rw [tateMixed_def, MixedHodgeStructure.ofPure_WQ]

end TateMixed
end TauCeti.Hodge
end
