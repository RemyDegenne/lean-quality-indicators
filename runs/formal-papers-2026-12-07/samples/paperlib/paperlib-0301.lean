@[expose] public section

open scoped BigOperators InnerProductSpace

namespace QuantumInformation

section RippleCarryAdder

@[simp] lemma rcaInitBits_rcaA (k a b j : ℕ) (hj : j < k) :
    rcaInitBits k a b (rcaA k j hj) = a.testBit j := by simp [rcaInitBits_def, rcaA, hj]

end RippleCarryAdder
end QuantumInformation
end
