public section

namespace Papers.arxiv_2311_13679

open Finset Matrix Cslib Cslib.BitString Cslib.Quantum

open scoped BigOperators NNReal Kronecker ComplexOrder

theorem QNC0Circuit.ofAncillaFree_circuit {n : ℕ} (C : LayeredQCircuit n) :
    (QNC0Circuit.ofAncillaFree C).circuit = C := rfl

end Papers.arxiv_2311_13679
end
