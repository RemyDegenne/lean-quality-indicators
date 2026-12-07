public section

namespace LieAlgebra

namespace Virasoro

namespace Verma

section LinearStructure

variable {K : Type*} [CommRing K] {c Δ : K}

@[simp, grind =] theorem sub_toFinsupp (x y : Verma K c Δ) :
    (x - y).toFinsupp = x.toFinsupp - y.toFinsupp := by rfl

end LinearStructure
end Verma
end Virasoro
end LieAlgebra
end
