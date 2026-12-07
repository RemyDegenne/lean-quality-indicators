@[expose] public section

namespace Papers.arxiv_2505_19975

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

local instance instIsLieAbelianCommRing (K : Type*) [CommRing K] : IsLieAbelian K :=
  ⟨fun x y ↦ by
    change x * y - y * x = 0
    rw [mul_comm, sub_self]⟩

local instance instIsLieAbelianField (K : Type*) [Field K] : IsLieAbelian K :=
  inferInstance

namespace Dim1

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem isLieAbelian_of_finrank_le_one {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] (h : Module.finrank K L ≤ 1) : IsLieAbelian L :=
  Papers.arxiv_2505_19975.isLieAbelian_of_finrank_le_one h

end Dim1
end Papers.arxiv_2505_19975
end
