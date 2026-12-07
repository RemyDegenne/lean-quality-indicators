@[expose] public section

open scoped Matrix RealInnerProductSpace

namespace EuclideanGeometry

section QuadEdgeEquiv

@[simp, grind =]
theorem quadEdgeEquiv_symm_zero_one (h : (0 : Fin 4) < 1) :
    quadEdgeEquiv.symm ⟨(0, 1), h⟩ = 0 := rfl

end QuadEdgeEquiv
end EuclideanGeometry
end
