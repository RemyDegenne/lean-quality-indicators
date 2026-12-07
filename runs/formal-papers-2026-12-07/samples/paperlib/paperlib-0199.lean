public section

open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Matrix Topology

namespace CStarAlgebra

namespace TwistedDiscreteCrossedProduct

section Unital

variable {G A : Type*} [Group G] [TopologicalSpace G] [CStarAlgebra A]

section Implicit

variable {α : TauCeti.CStarAction G A} {ω : GroupTwoCocycle G}

@[simp, grind =] theorem liftEquiv_apply {B : Type*} [CStarAlgebra B]
    (g : TwistedDiscreteCrossedProduct α ω →⋆ₐ[ℂ] B) (f : TwistedFinsuppAlgebra α ω) :
    liftEquiv g f = g (ofAlgHom α ω f) := by rw [liftEquiv, ofAlgHom]; rfl

end Implicit
end Unital
end TwistedDiscreteCrossedProduct
end CStarAlgebra
end
