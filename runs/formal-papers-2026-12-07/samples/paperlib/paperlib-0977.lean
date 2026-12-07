public section

namespace PaperLib.LocallyConvex

open Filter Set Topology UniformSpace

open scoped ComplexOrder ENNReal NNReal

section FrechetAlgebras

namespace IsFrechetAlgebra

section Basic

variable {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [NonUnitalRing A] [Module 𝕜 A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [UniformSpace A]

theorem continuous_mul [h : IsFrechetAlgebra 𝕜 A] : Continuous (fun p : A × A ↦ p.1 * p.2) :=
  h.continuousMul.continuous_mul

end Basic
end IsFrechetAlgebra
end FrechetAlgebras
end PaperLib.LocallyConvex
end
