public section

open scoped TensorProduct Coalgebra

open TauCeti TauCeti.ComoduleAlgebra

namespace PaperLib.RingTheory.Noncommutative.QuantumPrincipalBundles

section TrivialBundleStrongConnection

variable (R H B₀ : Type*) [CommSemiring R] [Semiring H] [HopfAlgebra R H] [Semiring B₀]
  [Algebra R B₀]

theorem isStrongConnection_trivialConnectionMap
    (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)) :
    let _ := trivialBundle R H B₀
    IsStrongConnection R H (B₀ ⊗[R] H) hS (trivialConnectionMap R H B₀) := by
  dsimp only
  let _ := trivialBundle R H B₀
  rw [← toLinearMap_trivialStrongConnection (R := R) (H := H) (B₀ := B₀) (hS := hS)]
  exact (trivialStrongConnection R H B₀ hS).isStrongConnection

end TrivialBundleStrongConnection
end PaperLib.RingTheory.Noncommutative.QuantumPrincipalBundles
end
