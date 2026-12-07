public section

open MulOpposite

open scoped TensorProduct

namespace NilHecke

namespace DemazureOperator

section CoreBimodules

variable {R : Type*} [CommRing R] (D : DemazureOperator R)

theorem finrank_wallBimodule_left [Nontrivial R] {Λ : R} (hΛ : D.demazure Λ = 1) :
    Module.finrank R D.WallBimodule = 2 := by
  rw [Module.finrank_eq_card_basis (D.wallLeftBasis hΛ), Fintype.card_fin]

end CoreBimodules
end DemazureOperator
end NilHecke
end
