public section

open Module TensorProduct

namespace PaperLib

namespace Algebra

open _root_.Algebra

section Prod

variable {R S T : Type*} [CommRing R] [Ring S] [Algebra R S] [Module.Finite R S]
  [Module.Projective R S] [Ring T] [Algebra R T] [Module.Finite R T] [Module.Projective R T]

@[simp, grind =]
theorem projectiveNormUnits_prod_apply (u : Sˣ) (v : Tˣ) :
    projectiveNormUnits R (MulEquiv.prodUnits.symm (u, v)) =
      projectiveNormUnits R u * projectiveNormUnits R v := by
  ext; exact projectiveNorm_prod_apply (u : S) (v : T)

end Prod
end Algebra
end PaperLib
end
