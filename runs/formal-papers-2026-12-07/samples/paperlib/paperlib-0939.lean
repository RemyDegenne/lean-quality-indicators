public section

namespace VectorLattice

open PaperLib (RieszHom)

open PaperLib.VectorLattice

universe u v

namespace DedekindCompletion

section RieszHomExtension

variable {E F : Type*}
  [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E]
  [IsArchimedeanLatticeGroup E]
  [AddCommGroup F] [ConditionallyCompleteLattice F] [IsOrderedAddMonoid F]
  [Module ℝ F] [PosSMulMono ℝ F]

theorem isRegularHom_rieszHomExt (T : RieszHom ℝ E F) (hT : IsOrderContinuous T) :
    IsRegularHom (rieszHomExt T hT) :=
  IsOrderContinuous.isRegularHom (isOrderContinuous_rieszHomExt T hT)

end RieszHomExtension
end DedekindCompletion
end VectorLattice
end
