public section

universe u v

namespace Order

open CategoryTheory TopologicalSpace PaperLib

namespace MValuation

section MapOps

variable {D E F : Type u} [PartialOrder D] [PartialOrder E] [PartialOrder F]

theorem map_def (f : ScottContinuousHom D E) :
    map f = kleisliExtend ((diracHom E).comp f) := by rfl

end MapOps
end MValuation
end Order
end
