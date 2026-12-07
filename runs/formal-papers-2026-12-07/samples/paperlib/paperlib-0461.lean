public section

namespace PaperLib.CubicMap

open Equiv Equiv.Perm Finset TauCeti

universe u

section FactorsAndCycles

variable (M : RibbonGraph.{u})

@[simp, grind =]
theorem twoFactorEdgeRev_apply_val (S : Finset M.Edge) (d : TwoFactorDart M S) :
    (twoFactorEdgeRev M S d).1 = M.edgeRev d.1 := (rfl)

end FactorsAndCycles
end PaperLib.CubicMap
end
