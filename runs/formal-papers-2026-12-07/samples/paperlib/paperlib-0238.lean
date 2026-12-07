public section

namespace PaperLib.Topology

section BishopSetTheory

universe u v w t

namespace BishopEquiv

variable {X : BishopSet.{u}} {Y : BishopSet.{v}} {Z : BishopSet.{w}}

theorem isSurjective_invFun (e : BishopEquiv X Y) : e.invFun.IsSurjective :=
  e.symm.isSurjective_toFun

end BishopEquiv
end BishopSetTheory
end PaperLib.Topology
end
