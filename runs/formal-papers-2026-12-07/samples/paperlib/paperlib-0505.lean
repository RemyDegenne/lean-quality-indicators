public section

universe u v w

namespace PaperLib.OrderType

open _root_.OrderType PaperLib

section ClosureAndRank

theorem vdRank_le_iff {o : OrderType.{u}} (ho : IsVeryDiscrete o) {α : Ordinal.{u}} :
    vdRank o ≤ α ↔ IsVeryDiscreteAt α o :=
  ⟨fun h ↦ (isVeryDiscreteAt_vdRank ho).mono h, vdRank_le_of_isVeryDiscreteAt⟩

end ClosureAndRank
end PaperLib.OrderType
end
