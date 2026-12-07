public section

open Function

open scoped Pointwise Topology

namespace PaperLib.RepresentationTheory.Padic.GelfandKazhdanWhittaker

universe u v w

namespace SchwartzBruhat

section IndicatorsAndSpan

variable {X k : Type*} [TopologicalSpace X]

@[simp]
theorem compactOpenIndicator_apply_of_notMem [Zero k] [T2Space X] {U : Set X} (hUc : IsCompact U)
    (hUo : IsOpen U) (c : k) {x : X} (hx : x ∉ U) :
    compactOpenIndicator U hUc hUo c x = 0 := by
  classical exact Set.indicator_of_notMem hx (fun _ : X ↦ c)

end IndicatorsAndSpan
end SchwartzBruhat
end PaperLib.RepresentationTheory.Padic.GelfandKazhdanWhittaker
end
