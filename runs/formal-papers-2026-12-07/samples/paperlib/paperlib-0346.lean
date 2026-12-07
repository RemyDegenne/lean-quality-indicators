@[expose] public section

open Filter Set

open scoped Matrix Topology

namespace ODE

section SwitchingBridges

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem IsVisibleTangency.lieDeriv_eq_zero {F : E → E} {H : E → ℝ} {positiveSide : Bool}
    {x : E} (h : IsVisibleTangency F H positiveSide x) : lieDeriv F H x = 0 :=
  h.2.2.2.2.1

end SwitchingBridges
end ODE
end
