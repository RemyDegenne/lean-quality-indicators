@[expose] public section

namespace PackingPDP

section RoutesAndSOPPs

variable {N R : Type*}

@[simp, grind =] theorem length_routeArcs (κ : List N) : (routeArcs κ).length = κ.length - 1 := by
  simp [routeArcs_def, List.length_zip, List.length_tail]

end RoutesAndSOPPs
end PackingPDP
end
