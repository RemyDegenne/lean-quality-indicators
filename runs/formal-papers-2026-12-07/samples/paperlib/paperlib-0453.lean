@[expose] public section

section BranchingBisimulationAndApartness

universe u v ι

namespace SetRel

variable {X : Type u} {A : Type v}

@[symm]
theorem BranchingApart.symm {T : A → SetRel X X} {τ : A} {x y : X}
    (h : BranchingApart T τ x y) : BranchingApart T τ y x :=
  fun R hR ↦ hR.symm (h R hR)

end SetRel
end BranchingBisimulationAndApartness
end
