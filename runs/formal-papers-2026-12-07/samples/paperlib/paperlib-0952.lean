public section

namespace PaperLib

namespace AddCommGroup

section PureClosure

variable {A : Type*} [AddCommGroup A]

theorem le_pureClosure (M : Submodule ℤ A) : M ≤ pureClosure M :=
  fun _ hx ↦ ⟨1, one_pos, by simpa using hx⟩

end PureClosure
end AddCommGroup
end PaperLib
end
