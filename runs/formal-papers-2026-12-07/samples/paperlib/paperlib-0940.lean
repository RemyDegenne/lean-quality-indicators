public section

open DyckStep Finset

namespace PaperLib.DyckStep

scoped instance instNontrivial : Nontrivial DyckStep :=
  ⟨⟨U, D, by decide⟩⟩

@[simp, grind =]
theorem flip_U : flip U = D := (rfl)

end PaperLib.DyckStep
end
