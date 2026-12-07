public section

open _root_.AddMonoidAlgebra

noncomputable section

namespace PaperLib.AddMonoidAlgebra

section MirrorDelPezzo

@[simp, grind =] theorem coeff_zero_diamondMirrorPoly : diamondMirrorPoly.coeff 0 = 0 := by
  simp only [diamondMirrorPoly_def, coeff_add, Finsupp.add_apply, coeff_single,
    Finsupp.single_apply]; decide

end MirrorDelPezzo
end PaperLib.AddMonoidAlgebra
end
end
