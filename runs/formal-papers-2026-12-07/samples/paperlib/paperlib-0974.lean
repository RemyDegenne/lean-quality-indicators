public section

open scoped Polynomial

namespace PaperLib.Polynomial

open _root_.Polynomial

section ClosureAndAffine

variable {P Q : ℝ[X]}

lemma affineComp_def (P : ℝ[X]) (a b : ℝ) : affineComp P a b = P.comp (C a * X + C b) := rfl

end ClosureAndAffine
end PaperLib.Polynomial
end
