@[expose] public section

open MeasureTheory TauCeti.Probability

open scoped Matrix RealInnerProductSpace

namespace ProbabilityTheory

section ConstrainedOLSAndWaldF

section ConstrainedDefinitions

variable {N K Q : Type*} [Fintype N] [Fintype K] [DecidableEq K] [Fintype Q] [DecidableEq Q]

@[simp, grind =]
lemma linearFStat_apply
    (X : Matrix N K ℝ) (R : Matrix Q K ℝ) (r : Q → ℝ) (y : N → ℝ) :
    linearFStat X R r y =
      ((olsObjective X y (constrainedOlsEstimate X R r y) -
          olsObjective X y (multipleOlsEstimate X y)) / Fintype.card Q) /
        (olsObjective X y (multipleOlsEstimate X y) / (Fintype.card N - Fintype.card K)) := rfl

end ConstrainedDefinitions
end ConstrainedOLSAndWaldF
end ProbabilityTheory
end
