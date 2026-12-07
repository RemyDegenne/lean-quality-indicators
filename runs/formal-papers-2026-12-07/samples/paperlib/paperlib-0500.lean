public section

universe u v w w'

namespace MultiModal

section FormulaCoding

namespace Formula

section SubstList

variable {I P P' : Type*}

lemma substList_def [DecidableEq P] (pairs : List (P × Formula I P')) (fb : P → Formula I P')
    (φ : Formula I P) : φ.substList pairs fb =
      φ.subst (fun q ↦ match pairs.lookup q with | some χ => χ | none => fb q) := by
  unfold substList; rfl

end SubstList
end Formula
end FormulaCoding
end MultiModal
end
