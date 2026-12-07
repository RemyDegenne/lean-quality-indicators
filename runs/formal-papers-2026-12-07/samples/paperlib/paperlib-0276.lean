public section

universe u v w

open FirstOrder FirstOrder.Language

namespace PaperLib.FirstOrder.Language

namespace QFReductionDetail

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

@[simp]
lemma evalPoly_cons {n : ℕ} (t : List (MAFactor L M n))
    (p : List (List (MAFactor L M n))) (a : Fin n → M) :
    evalPoly (t :: p) a = Bool.xor (evalTerm t a) (evalPoly p a) := rfl

end QFReductionDetail
end PaperLib.FirstOrder.Language
end
