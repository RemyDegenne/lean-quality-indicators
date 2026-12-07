public section

universe u v v' w

namespace Papers.arxiv_2103_01561

open FirstOrder FirstOrder.Language

section VarietyExtensions

variable {L : Language.{u, v}} {L' : Language.{u, v'}}

theorem mapUrsiniTerms_def (φ : L →ᴸ L') (ut : L.UrsiniTerms) :
    mapUrsiniTerms φ ut =
      ⟨ut.arity, φ.onTerm ut.zero, fun i ↦ φ.onTerm (ut.alpha i), φ.onTerm ut.theta⟩ := rfl

end VarietyExtensions
end Papers.arxiv_2103_01561
end
