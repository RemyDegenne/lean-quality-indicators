public section

namespace Papers.arxiv_2107_10832

universe u v w

namespace ExpertiseModel

variable {X : Type u} {Atom : Type v}

@[simp]
theorem satisfiesSA_imp (M : ExpertiseModel X Atom) (x : X) (φ ψ : FormulaSA Atom) :
    M.SatisfiesSA x (φ.imp ψ) ↔ (M.SatisfiesSA x φ → M.SatisfiesSA x ψ) := by
  change ¬ (M.SatisfiesSA x φ ∧ ¬ M.SatisfiesSA x ψ) ↔ _
  tauto

end ExpertiseModel
end Papers.arxiv_2107_10832
end
