public section

namespace PaperLib.FinNFA

universe u u₁ u₂ v w

section AtomChains

variable {Var : Type u} {Var₁ : Type u₁} {Var₂ : Type u₂} {A : Type v} {V : Type w}

theorem AtomChain.condense_full {M : FinNFA (TwoWayLetter A)}
    {q₀ qₙ : Fin M.stateCount} {x y : Var}
    {chain : List (Var × Language (TwoWayLetter A) × Var)}
    (_h : AtomChain M q₀ x chain y qₙ) :
    AtomChain M q₀ x [(x, M.sublanguage q₀ qₙ, y)] y qₙ :=
  AtomChain.single (AtomStep.sublanguage M q₀ qₙ)

end AtomChains
end PaperLib.FinNFA
end
