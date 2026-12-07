public section

open scoped Monoid.Coprod Pointwise

universe u v w

namespace PaperLib.ClaphamEmbedding

section Definition

theorem isStronglyBenign_def {G : Type u} [Group G] (H : Subgroup G) :
    IsStronglyBenign H =
      ∃ (K : Type u) (_ : Group K) (_ : Group.IsFinitelyPresented K) (ι : G →* K) (L : Subgroup K),
        Group.HasSolvableWordProblem K ∧ Function.Injective ι ∧ Group.FG L ∧
        ι.range ⊓ L = H.map ι ∧ Group.HasDecidableMem (L : Set K) ∧
        Group.HasDecidableMem (ι.range : Set K) ∧
        Group.HasDecidableMem ((ι.range : Set K) * (L : Set K)) := rfl

end Definition
end PaperLib.ClaphamEmbedding
end
