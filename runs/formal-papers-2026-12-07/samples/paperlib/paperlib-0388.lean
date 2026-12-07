public section

noncomputable section

open Function Set TauCeti.Diffeology

open scoped ContDiff Topology Diffeology

universe u v w

namespace Diffeology

namespace PrincipalBundle

section Associated

variable {G B T : Type*} [Group G] [DiffeologicalSpace G] [IsDiffeologicalGroup G]
  [DiffeologicalSpace B] [DiffeologicalSpace T] [MulAction Gᵐᵒᵖ T]

section Pushforward

variable {H : Type*} [Group H]

namespace PushforwardTotal

variable {P : PrincipalBundle G B T} {α : G →* H}

@[simp, grind =] theorem proj_mk (p : T) (h : H) :
    proj (P := P) (α := α) (mk p h) = P.proj p := by rfl

end PushforwardTotal
end Pushforward
end Associated
end PrincipalBundle
end Diffeology
end
end
