public section

open scoped commutatorElement

universe u v w

namespace Group

namespace IsNIsoclinic

variable {n : ℕ} {G : Type u} {H : Type v} {K : Type w} [Group G] [Group H] [Group K]

theorem trans (h₁ : IsNIsoclinic n G H) (h₂ : IsNIsoclinic n H K) : IsNIsoclinic n G K :=
  h₁.elim fun e₁ ↦ h₂.elim fun e₂ ↦ ⟨e₁.trans e₂⟩

end IsNIsoclinic
end Group
end
