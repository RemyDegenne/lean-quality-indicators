@[expose] public section

namespace SimpleGraph.MeklerGroup

open scoped commutatorElement

section CenterAndNilpotency

variable {V : Type*} {p : ℕ} {Γ : SimpleGraph V}

theorem center_eq_ker_abelianizationHom [Fact p.Prime] (hp : p ≠ 2) (hΓ : Γ.IsMeklerNice) :
    Subgroup.center (MeklerGroup p Γ) = (abelianizationHom p Γ).ker :=
  center_eq_ker_abelianizationHom_of_forall_exists_ne_not_adj hp hΓ.exists_ne_not_adj

end CenterAndNilpotency
end SimpleGraph.MeklerGroup
end
