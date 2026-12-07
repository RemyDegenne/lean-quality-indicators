public section

namespace GameTheory

section HammingAndQuotientMetric

variable {V C : Type*}

theorem reducedProfileDist_mk_le [Fintype V] [DecidableEq C] (u u' : V → C) :
    reducedProfileDist ⟦u⟧ ⟦u'⟧ ≤ profileHammingDist u u' :=
  Nat.sInf_le ⟨u, u', rfl, rfl, rfl⟩

end HammingAndQuotientMetric
end GameTheory
end
