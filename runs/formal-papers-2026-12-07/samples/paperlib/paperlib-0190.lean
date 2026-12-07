public section

namespace NaryHyper

namespace HyperQuotient

section HomAndIso

variable {G : Type*} {m n : ℕ} [CommKrasnerMnHyperring G m n]

theorem idealOrderIso_symm_bot (A : NaryHyperideal G m n) :
    (idealOrderIso A).symm ⊥ = ⟨A, le_rfl⟩ :=
  Subtype.ext ker_mkHom

end HomAndIso
end HyperQuotient
end NaryHyper
end
