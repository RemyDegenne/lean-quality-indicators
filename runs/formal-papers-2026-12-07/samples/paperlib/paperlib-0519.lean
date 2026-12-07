public section

namespace PaperLib.FieldTheory.MuTwoPontryaginKummerInterop

open _root_.IntermediateField _root_.Polynomial

open PaperLib.FieldTheory.KummerKrullRadical

universe u v

section RootSignMultiplicative

variable {K : Type u} [Field K]

section FiniteExtChar

variable {L : Type u} [Field L] [Algebra K L] [FiniteDimensional K L]

@[scoped simp]
theorem galoisKummerCharacter_inv (σ : L →ₐ[K] SeparableClosure K) {a : Lˣ}
    {r : SeparableClosure K} (hr : r ^ 2 = σ (a : L))
    (hr' : r⁻¹ ^ 2 = σ ((a⁻¹ : Lˣ) : L)) :
    TauCeti.galoisKummerCharacter σ a⁻¹ r⁻¹ hr' =
      (TauCeti.galoisKummerCharacter σ a r hr)⁻¹ := by
  ext γ
  simp only [MonoidHom.inv_apply, toAdd_inv, TauCeti.toAdd_galoisKummerCharacter, rootSign_inv]
  exact (CharTwo.neg_eq _).symm

end FiniteExtChar
end RootSignMultiplicative
end PaperLib.FieldTheory.MuTwoPontryaginKummerInterop
end
