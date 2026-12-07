@[expose] public section

open scoped NumberField Polynomial symmDiff

open IsDedekindDomain (HeightOneSpectrum)

namespace ChebotarevFrobeniusRigidity

section GlobalGaloisCharZeroRigidity

variable {K L E V₁ V₂ : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [Field E] [CharZero E]
  [AddCommGroup V₁] [Module E V₁] [FiniteDimensional E V₁]
  [AddCommGroup V₂] [Module E V₂] [FiniteDimensional E V₂]

theorem charpoly_eq_of_conjClassTrace_eq_outside
    {ρ₁ : Representation E (L ≃ₐ[K] L) V₁} {ρ₂ : Representation E (L ≃ₐ[K] L) V₂}
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite)
    (htrace : ∀ C : ConjClasses (L ≃ₐ[K] L),
      (NumberField.Chebotarev.frobeniusPrimeSet K L C \ S).Nonempty →
        conjClassTrace ρ₁ C = conjClassTrace ρ₂ C)
    (σ : L ≃ₐ[K] L) : (ρ₁ σ).charpoly = (ρ₂ σ).charpoly :=
  charpoly_eq_of_character_eq (character_eq_of_conjClassTrace_eq_outside hS htrace) σ

end GlobalGaloisCharZeroRigidity
end ChebotarevFrobeniusRigidity
end
