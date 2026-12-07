@[expose] public section

namespace CategoryTheory

namespace G2Quantum

section TiltingSpec

open G2PowSubmod

lemma map_evPowCoeff {F F' : Type*} [Field F] [Field F'] {R : Subring F} (φ : R →+* F')
    {v : Fˣ} {v' : F'ˣ} (hvR : (v : F) ∈ R) (hvInvR : (v : F)⁻¹ ∈ R)
    (hφ : φ ⟨(v : F), hvR⟩ = (v' : F')) {n : ℕ} (q : g2FundPowIdx n) :
    φ ⟨evPowCoeff v q, evPowCoeff_mem hvR hvInvR q⟩ = evPowCoeff v' q := by
  have hm := congrFun (congrArg (fun L ↦ L (Pi.single (q, revPow n q) (1 : F')))
    (mapMat_evPowLin φ hvR hvInvR hφ n)) ()
  rw [mapMat_single] at hm
  have hsub : (⟨evPowLin v n (Pi.single (q, revPow n q) 1) (),
      (evPowLin_laurent v n).of_le (laurentSubring_le_of_mem hvR hvInvR) (q, revPow n q) ()⟩ :
      R) = ⟨evPowCoeff v q, evPowCoeff_mem hvR hvInvR q⟩ :=
    Subtype.ext (by simp [evPowLin_single])
  rw [hsub] at hm
  simpa [evPowLin_single] using hm

end TiltingSpec
end G2Quantum
end CategoryTheory
end
