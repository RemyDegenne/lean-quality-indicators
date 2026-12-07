@[expose] public section

open TauCeti

open TauCeti.HeegaardRegionSystem (coe_spincHatDifferential_apply
  hatCoefficient_ne_zero_imp_sameSpinc hatDifferential_apply mem_hatDomains_iff
  mem_spincChainPiece_iff nonempty_hatDomains_of_hatCoefficient_ne_zero
  sameSpinc_iff_exists_isDomainBetween spincHatHomologyMk_eq_zero_iff spincMk_eq_iff)

namespace HeegaardRegionSystem

section MaslovParity

variable {n : ℕ} {Point Region Basepoint : Type*}
  (H : HeegaardRegionSystem n Point Region Basepoint)
  [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint]

section ParityHomologyAndEuler

variable [Subsingleton Basepoint] {χ : Region → ℤ} (z : Basepoint)
  (hχ : ∑ r, χ r - Fintype.card Point = 2 - 2 * (n : ℤ))
  {x₀ : H.Generator} (hP : H.periodicMaslovIndices χ x₀ ≤ AddSubgroup.zmultiples (2 : ℚ))

include z hχ hP

theorem spincParityChainProj_one_spincHatDifferential
    (c : H.spincChainPiece (H.spincMk x₀)) :
    spincParityChainProj H χ x₀ 1 (H.spincHatDifferential χ (H.spincMk x₀) c) =
      spincHatDifferentialEven H z hχ hP (spincParityChainProj H χ x₀ 0 c) := by
  classical
  have hdecomp : c = spincParityChainIncl H χ x₀ 0 (spincParityChainProj H χ x₀ 0 c) +
      spincParityChainIncl H χ x₀ 1 (spincParityChainProj H χ x₀ 1 c) :=
    ((spincChainPieceEquivParityProd H χ x₀).symm_apply_apply c).symm
  let d₀ := spincHatDifferentialEven H z hχ hP (spincParityChainProj H χ x₀ 0 c)
  let d₁ := spincHatDifferentialOdd H z hχ hP (spincParityChainProj H χ x₀ 1 c)
  have hd : H.spincHatDifferential χ (H.spincMk x₀) c =
      spincParityChainIncl H χ x₀ 1 d₀ + spincParityChainIncl H χ x₀ 0 d₁ := by
    apply Subtype.ext
    change H.hatDifferential χ c.1 =
      (H.hatDifferential χ (spincParityChainProj H χ x₀ 0 c).1 : H.Generator →₀ ZMod 2) +
        H.hatDifferential χ (spincParityChainProj H χ x₀ 1 c).1
    have hcval : c.1 = (spincParityChainProj H χ x₀ 0 c).1 +
        (spincParityChainProj H χ x₀ 1 c).1 := congrArg Subtype.val hdecomp
    rw [hcval, map_add]
  rw [hd, map_add, spincParityChainProj_incl_same,
    spincParityChainProj_incl_ne _ _ _ zero_ne_one, add_zero]

end ParityHomologyAndEuler
end MaslovParity
end HeegaardRegionSystem
end
