public section

open Algebra IntermediateField IsCyclotomicExtension Module NumberField

namespace Papers.arxiv_2608_17056

section SubmoduleMpAndMtildeIndex

section CyclotomicSubfieldIndices

variable {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [NumberField L]
  [hL : IsCyclotomicExtension {p} ℚ L]

theorem relIndex_submoduleMtilde_submoduleMp (K : IntermediateField ℚ L) {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) (α : ℤ)
    (hp2 : p ≠ 2) :
    (submoduleMtilde K hζ u hu α).toAddSubgroup.relIndex
      (submoduleMp K hζ u hu α).toAddSubgroup = 2 := by
  have : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {p} ℚ L
  have : FiniteDimensional ℚ K := Module.Finite.left ℚ K L
  rw [submoduleMtilde_def, submoduleMp_def, relIndex_map_linearEquiv]
  exact relIndex_vecSubmoduleMtilde_vecSubmoduleMp hp2 Module.finrank_pos α

end CyclotomicSubfieldIndices
end SubmoduleMpAndMtildeIndex
end Papers.arxiv_2608_17056
end
