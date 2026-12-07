@[expose] public section

namespace CategoryTheory

namespace G2Quantum

section TiltingCat

open G2PowSubmod MonoidalCategory ExactPairing TauCeti

theorem pSpecPieri_orth (k : ℕ) (hk : 1 ≤ k) (μ : ℕ × ℕ) (hμ : g2LenNat μ ≤ k)
    {ν₁ ν₂ : ℕ × ℕ} (hν₁ : ν₁ ∈ g2PieriWeights μ) (hν₂ : ν₂ ∈ g2PieriWeights μ)
    (hne : ν₁ ≠ ν₂) :
    (pSpecPieri k hk μ hμ ν₂ hν₂).comp (pSpecPieri k hk μ hμ ν₁ hν₁) = 0 := by
  have hM₁ := submodTensorV_isotypic_hasMatEntries k hk μ hμ hν₁
  have hM₂ := submodTensorV_isotypic_hasMatEntries k hk μ hμ hν₂
  rw [pSpecPieri, pSpecPieri,
    ← lusModHom_mapMat_comp (evalAt (g2RootOfUnity k)) _ _ _ _ _ hM₂ hM₁]
  have hzero : ((submodTensorV (g2IrredSubmod μ)).isotypic ν₂).proj.comp
      ((submodTensorV (g2IrredSubmod μ)).isotypic ν₁).proj = 0 :=
    G2PowSubmod.proj_comp_of_le_orth (isotypic_orth_of_ne _ hne)
  have hz := lusModHom_mapMat_zero (evalAt (g2RootOfUnity k))
    (mem_ratFuncAt_X (g2RootOfUnity k)) (mem_ratFuncAt_g2RatParam_inv k)
    (evalAt_g2RatParam_eq k) (g2LenNat μ + 1) (g2LenNat μ + 1)
  rw [← hz]
  apply G2LusModHom.ext
  exact mapMat_congr (evalAt (g2RootOfUnity k)) (hM₂.comp hM₁) (hasMatEntries_zero _)
    (congrArg G2LusModHom.toFun hzero)

end TiltingCat
end G2Quantum
end CategoryTheory
end
