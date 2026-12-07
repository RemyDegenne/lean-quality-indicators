public noncomputable section

open Complex Filter MeasureTheory ModularGroup UpperHalfPlane TauCeti

open TauCeti.RiemannSurface _root_.Subgroup.CompactifiedQuotient

open Matrix Matrix.SpecialLinearGroup

open scoped ComplexConjugate Manifold MatrixGroups ModularForm OnePoint Pointwise Real Topology

namespace PaperLib.NumberTheory.ModularForms

section ConstAndDomain

theorem petersson_beilinsonRegulatorForm_psl_smul_of_mem {H : Subgroup SL(2, ℤ)}
    (u₁ u₂ : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ)
    (f : CuspForm (H.map (mapGL ℝ)) 2)
    (g : H.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))) (τ : ℍ) :
    UpperHalfPlane.petersson 2 (beilinsonRegulatorForm u₁ u₂) ⇑f ((g : PSL(2, ℤ)) • τ) =
      UpperHalfPlane.petersson 2 (beilinsonRegulatorForm u₁ u₂) ⇑f τ := by
  obtain ⟨γ, hγ, hγ_eq⟩ := g.2
  rw [← hγ_eq, QuotientGroup.mk'_apply, pslMk_smul]
  have h1 : beilinsonRegulatorForm u₁ u₂ ∣[(2 : ℤ)] γ = beilinsonRegulatorForm u₁ u₂ :=
    beilinsonRegulatorForm_slash u₁ u₂ (H.le_withCenter hγ)
  have h2 : (⇑f ∣[(2 : ℤ)] γ) = ⇑f :=
    SlashInvariantFormClass.SL_slash_eq f _ hγ
  rw [← petersson_slash_SL 2 (beilinsonRegulatorForm u₁ u₂) ⇑f γ τ, h1, h2]

end ConstAndDomain
end PaperLib.NumberTheory.ModularForms
end
