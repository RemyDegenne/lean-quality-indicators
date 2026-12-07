public section

noncomputable section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization TopologicalSpace

open TauCeti TauCeti.AlgebraicGeometry

namespace Papers.arxiv_2609_22557

universe u

section ImageCurveAndCharts

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

variable (hF : IsFunctionField k F) {x : F} (hx : x ≠ 0) (hxt : Transcendental k x)
  {n : ℕ} (s : Fin (n + 1) → F)

theorem chartIsoSpec_projMorphismOfTuple_asIdeal {i₀ i : Fin (n + 1)} (hs₀ : s i₀ ≠ 0)
    (hsi : s i ≠ 0) (P : Place k F) (hreg : ∀ j : Fin (n + 1), s j / s i ∈ P.integers) :
    ((projectiveSpaceChartIsoSpec k n i).hom
        ⟨projMorphismOfTuple hF hx hxt s i₀
            ((twoChartModel.equivPlace hxt).symm P : twoChartModel hF hx),
          projMorphismOfTuple_mem_basicOpen hF hx hxt s hs₀ hsi P hreg⟩).asIdeal =
      RingHom.ker ((IsLocalRing.residue P.integers).comp
        (placeChartEvalAlgHom s P i hreg).toRingHom) := by
  let eP := stalkEquivPlaceIntegers hF hx hxt P
  let α : MvPolynomial (Fin n) k →ₐ[k] _ := eP.symm.toAlgHom.comp (placeChartEvalAlgHom s P i hreg)
  let pt : (projectiveSpaceBasicOpen k n i : Scheme.{u}) :=
    ⟨projMorphismOfTuple hF hx hxt s i₀
      ((twoChartModel.equivPlace hxt).symm P : twoChartModel hF hx),
      projMorphismOfTuple_mem_basicOpen hF hx hxt s hs₀ hsi P hreg⟩
  have hsub : pt = (projectiveSpaceChartIsoSpec k n i).inv
      (Spec.map (CommRingCat.ofHom α.toRingHom) (IsLocalRing.closedPoint _)) :=
    (projectiveSpaceChartι k n i).isOpenEmbedding.injective
      (projMorphismOfTuple_eq_chart_closedPoint hF hx hxt s hs₀ hsi P hreg)
  have hpt : (projectiveSpaceChartIsoSpec k n i).hom pt =
      Spec.map (CommRingCat.ofHom α.toRingHom) (IsLocalRing.closedPoint _) := by
    rw [hsub, ← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl
  change ((projectiveSpaceChartIsoSpec k n i).hom pt).asIdeal = _
  rw [hpt]; ext f; change α f ∈ IsLocalRing.maximalIdeal _ ↔ _
  rw [RingHom.mem_ker, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    ← RingHom.mem_ker, IsLocalRing.ker_residue, IsLocalRing.mem_maximalIdeal,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff, not_iff_not]
  exact ⟨fun hu ↦ by simpa [α] using hu.map eP.toRingHom,
    fun hu ↦ by simpa [α] using hu.map eP.symm.toRingHom⟩

end ImageCurveAndCharts
end Papers.arxiv_2609_22557
end
end
