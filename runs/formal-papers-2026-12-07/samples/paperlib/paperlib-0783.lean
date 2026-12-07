public section

noncomputable section

open CategoryTheory Function Limits Metric Set TauCeti Topology

open scoped OnePoint Manifold

namespace LowDimTopology.DehnFillingHyperidealInterop

section GluingAndDescent

variable {ι : Type*} {X : Type} [TopologicalSpace X] [T2Space X]
  {f : ι → Circle → X} {Φ : ι → SolidTorus → X}
  {h : IsSolidTorusLinkNeighborhood f Φ}
  {s : ∀ i, Slope (h.neighborhood i).framedBoundaryTorus.H}
  {Y : Type*} [TopologicalSpace Y]

theorem linkDehnFilling_range_inter_range_eq_exteriorBoundary
    (F : LinkDehnFilling h s Y) (i : ι) :
    range F.exteriorEmbedding ∩ range (F.solidTorusEmbedding i) =
      range (F.exteriorEmbedding ∘ h.exteriorBoundaryInclusion i) := by
  rw [F.range_inter_range i]
  ext y
  constructor
  · rintro ⟨q, rfl⟩; exact ⟨F.gluing i q, F.exteriorEmbedding_exteriorBoundaryInclusion i q⟩
  · rintro ⟨q, rfl⟩
    refine ⟨(F.gluing i).symm q, ?_⟩
    have hEq := (F.exteriorEmbedding_exteriorBoundaryInclusion i ((F.gluing i).symm q)).symm
    simpa only [Function.comp_apply, Homeomorph.apply_symm_apply] using hEq

end GluingAndDescent
end LowDimTopology.DehnFillingHyperidealInterop
end
end
