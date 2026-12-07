@[expose] public section

open Bornology Filter Set Topology UniformSpace

open scoped ComplexOrder Pointwise Uniformity

section PrecompactCompletion

theorem isPrecompact_iff_compactSpace_completion {X : Type*} [UniformSpace X] {s : Set X} :
    IsPrecompact s ↔ CompactSpace (UniformSpace.Completion s) := by
  rw [isPrecompact_iff_totallyBounded, ← isCompact_univ_iff,
    isCompact_iff_totallyBounded_isComplete, and_iff_left isComplete_univ,
    ← UniformSpace.Completion.denseRange_coe.closure_eq]
  have hcl :
      TotallyBounded (closure (range ((↑) : s → UniformSpace.Completion s))) ↔
        TotallyBounded (range ((↑) : s → UniformSpace.Completion s)) :=
    ⟨fun h ↦ h.subset subset_closure, TotallyBounded.closure⟩
  rw [hcl, ← image_univ,
    totallyBounded_image_iff (UniformSpace.Completion.isUniformInducing_coe s),
    ← totallyBounded_image_iff
      (isUniformEmbedding_subtype_val (p := (· ∈ s))).isUniformInducing,
    image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq]

end PrecompactCompletion
end
