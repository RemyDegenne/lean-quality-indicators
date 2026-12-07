@[expose] public section

noncomputable section

open scoped InnerProductSpace TensorProduct

open ContinuousLinearMap (comp_assoc adjoint_comp adjoint_adjoint adjoint_one
  add_comp comp_add smul_comp comp_smul)

universe u v w z

namespace OperatorSubsystem

open OperatorSpace

section TROEquiv

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable {L : Type w} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

theorem TROEquivBy.refl (S : OperatorSubsystem (H →L[ℂ] H)) :
    S.TROEquivBy S (Submodule.span ℂ {(1 : H →L[ℂ] H)}) := by
  let M : Submodule ℂ (H →L[ℂ] H) := Submodule.span ℂ {(1 : H →L[ℂ] H)}
  have h1M : (1 : H →L[ℂ] H) ∈ M := Submodule.subset_span rfl
  have _ : FiniteDimensional ℂ M := FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _)
  have hconj : ∀ (U : Submodule ℂ (H →L[ℂ] H)) {x y u}, x ∈ M → y ∈ M → u ∈ U →
      x.adjoint ∘L u ∘L y ∈ U ∧ x ∘L u ∘L y.adjoint ∈ U := fun U {_ _ _} hx hy hu ↦ by
    obtain ⟨_, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨_, rfl⟩ := Submodule.mem_span_singleton.mp hy
    simp only [map_smulₛₗ, adjoint_one, smul_comp, comp_smul, one_comp_clm, comp_one_clm, smul_smul]
    exact ⟨U.smul_mem _ hu, U.smul_mem _ hu⟩
  refine ⟨⟨M.isClosed_of_finiteDimensional, fun _ hx _ hy _ hz ↦ ?_⟩,
    ⟨by simpa only [adjoint_one, one_comp_clm] using
        comp_mem_closedCompSpan (adjoint_mem_adjointSubmodule h1M) h1M,
     by simpa only [adjoint_one, one_comp_clm] using
        comp_mem_closedCompSpan h1M (adjoint_mem_adjointSubmodule h1M)⟩,
    fun _ hx _ hy _ ht ↦ (hconj S.carrier hx hy ht).1,
    fun _ hx _ hy _ hs ↦ (hconj S.carrier hx hy hs).2⟩
  obtain ⟨_, rfl⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨_, rfl⟩ := Submodule.mem_span_singleton.mp hy
  obtain ⟨_, rfl⟩ := Submodule.mem_span_singleton.mp hz
  simp only [map_smulₛₗ, adjoint_one, smul_comp, comp_smul, one_comp_clm, smul_smul]
  exact M.smul_mem _ h1M

end TROEquiv
end OperatorSubsystem
end
end
