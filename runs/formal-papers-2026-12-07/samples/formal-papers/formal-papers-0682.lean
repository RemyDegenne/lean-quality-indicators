public section

noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2302_07004

section InnerEvalOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem exists_basis_innerEvalCLM_eq_orthogonal_set {m : ℕ} (b : Fin (m + 1) → H) :
    ∃ u : Fin (Module.finrank ℝ (Submodule.span ℝ (Set.range b))) → H,
      LinearIndependent ℝ u ∧
      Submodule.span ℝ (Set.range u) = Submodule.span ℝ (Set.range b) ∧
      {y : H | ∀ k : Fin (m + 1), ⟪b k, y⟫_ℝ = 0} = ((innerEvalCLM u).ker : Set H) ∧
      IsCompl (innerEvalCLM u).ker (ContinuousLinearMap.adjoint (innerEvalCLM u)).range ∧
      HasCodim (innerEvalCLM u).ker (Module.finrank ℝ (Submodule.span ℝ (Set.range b))) := by
  let W : Submodule ℝ H := Submodule.span ℝ (Set.range b)
  have hWfin : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range b)
  let B : Module.Basis (Fin (Module.finrank ℝ W)) ℝ W := Module.finBasis ℝ W
  let u : Fin (Module.finrank ℝ W) → H := fun i ↦ (B i : H)
  have hu_li : LinearIndependent ℝ u := B.linearIndependent.map' W.subtype W.ker_subtype
  have hu_span : Submodule.span ℝ (Set.range u) = W := by
    have hmap :
        (Submodule.span ℝ (Set.range B)).map W.subtype = Submodule.span ℝ (Set.range u) := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [← hmap, B.span_eq, Submodule.map_top, Submodule.range_subtype]
  have horth_eq : {y : H | ∀ k : Fin (m + 1), ⟪b k, y⟫_ℝ = 0} = ((innerEvalCLM u).ker : Set H) := by
    have hspan_orth : ∀ {n : ℕ} (v : Fin n → H) (y : H),
        (∀ i, ⟪v i, y⟫_ℝ = 0) ↔ ∀ w ∈ Submodule.span ℝ (Set.range v), ⟪w, y⟫_ℝ = 0 := by
      intro n v y
      refine ⟨fun hy w hw ↦ ?_, fun hy i ↦ hy (v i) (Submodule.subset_span ⟨i, rfl⟩)⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨i, rfl⟩
        exact hy i
      · exact inner_zero_left y
      · intro w₁ w₂ _ _ ih₁ ih₂
        rw [inner_add_left, ih₁, ih₂, add_zero]
      · intro c w₀ _ ih
        rw [real_inner_smul_left, ih, mul_zero]
    ext y
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, mem_ker_innerEvalCLM_iff]
    rw [hspan_orth b y, hspan_orth u y, hu_span]
  exact ⟨u, hu_li, hu_span, horth_eq, isCompl_ker_innerEvalCLM_range_adjoint u,
    hasCodim_ker_innerEvalCLM hu_li⟩

end InnerEvalOperator
end Papers.arxiv_2302_07004
end
end
