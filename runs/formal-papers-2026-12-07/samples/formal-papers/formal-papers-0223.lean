public section

namespace Papers.arxiv_2207_02115

open ContinuousLinearMap OperatorDilation

open scoped InnerProduct InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem wold_type_multi_contractions_unique {n : ℕ} {T : Fin n → H →L[ℂ] H}
    (hT : IsTwistedContraction T)
    {M : Finset (Fin n) → Submodule ℂ H} [∀ A, CompleteSpace ↥(M A)]
    (hsum : IsHilbertSum ℂ (fun A ↦ ↥(M A)) (fun A ↦ (M A).subtypeₗᵢ))
    (hM_inv : ∀ A i, ∀ x ∈ M A, T i x ∈ M A)
    (hM_red : ∀ A i, (M A).IsReducing (T i).toLinearMap)
    (hu : ∀ A i, i ∉ A → (T i).restrict (hM_inv A i) ∈ unitary (↥(M A) →L[ℂ] ↥(M A)))
    (hcnu : ∀ A i, i ∈ A → ((T i).restrict (hM_inv A i)).IsCompletelyNonUnitary) :
    ∀ A, M A = twistedWoldSubspace T A := by
  have hsup : (⨆ A, M A).topologicalClosure = ⊤ := by
    have hrange := LinearMap.range_eq_top.mpr hsum.surjective_isometry
    rw [hsum.OrthogonalFamily.range_linearIsometry] at hrange
    simpa [Submodule.subtypeₗᵢ_toLinearMap, Submodule.range_subtype] using hrange
  exact wold_type_multi_contractions_unique_of_iSup hT hsup hM_inv hM_red hu hcnu

end Papers.arxiv_2207_02115
end
