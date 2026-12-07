public section

namespace Papers.arxiv_2308_00281

open MeasureTheory ProbabilityTheory TauCeti.Probability

section OnlinePolicies

variable {Ir Ic J K : Type*} [Fintype Ir] [Fintype Ic] [Fintype J] [Fintype K]

scoped instance instMeasurableSpaceAtomVal (Ir Ic J K : Type*) [MeasurableSpace J] :
    MeasurableSpace (AtomVal Ir Ic J K) :=
  MeasurableSpace.comap atomValToSum inferInstance

lemma noDurHistBlockSet_subset_noDurStrictPastBlockSet_of_lt {T : ℕ} {t₁ t₂ : Fin T}
    (hlt : t₁ < t₂) :
    noDurHistBlockSet T t₁ ⊆ noDurStrictPastBlockSet T t₂ := by
  intro idx h
  simp only [mem_noDurHistBlockSet, mem_noDurStrictPastBlockSet] at h ⊢
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨by omega, h2⟩
  · refine ⟨by omega, ?_⟩
    rcases h2 with h2 | h2 <;> simp [h2]

end OnlinePolicies
end Papers.arxiv_2308_00281
end
