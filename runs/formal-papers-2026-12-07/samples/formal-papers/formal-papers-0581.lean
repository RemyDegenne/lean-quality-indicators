public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Finset

open scoped Matrix Topology

namespace Papers.arxiv_2312_00130

section MeasureIdentities

lemma surjectiveHashMeasure_map_perm (m p : ℕ) (σ : Equiv.Perm (Fin p)) :
    (surjectiveHashMeasure m p).map (fun h ↦ h ∘ σ) = surjectiveHashMeasure m p := by
  rw [surjectiveHashMeasure_def]
  refine Set.BijOn.map_uniformOn ⟨fun h hh ↦ hh.comp σ.surjective, ?_, ?_⟩
  · intro h₁ _ h₂ _ heq; funext j; simpa using congrFun heq (σ.symm j)
  · intro h hh; exact ⟨h ∘ σ.symm, hh.comp σ.symm.surjective, by ext j; simp⟩

end MeasureIdentities
end Papers.arxiv_2312_00130
end
end
