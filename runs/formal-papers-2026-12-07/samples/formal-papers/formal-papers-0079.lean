public section

namespace Papers.arxiv_2212_05308

open Filter Function MeasureTheory Set Topology ContinuousLinearMap

open scoped ENNReal Topology

section PoincareConjugacy

variable {d m : ℕ}

local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)

variable (A : ℝ → Euc d →L[ℝ] Euc d) (B : ℝ → Euc m →L[ℝ] Euc d)
  (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume)

@[simp] theorem mem_poincareControlSet_iff {U : Set (Euc m)} {T : ℝ} [Fact (0 < T)]
    {q : AddCircle T × poincareUpperHemisphere d} :
    q ∈ poincareControlSet A B U T ↔
      (poincareHomeomorph T d).symm q ∈ autonomizedControlSet A B U T := by
  rw [poincareControlSet_def, Set.mem_image]
  exact ⟨fun ⟨p, hp, hEq⟩ ↦ hEq ▸ by simpa using hp,
    fun hq ↦ ⟨_, hq, (poincareHomeomorph T d).apply_symm_apply q⟩⟩

end PoincareConjugacy
end Papers.arxiv_2212_05308
end
