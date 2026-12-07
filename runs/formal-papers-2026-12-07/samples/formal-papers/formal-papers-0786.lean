@[expose] public section

noncomputable section

namespace Papers.arxiv_2511_07964

open scoped Matrix Topology

section ImexFluxStages

variable {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem IsImexFluxStageSolution.mass_stage_zero_eq {T : IMEXButcherTableau (s + 1)}
    {M : E →ₗ[ℝ] E} {Θ : E → E → E} {dt : ℝ} {q₀ : E} {qE qI : Fin (s + 1) → E}
    (h : IsImexFluxStageSolution T M Θ dt q₀ qE qI) :
    M (qE 0) = M q₀ := by
  have h0 := (h 0).1
  simp only [Fin.not_lt_zero, Finset.filter_false, Finset.sum_empty, smul_zero, add_zero] at h0
  exact h0

end ImexFluxStages
end Papers.arxiv_2511_07964
end
end
