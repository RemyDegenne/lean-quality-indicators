@[expose] public section

namespace NumericalAnalysis.SummationByParts

open scoped Matrix NNReal

section SBP21

theorem sbp21Diff_mulVec_eq_zero_iff {N : ℕ} {a b : ℝ} (hN : 2 ≤ N) (hab : a < b)
    (u : Fin N → ℝ) : sbp21Diff N a b *ᵥ u = 0 ↔ ∃ c : ℝ, u = fun _ ↦ c := by
  constructor
  · intro hu
    have hQu : sbp21Stiffness N *ᵥ u = 0 := by
      ext i
      have hi := congr_fun hu i
      rw [sbp21Diff_def, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_left (inv_ne_zero (sbp21Weights_pos hN hab i).ne')
    refine ⟨u ⟨0, by omega⟩, ?_⟩
    have hall : ∀ k : ℕ, ∀ hk : k < N, u ⟨k, hk⟩ = u ⟨0, by omega⟩ := by
      intro k; induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        rcases k with _ | _ | m
        · rfl
        · have h0 := congr_fun hQu ⟨0, by omega⟩
          rw [sbp21Stiffness_mulVec_zero hN, Pi.zero_apply] at h0; linarith
        · have hm := congr_fun hQu ⟨m + 1, by omega⟩
          rw [sbp21Stiffness_mulVec_interior u (by dsimp; omega) (by dsimp; omega),
            Pi.zero_apply, show (⟨(⟨m + 1, _⟩ : Fin N).1 - 1, _⟩ : Fin N) = ⟨m, by omega⟩ from
              Fin.ext (Nat.add_sub_cancel m 1)] at hm
          have heq : u ⟨m + 1 + 1, hk⟩ = u ⟨m, by omega⟩ := by linarith
          rw [heq, ih m (by omega) (by omega)]
    ext i; exact hall i.1 i.2
  · rintro ⟨c, rfl⟩
    have h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈
        Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ), fun t : ℝ ↦ t} :=
      Submodule.subset_span (Set.mem_insert _ _)
    rw [show (fun _ : Fin N ↦ c) = c • (fun _ : Fin N ↦ (1 : ℝ)) by ext; simp,
      Matrix.mulVec_smul, (isFSBPOperator_sbp21 hN hab).mulVec_one_eq_zero h1, smul_zero]

end SBP21
end NumericalAnalysis.SummationByParts
end
