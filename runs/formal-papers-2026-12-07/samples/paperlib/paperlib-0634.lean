@[expose] public section

noncomputable section

open Filter Function Metric Set Topology

open scoped NNReal

namespace KineticTransport

section GalileanKolmogorovBridge

theorem exp_smul_galileanShearCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) (p : E × E) :
    (NormedSpace.exp (t • galileanShearCLM E)) p = (p.1 + t • p.2, p.2) := by
  have hpow : ∀ n : ℕ, 2 ≤ n → (t • galileanShearCLM E) ^ n = 0 := fun n hn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add, smul_pow, galileanShearCLM_sq, smul_zero, zero_mul]
  have hexp : NormedSpace.exp (t • galileanShearCLM E) = 1 + t • galileanShearCLM E := by
    rw [congrFun (NormedSpace.exp_eq_tsum ℝ) (t • galileanShearCLM E),
      tsum_eq_sum (s := Finset.range 2)]
    · simp [Finset.sum_range_succ]
    · intro n hn
      rw [Finset.mem_range, not_lt] at hn
      rw [hpow n hn, smul_zero]
  rw [hexp]
  ext <;> simp [ContinuousLinearMap.one_def]

end GalileanKolmogorovBridge
end KineticTransport
end
end
