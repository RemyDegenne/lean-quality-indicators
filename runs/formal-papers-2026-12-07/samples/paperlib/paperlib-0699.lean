public section

open MeasureTheory Set

namespace NumberTheory.Discrepancy

theorem exists_frequently_seqStarDiscrepancy_fract_mul_le {α : ℝ} (hα : Irrational α) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ 1 ≤ N ∧
      seqStarDiscrepancy (fun j (_ : Fin 1) ↦ Int.fract ((j : ℝ) * α)) N ≤ C / (N : ℝ) := by
  refine ⟨2, two_pos, fun M ↦ ?_⟩
  refine ⟨Dynamics.convDen α (2 * M), ?_, Dynamics.one_le_convDen hα (2 * M),
    seqStarDiscrepancy_fract_mul_convDen_le hα (2 * M)⟩
  have h2m := PaperLib.Dynamics.two_pow_mul_convDen_le hα 0 M
  rw [Dynamics.convDen_zero, mul_one, zero_add] at h2m
  exact (Nat.lt_two_pow_self (n := M)).le.trans h2m

end NumberTheory.Discrepancy
end
