@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset

open scoped ENNReal Topology ProbabilityTheory

namespace ProbabilityTheory.Kernel

section DiagonalAndLazy

variable {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]

variable {κ : Kernel α α} [IsMarkovKernel κ] {π : α → ℝ}

theorem transProbPow_self_le_two_mul (hπ : ∀ x, 0 < π x)
    (hrev : ∀ x y, π x * κ.transProb x y = π y * κ.transProb y x) {m k : ℕ} (hk : 2 * m ≤ k)
    (x : α) : κ.transProbPow k x x ≤ κ.transProbPow (2 * m) x x := by
  rcases Nat.even_or_odd' k with ⟨r, rfl | rfl⟩
  · exact transProbPow_two_mul_anti hπ hrev x (by omega)
  · exact (transProbPow_two_mul_add_one_self_le hπ hrev r x).trans
      (transProbPow_two_mul_anti hπ hrev x (by omega))

end DiagonalAndLazy
end ProbabilityTheory.Kernel
end
