@[expose] public section

namespace Nat

theorem intervalPrimeFreeFinset_six_two_three :
    intervalPrimeFreeFinset 6 2 3 = {1, 5} := by
  have h6 : ⌊(6 : ℝ)⌋₊ = 6 := by norm_num
  have heq : intervalPrimeFreeFinset 6 2 3 =
      (Finset.Icc 1 6).filter (fun n ↦ ∀ p ∈ n.divisors, p.Prime → ¬ (2 ≤ p ∧ p ≤ 3)) := by
    rw [intervalPrimeFreeFinset_def, h6]
    refine Finset.filter_congr fun n _ ↦ ⟨fun h p hp hpr ⟨h1, h2⟩ ↦
      h p (Nat.mem_primeFactors.mpr ⟨hpr, (Nat.mem_divisors.mp hp).1, (Nat.mem_divisors.mp hp).2⟩)
        ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩,
      fun h p hp ⟨h1, h2⟩ ↦ h p
        (Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors hp, (Nat.mem_primeFactors.mp hp).2.2⟩)
        (Nat.prime_of_mem_primeFactors hp) ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩⟩
  rw [heq]
  decide

end Nat
end
