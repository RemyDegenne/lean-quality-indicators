public section

namespace Papers.arxiv_2210_15355

open Equiv (Perm)

section CycleTypeCharacterizations

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem cycleType_eq_replicate_of_orderOf_eq_prime {p : ℕ} (hp : p.Prime) {g : Perm α}
    (hg : orderOf g = p) :
    ∃ i : ℕ, 1 ≤ i ∧ i * p ≤ Fintype.card α ∧ g.cycleType = Multiset.replicate i p := by
  have hord_p : (orderOf g).Prime := hg ▸ hp
  obtain ⟨m, hm⟩ := Equiv.Perm.cycleType_prime_order hord_p
  refine ⟨m + 1, Nat.le_add_left 1 m, ?_, by rwa [hg] at hm⟩
  have hsum : (m + 1) * p = g.cycleType.sum := by
    rw [hm, hg, Multiset.sum_replicate, smul_eq_mul]
  exact hsum ▸ Equiv.Perm.sum_cycleType_le g

end CycleTypeCharacterizations
end Papers.arxiv_2210_15355
end
