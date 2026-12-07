public section

namespace Papers.arxiv_2203_14310

open Cslib.DataStructure

section LayeredIntervalConstruction

theorem midInterval_injective {k n₀ : ℕ} {p₁ p₂ : Fin (k - 1)} {u₁ u₂ v₁ v₂ : Fin n₀}
    (h : midInterval p₁ u₁ v₁ = midInterval p₂ u₂ v₂) :
    p₁ = p₂ ∧ u₁ = u₂ ∧ v₁ = v₂ := by
  have hs : p₁.1 * n₀ + u₁.1 + 1 = p₂.1 * n₀ + u₂.1 + 1 := congrArg Interval.start h
  have hf : (p₁.1 + 1) * n₀ + v₁.1 + 1 = (p₂.1 + 1) * n₀ + v₂.1 + 1 := congrArg Interval.finish h
  have hn₀ : 0 < n₀ := Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 u₁)
  have hs' : p₁.1 * n₀ + u₁.1 = p₂.1 * n₀ + u₂.1 := by omega
  have hp_eq : p₁.1 = p₂.1 := by
    have h1 : (p₁.1 * n₀ + u₁.1) / n₀ = p₁.1 := by
      rw [Nat.mul_comm, Nat.mul_add_div hn₀, Nat.div_eq_of_lt u₁.2, Nat.add_zero]
    have h2 : (p₂.1 * n₀ + u₂.1) / n₀ = p₂.1 := by
      rw [Nat.mul_comm, Nat.mul_add_div hn₀, Nat.div_eq_of_lt u₂.2, Nat.add_zero]
    rw [← h1, hs', h2]
  have hp : p₁ = p₂ := Fin.ext hp_eq
  subst hp
  exact ⟨rfl, Fin.ext (by omega), Fin.ext (by omega)⟩

end LayeredIntervalConstruction
end Papers.arxiv_2203_14310
end
