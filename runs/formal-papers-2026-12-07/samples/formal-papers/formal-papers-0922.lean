public section

open scoped BigOperators

namespace Papers.arxiv_2510_16278

theorem satisfiesVanishing_perturbZ {p q r : ℕ} (hpq : p ≤ q) (ℓ : Fin p) :
    SatisfiesVanishing (perturbZ p q r ℓ) := by
  rw [satisfiesVanishing_iff_entries]
  have hcol (k : Fin r) (i : Fin p) (j : Fin q) (h : p * (k.1 + 1) < i.1 + j.1 + 1) :
      perturbZ p q r ℓ k i j = 0 := by
    rw [perturbZ_apply]; have := ℓ.isLt; split_ifs with h0 h1 h2 <;>
      [exact absurd h (by rw [h0.1]; omega); exact absurd h (by rw [h1.1]; omega);
       exact absurd h (by rw [h2.1]; omega); rfl]
  exact ⟨hcol, fun k i j h ↦ hcol k i j (lt_of_le_of_lt (Nat.mul_le_mul_right _ hpq) h)⟩

end Papers.arxiv_2510_16278
end
