public section

open Filter Set

open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2206_09510

theorem sum_antidiagonal_succ_even_odd {R : Type*} [CommRing R] (n : ℕ)
    (b g : ℕ → R) (hbeven : ∀ i, b (2 * i) = 0) :
    ∑ xy ∈ Finset.antidiagonal (n + 1), b xy.1 * g xy.2 =
      b 1 * g n + ∑ i ∈ Finset.Icc 1 (n / 2), b (2 * i + 1) * g (n - 2 * i) := by
  let s : Finset (ℕ × ℕ) := (Finset.range (n / 2 + 1)).image (fun i ↦ (2 * i + 1, n - 2 * i))
  have hs_sub : s ⊆ Finset.antidiagonal (n + 1) := fun xy hxy ↦ by
    rcases Finset.mem_image.mp hxy with ⟨i, hi, rfl⟩
    rw [Finset.mem_antidiagonal]; have := Finset.mem_range.mp hi; omega
  have hs_zero : ∀ xy ∈ Finset.antidiagonal (n + 1), xy ∉ s → b xy.1 * g xy.2 = 0 := by
    intro ⟨u, v⟩ huv hnot; rw [Finset.mem_antidiagonal] at huv
    rcases Nat.even_or_odd u with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [show i + i = 2 * i by omega, hbeven i, zero_mul]
    · exact False.elim (hnot (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega),
        Prod.ext rfl (by omega)⟩))
  rw [← Finset.sum_subset hs_sub hs_zero, Finset.sum_image (fun _ _ _ _ h ↦ by
      have := congrArg Prod.fst h; dsimp only at this; omega),
    show Finset.range (n / 2 + 1) = insert 0 (Finset.Icc 1 (n / 2)) by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp), mul_zero, zero_add, Nat.sub_zero]

end Papers.arxiv_2206_09510
end
