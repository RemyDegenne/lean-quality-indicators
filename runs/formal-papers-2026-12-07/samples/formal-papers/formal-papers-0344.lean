namespace Papers.arxiv_2403_04055

open SimpleGraph Finset

public section

theorem parallelColoring_isParallelColoring (r : ℕ) (hr : 3 ≤ r) :
    IsParallelColoring r (parallelColoring r hr) := by
  rw [isParallelColoring_iff]
  constructor
  · intro c₀
    by_cases hodd : r % 2 = 1
    · obtain ⟨huv, hget⟩ := parallelColoring_odd_formula hr hodd
        (k := c₀.val + 1) (i := 1) (by omega) (by omega) (by omega) (by omega)
      let u : Fin r := ⟨(c₀.val + 1 + 1) % r, Nat.mod_lt _ (by omega)⟩
      let v : Fin r := ⟨(c₀.val + 1 + r - 1) % r, Nat.mod_lt _ (by omega)⟩
      refine ⟨⟨s(u, v), huv⟩, ?_⟩
      dsimp only
      have hEq : (parallelColoring r hr) ⟨s(u, v), huv⟩ = (parallelColoring r hr).get u v huv :=
        (EdgeLabeling.get_eq (parallelColoring r hr) u v huv).symm
      rw [hEq, hget]
      exact Fin.ext (by simp)
    · have heven : r % 2 = 0 := by omega
      by_cases hlow : c₀.val + 1 ≤ r / 2
      · obtain ⟨huv, hget⟩ := parallelColoring_even_formula_low hr heven
          (k := c₀.val + 1) (i := 1) (by omega) hlow (by omega) (by omega)
        let u : Fin r := ⟨(c₀.val + 1 + 1) % r, Nat.mod_lt _ (by omega)⟩
        let v : Fin r := ⟨(c₀.val + 1 + r - 1) % r, Nat.mod_lt _ (by omega)⟩
        refine ⟨⟨s(u, v), huv⟩, ?_⟩
        dsimp only
        have hEq : (parallelColoring r hr) ⟨s(u, v), huv⟩ = (parallelColoring r hr).get u v huv :=
          (EdgeLabeling.get_eq (parallelColoring r hr) u v huv).symm
        rw [hEq, hget]
        exact Fin.ext (by simp)
      · obtain ⟨huv, hget⟩ := parallelColoring_even_formula_high hr heven
          (k := c₀.val + 1) (i := 1) (by omega) (by omega) (by omega) (by omega)
        let u : Fin r := ⟨(c₀.val + 1 + 1) % r, Nat.mod_lt _ (by omega)⟩
        let v : Fin r := ⟨(c₀.val + 1 + r + 1 - 1) % r, Nat.mod_lt _ (by omega)⟩
        refine ⟨⟨s(u, v), huv⟩, ?_⟩
        dsimp only
        have hEq : (parallelColoring r hr) ⟨s(u, v), huv⟩ = (parallelColoring r hr).get u v huv :=
          (EdgeLabeling.get_eq (parallelColoring r hr) u v huv).symm
        rw [hEq, hget]
        exact Fin.ext (by simp)
  · intro x y z hxy hxz hget
    rw [parallelColoring_get_eq_iff] at hget
    exact Fin.ext (eq_of_add_mod_eq y.isLt z.isLt hget)

end
end Papers.arxiv_2403_04055
