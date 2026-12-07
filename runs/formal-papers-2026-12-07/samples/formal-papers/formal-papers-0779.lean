public section

namespace Papers.arxiv_2407_09666

open Equiv (Perm swap)

open Equiv.Perm (viaEmbedding viaEmbedding_apply viaEmbedding_apply_of_notMem)

open NonUnitalFreeAlgebra (permWord permWord_def)

open FreeSemigroup (lift ofFin lift_ofFin_succ)

section BlockSubgroups

theorem blockGenSubgroup_ne_top_of_add_le {n a b : ℕ} (ha0 : 0 < a) (han : a < n)
    (hab : a + b ≤ n) : blockGenSubgroup n a b ≠ ⊤ := by
  intro htop
  have hmem : swap (⟨0, by omega⟩ : Fin n) ⟨n - 1, by omega⟩ ∈ blockGenSubgroup n a b := by
    rw [htop]; trivial
  have hlt := ((mem_blockGenSubgroup_iff_of_add_le hab).mp hmem).1 ⟨0, by omega⟩ ha0
  simp only [Equiv.swap_apply_left] at hlt
  omega

end BlockSubgroups
end Papers.arxiv_2407_09666
end
