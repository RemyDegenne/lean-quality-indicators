public section

namespace SimpleGraph

open Finset

theorem isVertexConnected_bcdcGraph {n : ℕ} (hn : 2 ≤ n) :
    (bcdcGraph n).IsVertexConnected ((2 * n - 2 : ℕ) : ℕ∞) := by
  rw [isVertexConnected_iff]
  constructor
  · rw [ENat.card_eq_coe_fintype_card]
    have := two_mul_le_card_bcdcVertex hn
    exact_mod_cast (by omega : 2 * n - 2 + 1 ≤ Fintype.card (BCDCVertex n))
  · intro S hS
    by_contra hnp
    obtain ⟨A, B, hdisj, h1, _, hcutA, hcutB⟩ :=
      exists_disjoint_cutEdge_subset_of_not_preconnected hnp (k := 1) fun C ↦ by
        simpa using Set.one_le_encard_iff_nonempty.2 C.nonempty_supp
    obtain ⟨hA2, hB2⟩ := h1 rfl
    have hAB : A.card + B.card ≤ 2 ^ n := by
      rw [← Finset.card_union_of_disjoint hdisj, ← card_fin_bool n]; exact Finset.card_le_univ _
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      cases n with | zero => omega | succ m => simp [pow_succ']
    have hge : ((2 * n - 2 : ℕ) : ℕ∞) ≤ S.encard := by
      by_cases hAh : A.card ≤ 2 ^ (n - 1)
      · exact (Nat.cast_le.2 (card_cutEdgeFinset_crossedCubeGraph_ge_of_two hn hA2 hAh)).trans
          (cutEdgeFinset_le_encard_of_subset hcutA)
      · exact
          (Nat.cast_le.2
            (card_cutEdgeFinset_crossedCubeGraph_ge_of_two hn hB2 (by omega))).trans
            (cutEdgeFinset_le_encard_of_subset hcutB)
    exact (lt_of_le_of_lt hge hS).false

end SimpleGraph
end
