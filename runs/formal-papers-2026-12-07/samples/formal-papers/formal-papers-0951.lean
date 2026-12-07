public section

namespace Papers.arxiv_2306_05699

open SimpleGraph Finset

section HpqFamily

theorem isKSTI_hpqGraph {p q : ℕ} (hp : 2 ≤ p) (hq : 3 ≤ q) (hq_odd : Odd q) :
    IsKSTI (hpqGraph p q) p := by
  refine (Iso.isKSTI_iff (hpqChainIso p q) p).mpr ?_
  obtain ⟨k, rfl⟩ := hq_odd; have : NeZero (2 * (2 * k + 1)) := ⟨by omega⟩
  have hq2 : 2 ≤ 2 * k + 1 := by omega
  have hc : ∀ b, 0 < hpqCap p (2 * k + 1) b := fun b ↦ by dsimp [hpqCap]; split_ifs <;> omega
  have hcard : Fintype.card (ChainVertex (2 * k + 1) (hpqCap p (2 * k + 1))) =
      (2 * k + 1) * (p + 4) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
    simp_rw [Fintype.card_fin]; rw [sum_hpqCap_even]; ring
  have hparSub : ∀ (b : Fin (2 * (2 * k + 1))) (m : Fin (2 * k + 1)),
      (b - (⟨m.val + 1, by omega⟩ : Fin (2 * (2 * k + 1)))).val % 2 = (b.val + m.val + 1) % 2 :=
    fun b m ↦ by
      rcases le_or_gt (⟨m.val + 1, by omega⟩ : Fin (2 * (2 * k + 1))) b with hle | hlt
      · rw [Fin.sub_val_of_le hle]; dsimp; have : m.val + 1 ≤ b.val := hle; omega
      · rw [Fin.coe_sub_iff_lt.mpr hlt]; dsimp; have : b.val < m.val + 1 := hlt; omega
  have hparAdd : ∀ (b : Fin (2 * (2 * k + 1))) (m : Fin (2 * k + 1)),
      (b + (⟨m.val + 1, by omega⟩ : Fin (2 * (2 * k + 1)))).val % 2 = (b.val + m.val + 1) % 2 :=
    fun b m ↦ by
      rw [Fin.val_add]; dsimp; rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 2 (2 * k + 1))]; omega
  refine circularChainGraph_isKSTI (k * p + p + 4 * k + 2) hq2 hc (by omega)
    (by rw [hcard]; ring) ?_
  intro i b j hadj; rw [circularChainGraph_adj_fin_iff hq2] at hadj
  rcases hadj with rfl | rfl
  · rw [ncard_closerSet_inl_self hq2 hc, sum_hpqCap_window p k b (fun x ↦ b - x) (hparSub b)]
    by_cases hb : b.val % 2 = 0 <;> simp [hpqCap, hb] <;> ring_nf; omega
  · rw [ncard_closerSet_inl_succ hq2 hc, sum_hpqCap_window p k b (fun x ↦ b + x) (hparAdd b)]
    by_cases hb : b.val % 2 = 0 <;> simp [hpqCap, hb] <;> ring_nf; omega

end HpqFamily
end Papers.arxiv_2306_05699
end
