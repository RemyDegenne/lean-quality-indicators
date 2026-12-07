public section

open scoped Finset

namespace Papers.arxiv_2509_18567

theorem thm_3_star {n : ℕ} (hn_pos : 0 < n) (hdvd : 27 ∣ n) :
    SimpleGraph.completeKStarForestNumber 3 n = 5 * n / 9 := by
  obtain ⟨t, rfl⟩ := hdvd
  have ht : 1 ≤ t := by
    by_contra hlt
    have ht0 : t = 0 := by omega
    subst ht0
    simp at hn_pos
  have hge := completeKStarForestNumber_three_ge (by omega : 3 ≤ 27 * t)
  have hblow : SimpleGraph.completeKStarForestNumber 3 (t * 27) ≤ t * 15 :=
    lem_blowup (by decide) (by decide) (by decide) ht (by decide)
      completeKStarForestNumber_three_27_eq.le
  rw [Nat.mul_comm t 27, Nat.mul_comm t 15] at hblow
  omega

end Papers.arxiv_2509_18567
end
