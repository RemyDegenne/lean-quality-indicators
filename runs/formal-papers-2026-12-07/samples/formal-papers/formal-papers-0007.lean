public section

namespace Papers.arxiv_2301_09881

namespace RawTrace

variable {P : FeverParams} (tr : RawTrace P)

theorem clock_ge_iff_reachTime_le {p : Fin P.n} {v : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) :
    P.viewClock v ≤ tr.clock p τ ↔ tr.reachTime p v ≤ τ := by
  set base := max 0 (P.viewClock v - tr.initClock p)
  set V := (tr.nonZeno base).choose
  have hspec := (tr.nonZeno base).choose_spec
  constructor
  · intro hc
    by_cases hbase : base ≤ τ
    · exact le_trans (tr.reachTime_le_base p v) hbase
    · push Not at hbase
      rcases tr.clock_attained p τ with h | ⟨u, r, hvc, hr, h⟩ | ⟨u, r, hqc, hr, h⟩
      · have : P.viewClock v - tr.initClock p ≤ τ := by linarith
        have : base ≤ τ := max_le hτ this
        linarith
      · have hr_lt : r < base := lt_of_le_of_lt hr hbase
        have hu : u < V := by
          by_contra hge
          exact absurd (hspec.1 p u (Nat.le_of_not_lt hge) r hvc) (not_lt.mpr (le_of_lt hr_lt))
        have hmem := fold_min_le_mem (Finset.range V) base
          (fun u' => match tr.vcRecv p u' with
            | some r' => max 0 (max r' (r' + (P.viewClock v - P.viewClock u')))
            | none => base)
          (Finset.mem_range.mpr hu)
        simp only [hvc] at hmem
        have hle_τ : max 0 (max r (r + (P.viewClock v - P.viewClock u))) ≤ τ :=
          max_le hτ (max_le hr (by linarith))
        exact le_trans (le_trans (min_le_left _ _) hmem) hle_τ
      · have hr_lt : r < base := lt_of_le_of_lt hr hbase
        have hu : u < V := by
          by_contra hge
          exact absurd (hspec.2.1 p u (Nat.le_of_not_lt hge) r hqc) (not_lt.mpr (le_of_lt hr_lt))
        have hmem := fold_min_le_mem (Finset.range V) base
          (fun u' => match tr.qcRecv p u' with
            | some r' => max 0 (max r' (r' + (P.viewClock v - P.viewClock (u' + 1))))
            | none => base)
          (Finset.mem_range.mpr hu)
        simp only [hqc] at hmem
        have hle_τ : max 0 (max r (r + (P.viewClock v - P.viewClock (u + 1)))) ≤ τ :=
          max_le hτ (max_le hr (by linarith))
        exact le_trans (le_trans (min_le_right _ _) hmem) hle_τ
  · intro hle
    have hcases :
        tr.reachTime p v = base ∨
        (∃ u r, tr.vcRecv p u = some r ∧
          tr.reachTime p v = max 0 (max r (r + (P.viewClock v - P.viewClock u)))) ∨
        (∃ u r, tr.qcRecv p u = some r ∧
          tr.reachTime p v = max 0 (max r (r + (P.viewClock v - P.viewClock (u + 1))))) := by
      unfold reachTime reachTimeUpTo
      set f₁ : ℕ → ℝ := fun u => match tr.vcRecv p u with
        | some r => max 0 (max r (r + (P.viewClock v - P.viewClock u)))
        | none => base
      set f₂ : ℕ → ℝ := fun u => match tr.qcRecv p u with
        | some r => max 0 (max r (r + (P.viewClock v - P.viewClock (u + 1))))
        | none => base
      set m₁ := (Finset.range V).fold min base f₁
      set m₂ := (Finset.range V).fold min base f₂
      rcases le_total m₁ m₂ with h12 | h12
      · rw [min_eq_left h12]
        rcases fold_min_attained (Finset.range V) base f₁ with h0 | ⟨u, _, hfu⟩
        · exact Or.inl h0
        · simp only [f₁] at hfu
          cases hvc : tr.vcRecv p u with
          | none => rw [hvc] at hfu; exact Or.inl hfu
          | some r => rw [hvc] at hfu; exact Or.inr (Or.inl ⟨u, r, hvc, hfu⟩)
      · rw [min_eq_right h12]
        rcases fold_min_attained (Finset.range V) base f₂ with h0 | ⟨u, _, hfu⟩
        · exact Or.inl h0
        · simp only [f₂] at hfu
          cases hqc : tr.qcRecv p u with
          | none => rw [hqc] at hfu; exact Or.inl hfu
          | some r => rw [hqc] at hfu; exact Or.inr (Or.inr ⟨u, r, hqc, hfu⟩)
    rcases hcases with h | ⟨u, r, hvc, h⟩ | ⟨u, r, hqc, h⟩
    · have : P.viewClock v - tr.initClock p ≤ τ := le_trans (le_max_right _ _) (h ▸ hle)
      have := tr.initClock_add_le_clock p τ
      linarith
    · have hr : r ≤ τ :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (h ▸ hle)
      have hdiff : r + (P.viewClock v - P.viewClock u) ≤ τ :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (h ▸ hle)
      have := tr.vc_le_clock hvc hr
      linarith
    · have hr : r ≤ τ :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (h ▸ hle)
      have hdiff : r + (P.viewClock v - P.viewClock (u + 1)) ≤ τ :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (h ▸ hle)
      have := tr.qc_le_clock hqc hr
      linarith

end RawTrace
end Papers.arxiv_2301_09881
end
