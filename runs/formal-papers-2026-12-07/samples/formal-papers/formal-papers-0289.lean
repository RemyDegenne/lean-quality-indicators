namespace Papers.arxiv_2301_10349

@[expose] public section

section ContributingDiagonals

scoped instance instDecidableIsContributesColor (c : ℕ × ℕ → ℕ) (m n j x : ℕ) :
    Decidable (IsContributesColor c m n j x) :=
  inferInstanceAs (Decidable (j ∈ Finset.Icc 1 (m + n - 1) ∧ j ≠ m ∧
    x ∈ diagColorSet c m n j \ diagColorSet c m n m ∧
    ∀ i ∈ Finset.Icc 1 (m + n - 1), i < j → x ∉ diagColorSet c m n i))

scoped instance instDecidableIsContributingDiag (c : ℕ × ℕ → ℕ) (m n j : ℕ) :
    Decidable (IsContributingDiag c m n j) :=
  decidable_of_iff
    (∃ x ∈ diagColorSet c m n j, IsContributesColor c m n j x)
    isContributingDiag_iff_exists_mem.symm

theorem IsContributingDiag.mem_Icc {c : ℕ × ℕ → ℕ} {m n j : ℕ}
    (h : IsContributingDiag c m n j) : j ∈ Finset.Icc 1 (m + n - 1) :=
  let ⟨_, hx⟩ := h
  hx.1

end ContributingDiagonals
end
end Papers.arxiv_2301_10349
