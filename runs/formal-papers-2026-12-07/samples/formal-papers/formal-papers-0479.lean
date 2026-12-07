public section

namespace Papers.arxiv_2309_02750

open scoped BigOperators

namespace FuzzyAutomaton

section Theorem43And44

variable {L X A B : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L]

theorem factorAutomaton_weakLeftInvSeq_kEquivalent
    (𝒜 : FuzzyAutomaton L X A) (k : ℕ)
    (M : A → B → L) (N : B → A → L) (hfac : 𝒜.weakLeftInvSeq k = fuzzyMatMul M N) :
    KEquivalent (𝒜.factorAutomaton M N) 𝒜 k := by
  rw [← kEquivalent_reverse_iff, factorAutomaton_reverse]
  have hfac' : 𝒜.reverse.weakRightInvSeq k =
      fuzzyMatMul (fuzzyTranspose N) (fuzzyTranspose M) := by
    rw [← fuzzyTranspose_weakLeftInvSeq, hfac, fuzzyTranspose_fuzzyMatMul]
  exact factorAutomaton_weakRightInvSeq_kEquivalent 𝒜.reverse k
    (fuzzyTranspose N) (fuzzyTranspose M) hfac'

end Theorem43And44
end FuzzyAutomaton
end Papers.arxiv_2309_02750
end
