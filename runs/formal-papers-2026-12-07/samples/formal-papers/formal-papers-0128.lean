public section

namespace Papers.arxiv_2607_00389

universe u

variable {α : Type u}

theorem suffix_lt_of_kmer_lt [LinearOrder α] {S : List α} {k i j : ℕ}
    (hi : IsValidKmerPos S k i) (hj : IsValidKmerPos S k j)
    (hlt : kmer S k i < kmer S k j) : S.drop i < S.drop j := by
  rw [drop_eq_kmer_append S k i, drop_eq_kmer_append S k j]
  exact List.append_lt_append_of_lt_of_length_eq hlt
    ((length_kmer hi).trans (length_kmer hj).symm) _ _

end Papers.arxiv_2607_00389
end
