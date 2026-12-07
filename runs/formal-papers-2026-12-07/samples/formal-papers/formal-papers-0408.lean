public section

namespace Papers.arxiv_1905_02083

section Canonicalization

namespace RawGregTree

theorem canonize_eq_self {n : ℕ} {T : RawGregTree n} (h : StrictMono T.unlKey) :
    T.canonize = T := by
  rw [canonize_def, Tuple.sort_eq_refl_iff_monotone.mpr h.monotone]
  exact T.permUnl_one

end RawGregTree
end Canonicalization
end Papers.arxiv_1905_02083
end
