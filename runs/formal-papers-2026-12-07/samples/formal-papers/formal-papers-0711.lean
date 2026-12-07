@[expose] public section

namespace Papers.arxiv_2212_07976

universe u

namespace Polarity

@[simp] theorem dual_eq_pos_iff {p : Polarity} : p.dual = .pos ↔ p = .neg := by cases p <;> simp

end Polarity
end Papers.arxiv_2212_07976
end
