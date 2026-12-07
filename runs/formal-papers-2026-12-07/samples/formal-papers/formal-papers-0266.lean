@[expose] public section

namespace Papers.arxiv_2502_01650

universe u

namespace Layer

@[simp] theorem not_isNonneg_neg {p : Parity} {L : Type u} (r : L) :
    ¬ (Layer.neg r : Layer p L).IsNonneg := by simp [IsNonneg]

end Layer
end Papers.arxiv_2502_01650
end
