@[expose] public section

namespace Papers.arxiv_2407_14273

open Matrix

section CoreDefinitions

theorem traceDiff_comm (F : Type*) [Field F] (m n r k : ℕ) :
    traceDiff F m n r k = traceDiff F n m r k := by
  rw [traceDiff_def, traceDiff_def, partialTraceCard_comm F m n r k 0,
    partialTraceCard_comm F m n r k 1]

end CoreDefinitions
end Papers.arxiv_2407_14273
end
