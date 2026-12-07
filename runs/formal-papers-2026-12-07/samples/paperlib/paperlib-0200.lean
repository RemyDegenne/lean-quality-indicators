@[expose] public section

namespace OrigamiFlatFold

section IntervalCrossing

variable {α : Type*} [LinearOrder α]

lemma intervalsCross_symm {a b c d : α} (h : IntervalsCross a b c d) :
    IntervalsCross c d a b := h.symm

end IntervalCrossing
end OrigamiFlatFold
end
