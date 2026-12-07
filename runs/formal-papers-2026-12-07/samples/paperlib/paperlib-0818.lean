@[expose] public section

namespace OrigamiFlatFold

namespace CreaseSign

@[simp] lemma flip_ne_self (s : CreaseSign) : flip s ≠ s := by cases s <;> decide

end CreaseSign
end OrigamiFlatFold
end
