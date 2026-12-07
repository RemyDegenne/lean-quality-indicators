@[expose] public section

namespace InfiniteWord

section ClosedRich

variable {α β : Type*}

@[grind =] lemma isClosedRich_iff {u : ℕ → α} :
    IsClosedRich u ↔ 0 < closedRichConstant u := Iff.rfl

end ClosedRich
end InfiniteWord
end
