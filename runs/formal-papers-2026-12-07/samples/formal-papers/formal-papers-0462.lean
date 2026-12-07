@[expose] public section

namespace Papers.arxiv_2401_01954

open SimpleGraph

section SubwordAndAlternation

variable {V : Type*}

theorem Alternates.mem_left {w : List V} {a b : V} (h : Alternates w a b) : a ∈ w := h.2.1

end SubwordAndAlternation
end Papers.arxiv_2401_01954
end
