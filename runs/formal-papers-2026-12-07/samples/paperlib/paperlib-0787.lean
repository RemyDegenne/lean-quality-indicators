public section

namespace PaperLib

namespace LoopGraph

section Walk

variable {V : Type*}

@[simp] theorem Walk.not_nil_cons {H : LoopGraph V} {u v w : V} (h : H.Adj u v)
    (p : H.Walk v w) : ¬(Walk.cons h p).Nil := id

end Walk
end LoopGraph
end PaperLib
end
