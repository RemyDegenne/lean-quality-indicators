@[expose] public section

namespace Papers.arxiv_2307_05216

open SimpleGraph

variable {V W : Type*}

@[grind =]
lemma prefixes_iff {G : SimpleGraph V} {w : List V} :
    Prefixes G w ↔ ∀ x, G.IsIndepSet (ones (updateWord (kernelNet G) w x)) := Iff.rfl

end Papers.arxiv_2307_05216
end
