@[expose] public section

namespace FirstOrder.Language

open FirstOrder

section CodeConstructors

theorem lt_funcCode_of_mem {n f : ℕ} {l : List ℕ} {x : ℕ} (hx : x ∈ l) :
    x < funcCode n f (Encodable.encode l) := lt_tag_triple_of_mem Nat.one_pos hx

end CodeConstructors
end FirstOrder.Language
end
