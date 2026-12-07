@[expose] public section

namespace BipartiteGraph

section CanonicalFamilies

variable {A B : Type*}

@[simp] lemma matching_swap (n : ℕ) : (matching n).swap = matching n :=
  ext_adj (fun _ _ ↦ by simp [eq_comm])

end CanonicalFamilies
end BipartiteGraph
end
