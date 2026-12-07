public section

namespace Papers.arxiv_2607_15287

open scoped MonoidAlgebra Graph

section VertexSubmodule

variable (p : ℕ) [Fact p.Prime] {α β : Type*} (G : Graph α β) [Finite E(G)]

noncomputable scoped instance instAddCommGroupVertexSubmodule (x : V(G)) :
    AddCommGroup (vertexSubmodule p G x) :=
  Module.addCommMonoidToAddCommGroup (AlgBar p)

lemma vertexSubmodule_def (x : V(G)) :
    vertexSubmodule p G x = Submodule.span (GroupAlgebra p E(G)) {vertexGen p G x} := by rfl

end VertexSubmodule
end Papers.arxiv_2607_15287
end
