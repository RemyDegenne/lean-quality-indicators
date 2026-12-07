@[expose] public section

open scoped MatrixGroups

namespace Papers.arxiv_2402_13986

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

section WeakBasisAndLemma9

@[simp, grind =] theorem DihedralSign.opp_neg : DihedralSign.neg.opp = .pos := rfl

end WeakBasisAndLemma9
end Papers.arxiv_2402_13986
end
