@[expose] public section

namespace Papers.arxiv_2204_06733

section DerivedRules

namespace Formula

theorem provable_de2_left {V : Type*} (L : CyclicLogic) (A B : Formula V) :
    Provable L (.disj (A.iterNeg 2) (B.iterNeg 2)) ((Formula.conj A B).iterNeg 2) :=
  .r3 (.r4 (.a1 L A B)) (.r4 (.a2 L A B))

end Formula
end DerivedRules
end Papers.arxiv_2204_06733
end
