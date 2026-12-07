public section

open scoped ContinuousMap

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory

universe v u

attribute [instance] TopOperad.topOp

namespace TopOperad

section TopologicalAlgebras

attribute [instance] TopAlg.topCarrier

namespace TopAlg

@[simp, grind =] lemma prod_str {O : TopOperad.{v}} (A B : TopAlg.{v, u} O) :
    (prod A B).str = A.str.prod B.str := rfl

end TopAlg
end TopologicalAlgebras
end TopOperad
end PaperLib.CategoryTheory
end
