public section

namespace CategoryTheory

open Opposite Simplicial PaperLib.CategoryTheory

section CyclicEmbedding

@[simp] theorem cyclicToNonComm_obj (x : CyclicCategory) :
    cyclicToNonComm.obj x = NonCommSetCat.mk x.len := rfl

end CyclicEmbedding
end CategoryTheory
end
