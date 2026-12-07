public section

namespace PaperLib

namespace Semitopology

section ClosureCalculus

variable {α : Type*} [Semitopology α]

theorem closure_ofTopologicalSpace (X : Type*) [TopologicalSpace X] (s : Set X) :
    @closure X (ofTopologicalSpace X) s = _root_.closure s := by
  rw [@closure_eq_sInter_isClosed X (ofTopologicalSpace X)]
  congr 1; ext c
  exact and_congr_left fun _ ↦ isClosed_ofTopologicalSpace_iff

end ClosureCalculus
end Semitopology
end PaperLib
end
