public section

open Set TopologicalSpace

namespace PaperLib.Topology

open _root_.Topology

section DiffHierarchy

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

@[grind =]
theorem isDiffClopen_iff {n : ℕ} {s : Set X} :
    IsDiffClopen n s ↔ IsDiffOpen n s ∧ IsDiffClosed n s := Iff.rfl

end DiffHierarchy
end PaperLib.Topology
end
