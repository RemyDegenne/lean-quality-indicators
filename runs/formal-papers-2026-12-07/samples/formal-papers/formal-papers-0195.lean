public section

namespace Papers.arxiv_2410_18753

namespace VirtuallyAbelianPresentation

variable (P : VirtuallyAbelianPresentation)

@[simp, grind =]
theorem mem_xGenList_iff (u : NormalFormWord P.rank P.index) :
    u ∈ P.xGenList ↔ u ∈ P.extGenList ∧ u.transIdx = P.zeroTrans := by simp [xGenList]

end VirtuallyAbelianPresentation
end Papers.arxiv_2410_18753
end
