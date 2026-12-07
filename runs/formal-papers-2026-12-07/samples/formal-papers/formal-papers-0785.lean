public section

namespace Papers.arxiv_2607_01110

open Set

universe u

section UndefinabilityGallery

theorem not_isDefinableIn_nonTotality_minimalOrderFrameClass {V : Type*} {sem : TemporalSem}
    {O : OrderType} (hO : O = .PRE ∨ O = .sPRE ∨ O = .PO) :
    ¬ IsDefinableIn sem V .nonTotality (minimalOrderFrameClass.{u} O) := by
  refine not_isDefinableIn_minimalOrderFrameClass_of_sPRE_pmorphism hO
    figSurjSrc figSurjTgt
    (fun _ ↦ ⟨fun _ ↦ id, fun _ _ _ h _ ↦ h⟩)
    (fun _ ↦ ⟨fun _ ↦ id, fun _ _ _ h _ ↦ h⟩)
    figSurjSrc_isMinimal figSurjTgt_isMinimal figSurjPMorphism ?_ ?_
  · intro w w' h
    rcases fin2ToUnitFrame_hasFunc_eq h with ⟨rfl, rfl⟩
    refine (isNonTotalPFun_iff_exists _).mpr ⟨(0 : Fin 2), fun h01 ↦ ?_⟩
    have hEq : (0 : Fin 2) = 1 := h01
    exact absurd hEq (by decide)
  · intro hntot
    rcases (isNonTotalPFun_iff_exists _).mp (hntot 0 1 ⟨(), trivial⟩) with ⟨⟨⟩, hnot⟩
    exact hnot trivial

end UndefinabilityGallery
end Papers.arxiv_2607_01110
end
