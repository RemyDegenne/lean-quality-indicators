public section

open scoped Cardinal Ordinal

open Cardinal Filter Order Set

universe u w

namespace ZFClass

section ModelWimmers

variable {u}

theorem IsForcedUltrafilterOn.exists_forcesMem_of_not_forcesMem {M : ZFClass.{u}}
    (hM : M.IsZFModel) {pSet leSet one X uDot a : ZFSet.{u}}
    (hu : M.IsForcedUltrafilterOn pSet leSet one X uDot)
    (hXM : X ∈ M) (ha : a ∈ M.powersetM X)
    (hnot : ¬ ForcesMem pSet leSet one (ZFSet.checkName one (X \ a)) uDot) :
    ∃ q ∈ pSet, ForcesMem pSet leSet q (ZFSet.checkName one a) uDot := by
  have hP := hu.1.1
  have hcompM : X \ a ∈ M.powersetM X :=
    (mem_powersetM_iff).mpr
      ⟨fun z hz ↦ (ZFSet.mem_sdiff.mp hz).1,
        hM.isRudimentaryClosed.sdiff_mem hXM (mem_powersetM_iff.mp ha).2⟩
  have hnotdense : ¬ ∀ p ∈ pSet, ZFSet.pair p one ∈ leSet →
      ∃ q ∈ pSet, ZFSet.pair q p ∈ leSet ∧
        ForcesMem pSet leSet q (ZFSet.checkName one (X \ a)) uDot := fun hd ↦
    hnot (forcesMem_of_dense hP hP.1 hd)
  push Not at hnotdense
  obtain ⟨p, hp, _, hpno⟩ := hnotdense
  obtain ⟨q, hq, hqp, hqa | hqc⟩ := hu.2 p hp a ha
  · exact ⟨q, hq, hqa⟩
  · exact (hpno q hq hqp hqc).elim

end ModelWimmers
end ZFClass
end
