@[expose] public section

namespace GaloisRepresentations.BellaicheSignDichotomy.DihedralQuaternionSigns

open Matrix

section DihedralEight

theorem isNormCompatible_dihedralTrivial_sign :
    IsNormCompatible dihedralTrivialInd (quadSignChar ℚ dihedralEta) := fun h ↦ by
  rw [quadSignChar_of_mem_ker ℚ dihedralEta h.2]
  exact mul_one 1

end DihedralEight
end GaloisRepresentations.BellaicheSignDichotomy.DihedralQuaternionSigns
end
