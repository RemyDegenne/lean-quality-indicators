@[expose] public section

open scoped Matrix

open Matrix (GeneralLinearGroup)

open NumberTheory GaloisDeformation

open TauCeti.Deformation (PreservesSurjectivePullbacks SatisfiesH4)

namespace NumberTheory.ModularityLifting.AdequateSubgroupSupply

section AdjointBridges

@[simp] theorem val_adZeroHModEquivTracelessSubtype_symm_apply {k : Type*} [CommRing k] {n : ℕ}
    (H : Subgroup (GeneralLinearGroup (Fin n) k)) (y : tracelessAdjointSubmodule H.subtype) :
    ((adZeroHModEquivTracelessSubtype k H).symm y).val = y.1.toMatrix := rfl

end AdjointBridges
end NumberTheory.ModularityLifting.AdequateSubgroupSupply
end
