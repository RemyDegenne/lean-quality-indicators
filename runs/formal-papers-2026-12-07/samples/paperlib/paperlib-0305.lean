@[expose] public section

namespace NonUnitalSubring

section UnitizationWitnesses

@[simp, norm_cast] theorem coe_evenInt : (evenInt : Set ℤ) = {k : ℤ | Even k} := rfl

end UnitizationWitnesses
end NonUnitalSubring
end
