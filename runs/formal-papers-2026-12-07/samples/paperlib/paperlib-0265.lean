@[expose] public section

namespace LeftNearAlgebra

section AffineProdModel

namespace AffineProd

@[simp, grind =] theorem zero_snd {R V : Type*} [Zero R] [Zero V] :
    (0 : AffineProd R V).snd = 0 := rfl

end AffineProd
end AffineProdModel
end LeftNearAlgebra
end
