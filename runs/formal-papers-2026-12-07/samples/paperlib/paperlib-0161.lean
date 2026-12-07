public section

open scoped Matrix

namespace InformationTheory.Coding

namespace SystematicSymplecticCode

section CommRing

variable {R S : Type*} [CommRing R] [CommRing S] {r k : ℕ}

@[simp]
theorem mapRingHom_z1 (D : SystematicSymplecticCode R r k) (f : R →+* S) :
    (D.mapRingHom f).z1 = D.z1.map f := by rfl

end CommRing
end SystematicSymplecticCode
end InformationTheory.Coding
end
