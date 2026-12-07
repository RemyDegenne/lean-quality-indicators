@[expose] public section

open Coalgebra Bialgebra TensorProduct

universe u

namespace HopfAlgebra

namespace SweedlerFour

section RingAndHopf

variable {R : Type u} [CommRing R]

@[simp, grind =] theorem g_mul_g : (g : SweedlerFour R) * g = 1 := by ext <;> simp

end RingAndHopf
end SweedlerFour
end HopfAlgebra
end
