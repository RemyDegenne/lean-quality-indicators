@[expose] public section

universe u v w

attribute [instance] FIAlgebra.instCommRing FIAlgebra.instAlgebra

namespace FIIdeal

variable {R : Type u} [CommRing R] {A : FIAlgebra.{u, v} R}

lemma le_comap (I : FIIdeal A) {m n : ℕ} (f : Fin m ↪ Fin n) :
    I.carrier m ≤ (I.carrier n).comap (A.map f).toRingHom := fun _ hx ↦ I.map_mem f hx

end FIIdeal
end
