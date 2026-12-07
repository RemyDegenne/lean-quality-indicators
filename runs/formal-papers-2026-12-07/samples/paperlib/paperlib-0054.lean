public section

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

open Finset TauCeti

section VandermondeFinset

variable (R : Type*) [CommRing R] {σ : Type*} [LinearOrder σ]

variable {R}

@[simp] theorem aeval_vandermondeFinset {A : Type*} [CommRing A] [Algebra R A]
    (v : σ → A) (s : Finset σ) :
    aeval v (vandermondeFinset R s) = ∏ i ∈ s, ∏ j ∈ s with i < j, (v j - v i) := by
  simp [vandermondeFinset_def, map_prod]

end VandermondeFinset
end PaperLib.MvPolynomial
end
