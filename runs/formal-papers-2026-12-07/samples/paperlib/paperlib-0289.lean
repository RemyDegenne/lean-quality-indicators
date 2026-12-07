@[expose] public section

namespace Polynomial

section CriticalPointsAndLocalDegree

variable {R : Type*} [CommRing R]

lemma criticalPoints_def (f : R[X]) : f.criticalPoints = {c : R | f.derivative.eval c = 0} := rfl

end CriticalPointsAndLocalDegree
end Polynomial
end
