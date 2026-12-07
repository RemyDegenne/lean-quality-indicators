@[expose] public section

namespace GaloisRepresentations.TaylorWilesTrace

section DegreeTwo

variable {G H K R S T₀ : Type*} [Monoid G] [Monoid H] [Monoid K]
  [CommRing R] [CommRing S] [CommRing T₀]

namespace QuadraticPseudorep

theorem quadDiscr_twist (χ : G →* R) (T : QuadraticPseudorep G R) (x : G) :
    (T.twist χ).quadDiscr x = χ x ^ 2 * T.quadDiscr x := by
  rw [quadDiscr_def, quadDiscr_def, twist_trace, twist_trace, map_mul]
  ring

end QuadraticPseudorep
end DegreeTwo
end GaloisRepresentations.TaylorWilesTrace
end
