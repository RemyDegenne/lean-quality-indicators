public section

namespace RingHom

section InversiveHullSubringTower

variable {R : Type*} [CommRing R]

theorem inversiveHullSubringLevel_eq_map_symm_pow (σ : R →+* R) (m : ℕ) :
    σ.inversiveHullSubringLevel m =
      (σ.inversiveHullSubringLevel 0).map (σ.inversiveHullAut.symm ^ m).toRingHom := by
  ext x
  rw [mem_inversiveHullSubringLevel_iff_iterate_mem_zero, Subring.mem_map]
  simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingAut.coe_pow]
  constructor
  · intro hx
    refine ⟨(σ.inversiveHullAut^[m]) x, hx, ?_⟩
    exact Function.LeftInverse.iterate σ.inversiveHullAut.symm_apply_apply m x
  · rintro ⟨y, hy, rfl⟩
    rwa [Function.RightInverse.iterate σ.inversiveHullAut.apply_symm_apply m y]

end InversiveHullSubringTower
end RingHom
end
