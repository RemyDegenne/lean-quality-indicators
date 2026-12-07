@[expose] public section

open Filter Function

open scoped Topology

namespace CircleDeg1Lift

section CentralExtension

theorem toUnitAddCircleHomeo_eq_one_iff (f : Units CircleDeg1Lift) :
    toUnitAddCircleHomeo f = 1 ↔ ∃ k : ℤ, f = intShiftHom (Multiplicative.ofAdd k) := by
  constructor
  · intro hf
    have hproj : ∀ x : ℝ, (((f : CircleDeg1Lift) x - x : ℝ) : UnitAddCircle) = 0 :=
      fun x ↦ by
        rw [AddCircle.coe_sub, sub_eq_zero, ← toUnitAddCircleHomeo_coe, hf, Homeomorph.one_apply]
    obtain ⟨k, hk⟩ := exists_int_of_continuous_of_forall_mem_zmultiples
      ((continuous_units f).sub continuous_id) hproj
    refine ⟨k, Units.ext (CircleDeg1Lift.ext fun x ↦ ?_)⟩
    have hkx : (f : CircleDeg1Lift) x - x = (k : ℝ) := hk x
    rw [intShiftHom_apply]; linarith
  · rintro ⟨k, rfl⟩
    ext z; induction z using QuotientAddGroup.induction_on with | H x =>
    rw [toUnitAddCircleHomeo_coe, intShiftHom_apply, Homeomorph.one_apply]
    exact (UnitAddCircle.coe_eq_coe_iff_exists_int_sub ((k : ℝ) + x) x).mpr ⟨k, by ring⟩

end CentralExtension
end CircleDeg1Lift
end
