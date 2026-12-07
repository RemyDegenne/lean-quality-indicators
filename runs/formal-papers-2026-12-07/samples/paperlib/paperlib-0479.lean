public section

open MulOpposite

open scoped TensorProduct

namespace PaperLib.RingExtension

universe u v w

section CommutativeBridge

variable {B : Type v} {A : Type u} [CommRing B] [CommRing A] [Algebra B A]

theorem isWeaklySeparable_algebraMap_iff :
    IsWeaklySeparable (algebraMap B A) ↔ ∀ D : Derivation B A A, D = 0 := by
  refine ⟨fun h D ↦ ?_, fun h D ↦ ?_⟩
  · obtain ⟨v, hv⟩ := (BDerivation.isInner_iff_exists _).mp (h (bDerivationEquivDerivation.symm D))
    ext a
    have ha := hv a
    simp only [bDerivationEquivDerivation_symm_apply, mul_comm v a, sub_self] at ha
    exact ha
  · refine (BDerivation.isInner_iff_exists D).mpr ⟨0, fun a ↦ ?_⟩
    simpa using congrArg (fun f : Derivation B A A ↦ f a) (h (bDerivationEquivDerivation D))

end CommutativeBridge
end PaperLib.RingExtension
end
