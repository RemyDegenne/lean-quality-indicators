@[expose] public section

open Function Set Submodule

namespace RootPairing

namespace Base

section LeviCharDef

variable {ι R M N : Type*} [CommRing R] [Preorder R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} (b : P.Base)

theorem isLeviCharacteristic_support_iff {x : N} :
    b.IsLeviCharacteristic b.support x ↔ ∀ i ∈ b.support, P.root' i x = 0 :=
  ⟨fun h i hi ↦ h.1 i hi hi, fun h ↦ ⟨fun i hi _ ↦ h i hi, fun _ hi hni ↦ (hni hi).elim⟩⟩

end LeviCharDef
end Base
end RootPairing
end
