@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidedCategory

namespace CategoryTheory

namespace G2Quantum

namespace G2PowCat

variable {F : Type} [Field F] {v : Fˣ} {hv : ValidParam v} {hv2 : (v : F) ^ 2 + 1 ≠ 0}

@[simp] lemma tensorObj_len (X Y : G2PowCat v hv hv2) : (X ⊗ Y).len = X.len + Y.len := rfl

end G2PowCat
end G2Quantum
end CategoryTheory
end
end
