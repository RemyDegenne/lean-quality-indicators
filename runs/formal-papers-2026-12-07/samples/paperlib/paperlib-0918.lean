@[expose] public section

namespace Computability

open Turing

@[simp] lemma verifierTableauParams_inSyms {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
    (M : MicroCompiled tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
    (hinR : Function.Injective inR) (isAcceptSym : Fin M.C → Bool)
    (q pTime : Polynomial ℕ) (x : α) :
    (verifierTableauParams ea M inL inR hinR isAcceptSym q pTime x).inSyms = (ea x).map inL := rfl

end Computability
end
