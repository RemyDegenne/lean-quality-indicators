public section

namespace PaperLib.Logic.SecondOrder

open FirstOrder Language Structure

open Cslib.Logic Cslib.Logic.PL

universe u v w w'

theorem KromClause.realize_iff {L : Language.{u, v}} {Var : Type} {arity : Var → ℕ} {width : ℕ}
    {M : Type w'} [L.Structure M] (c : KromClause L arity width)
    (R : ∀ i : Var, Set (Fin (arity i) → M)) (x : Fin width → M) :
    c.Realize R x ↔ (c.guard.Realize x → ∃ l ∈ c.lits, l.Realize R x) := Iff.rfl

end PaperLib.Logic.SecondOrder
end
