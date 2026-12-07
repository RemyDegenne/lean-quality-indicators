public section

open Finset Function

namespace Digraph

section Factors

variable {U V V' W W' ι : Type*}

theorem IsHFactor.congr_pattern {D F : Digraph V} {H : Digraph W} {H' : Digraph W'}
    (h : D.IsHFactor H F) (e : H.Iso H') : D.IsHFactor H' F := by
  rcases h with ⟨hFD, P, hPne, hPdisj, hPuniv, hFarc, hPiso⟩
  exact ⟨hFD, P, hPne, hPdisj, hPuniv, hFarc, fun S hS ↦ let ⟨φ⟩ := hPiso S hS; ⟨φ.trans e⟩⟩

end Factors
end Digraph
end
