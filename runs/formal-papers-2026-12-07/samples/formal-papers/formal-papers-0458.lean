public section

noncomputable section

namespace Papers.arxiv_2310_08374

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w uL u' v' w'

section DepConstList

variable {P : Doctrine.{u, v, w}} {Λ : P.C → Type uL}

variable (P)

@[simp] theorem depConstDiagramMap_refl (l : DepConstList P Λ) :
    depConstDiagramMap P (le_rfl : l ≤ l) =
      Doctrine.Hom.id (addConst P (depListProd P l.entries)) := by
  change addConstMap P (depListProdProj P (le_rfl : l ≤ l)) = _
  rw [depListProdProj_refl, addConstMap_id]

end DepConstList
end Papers.arxiv_2310_08374
end
end
