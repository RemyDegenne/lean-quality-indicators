public section

universe u

namespace FirstOrder.SetTheory

open FirstOrder FirstOrder.Language BoundedFormula

namespace ZFC

section ZFCModelInfrastructure

theorem zfc_mem_irrefl {M : Type*} [Language.setTheory.Structure M] [M ⊨ zfcTheory] (x : M) :
    ¬ Structure.RelMap Language.setTheory.memSymb ![x, x] := by
  intro hxx
  obtain ⟨p, hp⟩ := zfc_upair x x
  obtain ⟨m, hmp, hmin⟩ := zfc_found p ⟨x, (hp x).2 (Or.inl rfl)⟩
  rcases (hp m).1 hmp with rfl | rfl <;> exact hmin m hxx ((hp m).2 (Or.inl rfl))

end ZFCModelInfrastructure
end ZFC
end FirstOrder.SetTheory
end
