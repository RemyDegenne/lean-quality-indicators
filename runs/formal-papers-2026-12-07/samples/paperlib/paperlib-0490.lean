public section

namespace PaperLib

attribute [instance] instDecidableEq

section NonInterdefinabilityAndWitnesses

universe u

namespace UnaryModalFormula

variable {K : Type u}

theorem exists_nontrivial_not_subsumesWith :
    ∃ (W : Type) (_ : Nontrivial W) (R : SetRel W W) (V : ℕ → Set W) (w v : W),
      ¬ SubsumesWith (Set.univ : Set PosModalOp) PosModalOp.sem R V w PosModalOp.sem R V v := by
  refine ⟨ℤ, ⟨⟨0, 1, Int.zero_ne_one⟩⟩, ∅, fun _ ↦ {z | 0 < z}, 1, 0, fun h ↦ ?_⟩
  have hsat := h (.var 0) (show (0 : ℤ) < 1 by omega)
  simp only [satisfiesWith_var, Set.mem_ofPred_eq] at hsat; omega

end UnaryModalFormula
end NonInterdefinabilityAndWitnesses
end PaperLib
end
