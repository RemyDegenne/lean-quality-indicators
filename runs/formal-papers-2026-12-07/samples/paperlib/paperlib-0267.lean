public section

open scoped BigOperators

namespace Optimization

section FractionalLovasz

variable {E : Type*} [Fintype E]

theorem sInf_min_lovaszExtension_div_eq_sInf_lovaszExtension_div [Nontrivial E]
    {f₁ f₂ g : Finset E → ℝ} (hf₁0 : f₁ ∅ = 0) (hf₂0 : f₂ ∅ = 0) (hf₁U : f₁ Finset.univ = 0)
    (hf₂U : f₂ Finset.univ = 0) (hg0 : g ∅ = 0) (hgU : g Finset.univ = 0)
    (hg_pos : ∀ S : Finset E, S.Nonempty → S ≠ Finset.univ → 0 < g S) :
    sInf ((fun x ↦ min (lovaszExtension f₁ x) (lovaszExtension f₂ x) / lovaszExtension g x) ''
        {x : E → ℝ | ∃ e₁ e₂ : E, x e₁ ≠ x e₂}) =
      sInf ((fun x ↦ lovaszExtension (fun S ↦ min (f₁ S) (f₂ S)) x / lovaszExtension g x) ''
        {x : E → ℝ | ∃ e₁ e₂ : E, x e₁ ≠ x e₂}) := by
  have hm0 : min (f₁ ∅) (f₂ ∅) = 0 := by rw [hf₁0, hf₂0, min_self]
  have hmU : min (f₁ Finset.univ) (f₂ Finset.univ) = 0 := by rw [hf₁U, hf₂U, min_self]
  rw [sInf_min_lovaszExtension_div_eq_sInf_div hf₁0 hf₂0 hf₁U hf₂U hg0 hgU hg_pos,
    sInf_lovaszExtension_div_eq hm0 hmU hg0 hgU hg_pos]

end FractionalLovasz
end Optimization
end
