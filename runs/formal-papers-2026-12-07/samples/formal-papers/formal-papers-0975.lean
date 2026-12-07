@[expose] public section

namespace Papers.arxiv_2312_03426

universe u v w w'

section ForwardTranslation

variable {P : Type u} {W : Type v} {L : Type w}

lemma not_occursWorld_translateIGSeq {x y : W} (hyx : y ≠ x) (Γ Δ : Multiset (CondFormula P))
    (B : List (CondBlock P × L)) : ¬ (translateIGSeq x Γ Δ B).occursWorld y := by
  rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩)
  · simp [translateIGSeq] at h
  · simp only [translateIGSeq, Multiset.mem_coe, List.mem_map, Prod.mk.injEq] at h
    obtain ⟨_, _, _, hEq⟩ := h; exact hyx hEq.symm
  · simp only [translateIGSeq, Multiset.mem_map, Prod.mk.injEq] at h
    obtain ⟨_, _, hEq, _⟩ := h; exact hyx hEq.symm
  · simp only [translateIGSeq, Multiset.mem_map, Prod.mk.injEq] at h
    obtain ⟨_, _, hEq, _⟩ := h; exact hyx hEq.symm

end ForwardTranslation
end Papers.arxiv_2312_03426
end
