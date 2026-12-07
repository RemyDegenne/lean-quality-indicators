public section

namespace Papers.arxiv_2605_06533

open CategoryTheory

open scoped SetRel

theorem buffer_right_sim_fullY (n : ℕ) :
    rightPred n ~[lowerRel bufferBisim] fullY n := by
  rw [mem_lowerRel]
  rintro x rfl
  exact ⟨.slotA n, Or.inl rfl, Or.inr ⟨n, Or.inr rfl, Or.inl rfl⟩⟩

end Papers.arxiv_2605_06533
end
