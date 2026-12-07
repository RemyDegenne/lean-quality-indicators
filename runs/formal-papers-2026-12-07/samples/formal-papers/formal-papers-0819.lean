public section

open scoped BigOperators

namespace Papers.arxiv_2107_11899

@[simp, grind =]
theorem blocksFun_scaleComposition (r : ℕ) (hr : 0 < r) {n : ℕ} (c : Composition n)
    (i : Fin (scaleComposition r hr c).length) :
    (scaleComposition r hr c).blocksFun i =
      r * c.blocksFun ⟨i.1, (length_scaleComposition r hr c) ▸ i.2⟩ := by
  simp only [Composition.blocksFun, List.get_eq_getElem]
  exact List.getElem_map (f := (r * ·))

end Papers.arxiv_2107_11899
end
