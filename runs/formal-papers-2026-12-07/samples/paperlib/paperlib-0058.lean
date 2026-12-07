universe u

public section

namespace PaperLib.Data.TreeAutSiloInterop

theorem kdTreePathSubtree_length_le_height {m : ℕ} {α : Type u}
    {t : Data.SpatialKDTree m α} {p : List (Fin 2)}
    (h : kdTreePathSubtree t p ≠ none) : p.length ≤ t.height := by
  induction t generalizing p with
  | leaf _ => cases p <;> simp at h ⊢
  | split _ _ left right ihl ihr =>
    cases p with
    | nil => simp
    | cons b bs =>
      simp only [List.length_cons, Data.SpatialKDTree.height_split]
      fin_cases b
      · have := ihl (by simpa using h); omega
      · have := ihr (by simpa using h); omega

end PaperLib.Data.TreeAutSiloInterop
end
