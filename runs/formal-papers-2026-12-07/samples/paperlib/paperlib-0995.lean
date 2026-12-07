public section

namespace PaperLib.Combinatorics

section EulerianNumbers

theorem stirlingEulerianNumber_zero_zero {m : ℕ} (hm : 1 ≤ m) :
    stirlingEulerianNumber m 0 0 = 1 := by
  rw [stirlingEulerianNumber_def]
  have huniv :
      (Finset.univ.filter fun w : GeneralizedStirlingPerm m 1 ↦ w.descentCount = 1) =
        Finset.univ := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have h1 := w.one_le_descentCount hm le_rfl
    have h2 := w.descentCount_le
    omega
  rw [huniv, Finset.card_univ, card_generalizedStirlingPerm m 1 hm]
  simp

end EulerianNumbers
end PaperLib.Combinatorics
end
