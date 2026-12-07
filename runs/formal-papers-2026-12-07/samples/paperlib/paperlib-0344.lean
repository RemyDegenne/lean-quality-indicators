@[expose] public section

namespace Real

theorem exists_int_sub_centeredModulo_eq {lam : ℝ} (hlam : 0 < lam) (x y : ℝ) :
    ∃ k : ℤ, centeredModulo lam y - centeredModulo lam x = (y - x) + (k : ℝ) * (2 * lam) := by
  obtain ⟨k, hk⟩ := exists_int_sub_moduloResidue_eq hlam x y
  refine ⟨-k, ?_⟩
  rw [sub_centeredModulo_eq_sub_moduloResidue, hk, Int.cast_neg]
  ring

end Real
end
