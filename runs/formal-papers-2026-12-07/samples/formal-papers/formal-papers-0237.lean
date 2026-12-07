public section

namespace Papers.arxiv_2606_23750

noncomputable section

theorem cubicR0_eval_eq_zero {p q : ℝ} (hq : q ≠ 0)
    (hlt : |trinomialDiscriminant 3 p q| < 27 * q ^ 2) :
    (trinomialPoly 3 p q).eval (cubicR0 p q) = 0 := by
  obtain ⟨_, hsum, hprod, hr0, _, _⟩ := cubic_uv_small_discriminant hq hlt
  have hC := cardano_root_zero hsum hprod
  rw [hr0] at hC
  exact Complex.ofReal_injective (by simpa [trinomialPoly_eval] using hC)

end
end Papers.arxiv_2606_23750
end
