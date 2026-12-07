public section

noncomputable section

open MeasureTheory Real Set Filter

open scoped Topology ContDiff

namespace Papers.arxiv_2402_16426

section RemarkNejednakost

theorem gelfandShilov_remarkWeight_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s τ σ A B C : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hτ : 0 < τ) (hσ : 1 < σ)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    {φ : ℝ → E} (hφ : ContDiff ℝ ∞ φ)
    (hbd : ∀ x : ℝ, ∀ k q : ℕ,
      ‖x ^ k • iteratedDeriv q φ x‖ ≤ C * A ^ k * B ^ q * remarkWeight s τ σ k q) :
    ∃ A₁ > (0 : ℝ), ∃ B₁ > (0 : ℝ), ∃ C₁ > (0 : ℝ), ∀ x : ℝ, ∀ k q : ℕ,
      ‖iteratedDeriv q (fun y : ℝ ↦ y ^ k • φ y) x‖ ≤
        C₁ * A₁ ^ k * B₁ ^ q * remarkWeight s τ σ k q := by
  obtain ⟨A₁, hA₁, B₁, hB₁, C₁, hC₁, hout⟩ :=
    gelfandShilov_remarkWeight_bound_uniform (E := E) hτ hσ hA hB hC
  exact ⟨A₁, hA₁, B₁, hB₁, C₁, hC₁, hout hs0 hs1 hφ hbd⟩

end RemarkNejednakost
end Papers.arxiv_2402_16426
end
end
