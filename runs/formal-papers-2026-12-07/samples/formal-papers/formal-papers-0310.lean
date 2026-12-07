@[expose] public section

open scoped Matrix

open Finset

namespace Papers.arxiv_2606_14717

section StarMatrix

variable {ι : Type*} [Fintype ι]

theorem starSchrodingerMatrix_isBlockIrreducible [DecidableEq ι] {c : ι → ℝ} (hc : IsPosFn c)
    (d : ι → ℝ) :
    (starSchrodingerMatrix c d).IsBlockIrreducible := by
  refine ⟨⟨none⟩, ?_⟩
  rintro ⟨s, ⟨x₀, hx₀⟩, hs_ne, hzero⟩
  obtain ⟨y₀, hy₀⟩ : ∃ y : Option ι, y ∉ s := by
    by_contra hall; push Not at hall; exact hs_ne (Finset.eq_univ_iff_forall.mpr hall)
  have hnone_mem : (none : Option ι) ∈ s := by
    cases x₀ with
    | none => exact hx₀
    | some i =>
      by_contra hnone
      have h0 : starSchrodingerMatrix c d none (some i) = 0 := hzero none hnone (some i) hx₀
      simp only [starSchrodingerMatrix_apply_none_some, neg_eq_zero] at h0
      exact (hc i).ne' h0
  cases y₀ with
  | none => exact hy₀ hnone_mem
  | some j =>
    have h0 : starSchrodingerMatrix c d (some j) none = 0 := hzero (some j) hy₀ none hnone_mem
    simp only [starSchrodingerMatrix_apply_some_none, neg_eq_zero] at h0
    exact (hc j).ne' h0

end StarMatrix
end Papers.arxiv_2606_14717
end
