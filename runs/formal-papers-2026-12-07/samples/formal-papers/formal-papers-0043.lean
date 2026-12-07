public section

noncomputable section

open Polynomial

namespace Papers.arxiv_2609_09943

section

variable {K : Type*} [Field K] {q : ℕ}

theorem lagrangeCoeff_compl_univ [Fintype K] [DecidableEq K] (B : Finset K)
    (α : (Finset.univ \ B : Finset K)) :
    lagrangeCoeff (Finset.univ \ B) α = -(vanishingPoly B).eval (α : K) := by
  have hαB : (α : K) ∉ B := (Finset.mem_sdiff.mp α.2).2
  have hdisj : Disjoint ((Finset.univ \ B).erase (α : K)) B := by
    rw [Finset.disjoint_left]
    exact fun _ hx ↦ (Finset.mem_sdiff.mp (Finset.mem_erase.mp hx).2).2
  have hunion : (Finset.univ \ B).erase (α : K) ∪ B = (Finset.univ : Finset K).erase (α : K) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and,
      and_true]
    constructor
    · rintro (⟨hne, _⟩ | hxB)
      · exact hne
      · rintro rfl; exact hαB hxB
    · intro hne
      by_cases hxB : x ∈ B
      · exact Or.inr hxB
      · exact Or.inl ⟨hne, hxB⟩
  have hprod :
      (∏ β ∈ (Finset.univ \ B).erase (α : K), ((α : K) - β)) *
          (∏ β ∈ B, ((α : K) - β)) = -1 := by
    rw [← Finset.prod_union hdisj, hunion, prod_univ_erase_sub_eq_neg_one]
  rw [lagrangeCoeff_eq_prod_inv, Finset.prod_inv_distrib, eval_vanishingPoly]
  have hne : (∏ β ∈ (Finset.univ \ B).erase (α : K), ((α : K) - β)) ≠ 0 :=
    left_ne_zero_of_mul (by rw [hprod]; exact neg_ne_zero.mpr one_ne_zero)
  apply mul_left_cancel₀ hne
  rw [mul_inv_cancel₀ hne, mul_neg, hprod, neg_neg]

end
end Papers.arxiv_2609_09943
end
end
