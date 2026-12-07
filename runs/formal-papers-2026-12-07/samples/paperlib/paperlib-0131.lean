public section

open Set

open scoped Matrix Topology

namespace Matrix

section PinvMinima

theorem argmin_inhomogQuad_eq_setOf_mulVec_add_eq_zero {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    (hA : A.PosSemidef) {a : n → ℝ} (ha : a ∈ Set.range A.mulVec) {a₀ : ℝ} :
    {x : n → ℝ | ∀ y : n → ℝ, inhomogQuad A a a₀ x ≤ inhomogQuad A a a₀ y} =
      {x : n → ℝ | A *ᵥ x + a = 0} := by
  ext x
  rw [mem_ofPred_eq, mem_ofPred_eq, ← inhomogQuad_eq_sub_dotProduct_pinv_iff (a₀ := a₀) hA ha]
  refine ⟨fun h ↦ le_antisymm ?_ (sub_dotProduct_pinv_le_inhomogQuad hA ha x), fun hx y ↦ ?_⟩
  · simpa only [inhomogQuad_neg_pinv_mulVec ha] using h (-(A.pinv *ᵥ a))
  · rw [hx]
    exact sub_dotProduct_pinv_le_inhomogQuad hA ha y

end PinvMinima
end Matrix
end
