@[expose] public section

namespace Papers.arxiv_2303_15073

open Matrix

section Helpers

theorem eq_zero_of_extremePoint_active_quad_eq_zero
    {n m p : Type*} [Fintype n] [Finite m] [Finite p]
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {v : n → ℝ} (hv : v ∈ Set.extremePoints ℝ (qpFeasible G g H h))
    {W : Matrix.SymmFrobenius n} (hHW : Hᵀ * W.toMatrix = 0)
    (hGW : ∀ i ∈ activeIneq G g v, ∀ j ∈ activeIneq G g v, (Gᵀ * W.toMatrix * G) i j = 0) :
    W = 0 := by
  classical
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite p
  let Act := {i : m // i ∈ activeIneq G g v}
  let Idx := Act ⊕ p
  let A : Matrix n Idx ℝ := Matrix.of fun a idx ↦
    match idx with | Sum.inl i => G a i.1 | Sum.inr k => H a k
  have hker : ∀ d : n → ℝ, Aᵀ *ᵥ d = 0 → d = 0 := fun d hd ↦
    (mem_extremePoints_qpFeasible_iff.mp hv).2 d
      (fun i hi ↦ by
        have hi' : i ∈ activeIneq G g v := mem_activeIneq_iff.mpr hi
        simpa [A, Matrix.mulVec, dotProduct] using congrFun hd (Sum.inl ⟨i, hi'⟩))
      (by ext k; simpa [A, Matrix.mulVec, dotProduct] using congrFun hd (Sum.inr k))
  have hsurj : ∀ y : n → ℝ, ∃ u : Idx → ℝ, A *ᵥ u = y := fun y ↦ by
    let B : Matrix (Idx ⊕ Idx) n ℝ := Matrix.fromRows Aᵀ (-Aᵀ)
    have hhom : ∀ d : n → ℝ, B *ᵥ d ≤ 0 → y ⬝ᵥ d ≤ 0 := fun d hd ↦ by
      have hd0 : Aᵀ *ᵥ d = 0 := by
        ext idx
        have h1 : (B *ᵥ d) (Sum.inl idx) ≤ 0 := hd (Sum.inl idx)
        have h2 : (B *ᵥ d) (Sum.inr idx) ≤ 0 := hd (Sum.inr idx)
        simp only [B, Matrix.fromRows_mulVec, Sum.elim_inl, Sum.elim_inr,
          Matrix.neg_mulVec, Pi.neg_apply] at h1 h2
        exact le_antisymm h1 (neg_nonpos.mp h2)
      rw [hker d hd0, dotProduct_zero]
    obtain ⟨ξ, _, hBξ⟩ := (B.farkas_homogeneous y).mpr hhom
    refine ⟨fun idx ↦ ξ (Sum.inl idx) - ξ (Sum.inr idx), ?_⟩
    ext a; have ha := congrFun hBξ a
    have hBT : Bᵀ = Matrix.fromCols A (-A) := by simp [B, Matrix.transpose_fromRows]
    rw [hBT, Matrix.fromCols_mulVec] at ha
    simp only [Pi.add_apply, Matrix.neg_mulVec, Pi.neg_apply] at ha
    have hsub : (A *ᵥ fun idx ↦ ξ (Sum.inl idx) - ξ (Sum.inr idx)) a =
        (A *ᵥ (ξ ∘ Sum.inl)) a - (A *ᵥ (ξ ∘ Sum.inr)) a := by
      change (A *ᵥ ((ξ ∘ Sum.inl) - (ξ ∘ Sum.inr))) a = _; rw [Matrix.mulVec_sub, Pi.sub_apply]
    linarith
  have hAWA : Aᵀ * W.toMatrix * A = 0 := by
    ext idx₁ idx₂
    have hentry (k : p) (idx : Idx) : (Aᵀ * W.toMatrix * A) (Sum.inr k) idx = 0 := by
      have hk (b : n) : (∑ a : n, H a k * W.toMatrix a b) = 0 := by
        simpa [Matrix.mul_apply] using congrFun (congrFun hHW k) b
      have h1 : (Aᵀ * W.toMatrix * A) (Sum.inr k) idx =
          ∑ b : n, (∑ a : n, H a k * W.toMatrix a b) * A b idx := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ rfl
      rw [h1]; simp [hk]
    rcases idx₁ with i | k
    · rcases idx₂ with j | k
      · simpa [A, Matrix.mul_apply, Matrix.transpose_apply] using hGW i.1 i.2 j.1 j.2
      · have hsymm : (Aᵀ * W.toMatrix * A) (Sum.inl i) (Sum.inr k) =
            (Aᵀ * W.toMatrix * A) (Sum.inr k) (Sum.inl i) := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
          rw [W.toMatrix_apply_comm a b]; ring
        rw [hsymm, hentry k (Sum.inl i)]; rfl
    · rw [hentry k idx₂]; rfl
  ext a b; obtain ⟨u₁, hu₁⟩ := hsurj (Pi.single a 1); obtain ⟨u₂, hu₂⟩ := hsurj (Pi.single b 1)
  have hquad : (A *ᵥ u₁) ⬝ᵥ (W.toMatrix *ᵥ (A *ᵥ u₂)) = u₁ ⬝ᵥ ((Aᵀ * W.toMatrix * A) *ᵥ u₂) := by
    rw [mulVec_dotProduct_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hsingle : (Pi.single a (1 : ℝ)) ⬝ᵥ (W.toMatrix *ᵥ Pi.single b (1 : ℝ)) =
      W.toMatrix a b := by
    simp [Matrix.mulVec_single]
  rw [← hsingle, ← hu₁, ← hu₂, hquad, hAWA, Matrix.zero_mulVec, dotProduct_zero, map_zero,
    Matrix.zero_apply]

end Helpers
end Papers.arxiv_2303_15073
end
