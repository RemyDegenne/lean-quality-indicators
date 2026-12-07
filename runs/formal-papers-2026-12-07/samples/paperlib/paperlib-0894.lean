public section

open Filter MeasureTheory Set

open scoped Interval Matrix Matrix.Norms.Operator Nat NNReal Topology

noncomputable section

namespace Matrix

attribute [local instance] Matrix.linftyOpTopologicalSpace

section RadonEquivalence

variable {n m 𝕜 : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] [RCLike 𝕜]

theorem eqOn_radonQuotient_of_isMatrixRiccatiSolOn {A : ℝ → Matrix n n 𝕜}
    {B : ℝ → Matrix m m 𝕜} {P : ℝ → Matrix m n 𝕜} {Q : ℝ → Matrix n m 𝕜}
    {W : ℝ → Matrix n m 𝕜} (W₀ : Matrix n m 𝕜) {b x₀ : ℝ}
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 b)
    (hP : PeanoBaker.IsBoundedIntegrableOn P 0 b) (hQ : PeanoBaker.IsBoundedIntegrableOn Q 0 b)
    (hx₀ : x₀ ∈ Icc 0 b) (hW0 : W 0 = W₀) (hW : IsMatrixRiccatiSolOn A B P Q W x₀) :
    (∀ x ∈ Icc 0 x₀, IsUnit (radonRightBot A B P Q W₀ x)) ∧
      (∀ x ∈ Icc 0 x₀, W x = radonRightTop A B P Q W₀ x * (radonRightBot A B P Q W₀ x)⁻¹) ∧
      (∀ x ∈ Icc 0 x₀, W x = (radonLeftSnd A B P Q W₀ x)⁻¹ * radonLeftFst A B P Q W₀ x) := by
  obtain ⟨hK, hZ_eq⟩ := riccati_radon_lift W₀ hA hB hP hQ hx₀ hW0 hW
  have hW₁_eq : ∀ x ∈ Icc 0 x₀, W x * TauCeti.dysonSeriesLeft (fun s ↦ P s * W s + B s) x =
      radonRightTop A B P Q W₀ x := fun x hx ↦ by
    simpa only [Matrix.toRows₁_fromRows, radonRightTop_def] using
      congrArg Matrix.toRows₁ (hZ_eq hx)
  have hW₂_eq : ∀ x ∈ Icc 0 x₀, TauCeti.dysonSeriesLeft (fun s ↦ P s * W s + B s) x =
      radonRightBot A B P Q W₀ x := fun x hx ↦ by
    simpa only [Matrix.toRows₂_fromRows, radonRightBot_def] using
      congrArg Matrix.toRows₂ (hZ_eq hx)
  have hunit : ∀ x ∈ Icc 0 x₀, IsUnit (radonRightBot A B P Q W₀ x) := fun x hx ↦ by
    rw [← hW₂_eq x hx]; exact PeanoBaker.isUnit_dysonSeriesLeft_of_isBoundedIntegrableOn hK hx
  have hquot : ∀ x ∈ Icc 0 x₀,
      W x = radonRightTop A B P Q W₀ x * (radonRightBot A B P Q W₀ x)⁻¹ := fun x hx ↦ by
    have hdetW := (Matrix.isUnit_iff_isUnit_det _).mp (hunit x hx)
    rw [← hW₁_eq x hx, ← hW₂_eq x hx]
    exact (Matrix.mul_nonsing_inv_cancel_right _ _ (by rwa [hW₂_eq x hx])).symm
  refine ⟨hunit, hquot, fun x hx ↦ ?_⟩
  rw [hquot x hx,
    radonRight_eq_radonLeft W₀ hA hB hP hQ (Icc_subset_Icc_right hx₀.2 hx) (hunit x hx)]

end RadonEquivalence
end Matrix
end
end
