@[expose] public section

open scoped Matrix InnerProductSpace

namespace SimpleGraph

section HeatSemigroup

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem addCayleyHeat_hasDerivAt_mulVec (T : Finset G) (f : G → ℝ) (x : G) (t : ℝ) :
    HasDerivAt (fun s ↦ (addCayleyHeat T s *ᵥ f) x)
      (-((addCayleyHeat T t *ᵥ ((addCayley (T : Set G)).lapMatrix ℝ *ᵥ f)) x)) t := by
  let hH := (addCayley (T : Set G)).isHermitian_lapMatrix ℝ
  let b := hH.eigenvectorBasis; let lam := hH.eigenvalues
  rw [show (fun s ↦ (addCayleyHeat T s *ᵥ f) x) =
      fun s ↦ ∑ i : G, Real.exp (-s * lam i) * ⟪b i, WithLp.toLp 2 f⟫_ℝ * b i x from
    funext fun s ↦ congrFun (addCayleyHeat_mulVec_eq_sum_eigenvectorBasis T s f) x]
  have hderiv : HasDerivAt
      (fun s ↦ ∑ i : G, Real.exp (-s * lam i) * ⟪b i, WithLp.toLp 2 f⟫_ℝ * b i x)
      (∑ i : G, (Real.exp (-t * lam i) * (-lam i)) * ⟪b i, WithLp.toLp 2 f⟫_ℝ * b i x) t :=
    HasDerivAt.fun_sum fun i _ ↦
      (((by simpa using (hasDerivAt_id t).neg.mul_const (lam i) :
        HasDerivAt (fun s : ℝ ↦ -s * lam i) (-lam i) t).exp).mul_const _).mul_const _
  convert hderiv using 1
  have hLf : (addCayley (T : Set G)).lapMatrix ℝ *ᵥ f =
      ∑ i : G, (lam i * ⟪b i, WithLp.toLp 2 f⟫_ℝ) • ⇑(b i) := by
    conv_lhs => rw [lapMatrix_eigenvectorBasis_repr T f]
    rw [Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Matrix.mulVec_smul, hH.mulVec_eigenvectorBasis i, smul_smul, mul_comm]
  rw [hLf, Matrix.mulVec_sum]
  simp only [Finset.sum_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [addCayleyHeat_def, exp_smul_neg_mulVec_of_eigenvector _ (hH.mulVec_eigenvectorBasis i) t]
  simp only [Pi.smul_apply, smul_eq_mul]; ring

end HeatSemigroup
end SimpleGraph
end
