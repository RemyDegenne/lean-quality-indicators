@[expose] public section

open ComplexConjugate

open scoped BigOperators InnerProductSpace

namespace ModularForm

theorem not_eigenvalue_neg_add_one_of_cuspidalRamanujan {X : Type*} [Fintype X]
    {T : BrandtSpace X →L[ℂ] BrandtSpace X} {p : ℕ} (hp : 2 ≤ p)
    (hsum : ∀ v : BrandtSpace X, ∑ x : X, T v x = ((p : ℂ) + 1) * ∑ x : X, v x)
    (hram : HasBrandtCuspidalRamanujanBound T p)
    {v : BrandtSpace X} (hv : v ≠ 0) :
    T v ≠ -((p : ℂ) + 1) • v := by
  intro heig
  have hv_cusp : v ∈ brandtCuspidalSubmodule X := by
    rw [mem_brandtCuspidalSubmodule_iff]
    have hs := hsum v
    have heig_sum : (∑ x : X, T v x) = -((p : ℂ) + 1) * ∑ x : X, v x := by
      have h1 : ∀ x : X, T v x = -((p : ℂ) + 1) * v x := fun x ↦ by
        have hx := congrArg (fun u : BrandtSpace X ↦ u x) heig
        simpa using hx
      simp_rw [h1, ← Finset.mul_sum]
    rw [heig_sum] at hs
    have h2 : (2 * ((p : ℂ) + 1)) * ∑ x : X, v x = 0 := by linear_combination -hs
    have hne : (2 * ((p : ℂ) + 1) : ℂ) ≠ 0 := by
      exact_mod_cast (show (2 * (p + 1) : ℕ) ≠ 0 by omega)
    exact (mul_eq_zero.mp h2).resolve_left hne
  have hbound := hram (-((p : ℂ) + 1)) v hv_cusp hv heig
  have hnorm : ‖-((p : ℂ) + 1)‖ = (p : ℝ) + 1 := by
    rw [norm_neg, show ((p : ℂ) + 1) = (((p : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have heig' : T v = (-((p : ℂ) + 1)) • v := by simpa [neg_smul] using heig
  have hbound' := hram (-((p : ℂ) + 1)) v hv_cusp hv heig'
  linarith [two_mul_sqrt_lt_add_one hp]

end ModularForm
end
