@[expose] public section

open Filter MeasureTheory Polynomial ProbabilityTheory TauCeti.Probability

open scoped ComplexConjugate Nat NNReal Topology

namespace ProbabilityTheory

theorem integral_norm_sq_hermite_add_I_mul_gaussianReal (k : ℕ) (y : ℝ) :
    ∫ x : ℝ,
        ‖aeval ((x : ℂ) + Complex.I * y) (hermite k) / Real.sqrt (k ! : ℝ)‖ ^ 2
          ∂(gaussianReal 0 1) =
      ∑ r ∈ Finset.range (k + 1), (Nat.choose k r : ℝ) * y ^ (2 * r) / (r ! : ℝ) := by
  let c : ℕ → ℂ := fun r ↦
    (Nat.choose k r : ℂ) * (Complex.I * y) ^ r / Real.sqrt (k ! : ℝ)
  have heq :
      (fun x : ℝ ↦
        ‖aeval ((x : ℂ) + Complex.I * y) (hermite k) / Real.sqrt (k ! : ℝ)‖ ^ 2) =
      fun x : ℝ ↦ ∑ r ∈ Finset.range (k + 1), ∑ s ∈ Finset.range (k + 1),
        (c r * star (c s)).re *
          (aeval x (hermite (k - r)) * aeval x (hermite (k - s))) :=
    funext fun x ↦ norm_sq_hermite_add_I_mul_eq_sum k x y
  rw [heq, integral_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun s _ ↦
    (integrable_hermite_mul_hermite_gaussianReal (k - r) (k - s)).const_mul _]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [integral_finsetSum _ fun s _ ↦
    (integrable_hermite_mul_hermite_gaussianReal (k - r) (k - s)).const_mul _]
  have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hinner :
      (∑ s ∈ Finset.range (k + 1),
        ∫ x : ℝ, (c r * star (c s)).re *
          (aeval x (hermite (k - r)) * aeval x (hermite (k - s))) ∂(gaussianReal 0 1)) =
        (c r * star (c r)).re * ((k - r)! : ℝ) := by
    have hterm : ∀ s ∈ Finset.range (k + 1),
        (∫ x : ℝ, (c r * star (c s)).re *
          (aeval x (hermite (k - r)) * aeval x (hermite (k - s))) ∂(gaussianReal 0 1)) =
          if s = r then (c r * star (c r)).re * ((k - r)! : ℝ) else 0 := by
      intro s hs
      have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      rw [integral_const_mul, TauCeti.integral_hermite_mul_hermite_gaussianReal]
      by_cases hsr : s = r
      · subst hsr
        simp
      · have hne : k - r ≠ k - s := fun h ↦ hsr (by omega)
        simp [hsr, hne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [hr]
  rw [hinner]
  have hnorm_c : (c r * star (c r)).re = ‖c r‖ ^ 2 := by
    have h1 : ((‖c r‖ ^ 2 : ℝ) : ℂ) = c r * star (c r) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm]
      rfl
    exact (congrArg Complex.re h1).symm
  rw [hnorm_c]
  dsimp only [c]
  rw [norm_div, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [div_pow, mul_pow, ← pow_mul, mul_comm r 2, pow_mul, sq_abs, ← pow_mul,
    Real.sq_sqrt (Nat.cast_nonneg k !)]
  have hfac_k : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hfac_r : (r ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  have hchoose : (Nat.choose k r : ℝ) * (r ! : ℝ) * ((k - r)! : ℝ) = (k ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hrk
  field_simp [hfac_k, hfac_r]
  linear_combination (Nat.choose k r : ℝ) * y ^ (2 * r) * hchoose

end ProbabilityTheory
end
