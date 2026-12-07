public section

universe u

open scoped NumberField nonZeroDivisors

namespace PaperLib.NumberTheory

section SUnitDescent

open WeierstrassCurve

theorem j_shortTwoTorsionModel_zero_valuation
    {K : Type u} [Field K] [NumberField K] {d : K}
    (P : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    [hW : (shortTwoTorsionModel K 0 d).IsElliptic]
    (hP : P ∈ NumberField.dyadicPrimes K) :
    (shortTwoTorsionModel K 0 d).j = 1728 ∧
    0 ≤ NumberField.ordVal P (shortTwoTorsionModel K 0 d).j ∧
    (3 : ℤ) ∣ NumberField.ordVal P (shortTwoTorsionModel K 0 d).j := by
  have hΔ : (shortTwoTorsionModel K 0 d).Δ ≠ 0 := hW.isUnit.ne_zero
  rw [shortTwoTorsionModel_Δ] at hΔ
  have hd : d ≠ 0 := fun h0 ↦ hΔ (by rw [h0, zero_pow two_ne_zero, mul_zero, zero_mul])
  have hj : (shortTwoTorsionModel K 0 d).j = 1728 := by
    rw [shortTwoTorsionModel_j]
    field_simp [hd]
    ring
  have h2mem : (2 : 𝓞 K) ∈ P.asIdeal := by
    have hlt : P.valuation K (2 : K) < 1 :=
      NumberField.mem_dyadicPrimes_iff_valuation_lt_one.mp hP
    rw [show (2 : K) = algebraMap (𝓞 K) K (2 : 𝓞 K) from (map_ofNat _ 2).symm] at hlt
    exact (P.valuation_lt_one_iff_mem (2 : 𝓞 K)).mp hlt
  have h3not : (3 : 𝓞 K) ∉ P.asIdeal := by
    intro h3
    have h1 : (1 : 𝓞 K) ∈ P.asIdeal := by
      have := P.asIdeal.sub_mem h3 h2mem
      norm_num at this
      exact this
    exact P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  have h3val : NumberField.ordVal P (3 : K) = 0 := by
    have h3eq : (3 : K) = algebraMap (𝓞 K) K (3 : 𝓞 K) := (map_ofNat _ 3).symm
    have hv3 : P.valuation K (3 : K) = 1 := by
      rw [h3eq]
      exact (P.valuation_eq_one_iff_notMem).mpr h3not
    rw [ordVal_eq_valuation_ord, Valuation.ord_def, hv3]
    simp
  have hj_ord : NumberField.ordVal P (shortTwoTorsionModel K 0 d).j =
      6 * (NumberField.ramificationIdxNat K 2 P : ℤ) := by
    rw [hj, show (1728 : K) = (2 : K) ^ 6 * (3 : K) ^ 3 by norm_num,
      NumberField.ordVal_mul P (pow_ne_zero 6 (by norm_num)) (pow_ne_zero 3 (by norm_num)),
      NumberField.ordVal_pow, NumberField.ordVal_pow, h3val, mul_zero, add_zero,
      NumberField.ordVal_two_eq_ramificationIdxNat]
    norm_cast
  refine ⟨hj, ?_, ?_⟩
  · rw [hj_ord]
    exact mul_nonneg (by norm_num) (Int.natCast_nonneg _)
  · rw [hj_ord]
    exact ⟨2 * (NumberField.ramificationIdxNat K 2 P : ℤ), by ring⟩

end SUnitDescent
end PaperLib.NumberTheory
end
