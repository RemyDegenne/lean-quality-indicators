@[expose] public section

namespace Papers.arxiv_2105_14012

open Asymptotics Filter Finset

theorem section2a_witness_two :
    IsArtinBase 2 ∧ 1 < |(2 : ℤ)| ∧ 0 < Int.artinOrderRecipSum 2 4 ∧
      ∀ x : ℝ, 0 ≤ x →
        Int.artinOrderRecipSum 2 x ≤ sumOmegaCyclotomicDiv 2 x ∧
          sumOmegaCyclotomicDiv 2 x ≤ sumOmegaPowSubOneDiv 2 x ∧
          sumOmegaPowSubOneDiv 2 x ≤ x := by
  refine ⟨isArtinBase_two, by norm_num, ?_, fun x hx ↦ ?_⟩
  · rw [Int.artinOrderRecipSum_def]
    have hmem : 3 ∈ (Nat.primesBelow ⌈(4 : ℝ)⌉₊).filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ (2 : ℤ)) :=
      Finset.mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨by norm_num, Nat.prime_three⟩, by decide⟩
    have hterm : (0 : ℝ) < 1 / (orderOf ((2 : ℤ) : ZMod 3) : ℝ) := by
      have hord : orderOf ((2 : ℤ) : ZMod 3) = 2 := by
        refine orderOf_eq_of_pow_and_pow_div_prime (by decide) fun q hq hdvd ↦ ?_
        have hq2 := hq.two_le
        have hqle : q ≤ 2 := Nat.le_of_dvd (by decide) hdvd
        interval_cases q
        decide
      rw [hord]
      norm_num
    exact lt_of_lt_of_le hterm (Finset.single_le_sum
      (f := fun p : ℕ ↦ 1 / (orderOf ((2 : ℤ) : ZMod p) : ℝ)) (fun _ _ ↦ by positivity) hmem)
  · refine ⟨artinOrderRecipSum_le_sumOmegaCyclotomicDiv 2 x,
      sumOmegaCyclotomicDiv_le_sumOmegaPowSubOneDiv 2 x, ?_⟩
    have hle := sumOmegaPowSubOneDiv_le_const_mul_of_one_lt (a := 2) (by omega) hx
    simpa [Int.cast_two, div_self (Real.log_pos one_lt_two).ne'] using hle

end Papers.arxiv_2105_14012
end
