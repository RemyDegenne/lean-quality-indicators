public section

namespace Papers.arxiv_2103_13633

open Finset MvPolynomial TauCeti

open scoped BigOperators

section CodeStructure

theorem traceCodeMap_injective_of_ne_zero {K E : Type*} [Field K] [Finite K]
    [Field E] [Finite E] [Algebra K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (hs : 0 < s) {c : K} (hc : c ≠ 0) :
    Function.Injective (traceCodeMap K E s c) := by
  classical
  have := Fintype.ofFinite K
  have := Fintype.ofFinite E
  rw [injective_iff_map_eq_zero]
  intro b hb
  by_contra hb0
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hpos1 : 0 < Fintype.card K ^ (2 * s - 2) := Nat.pow_pos (by omega)
  have hpos2 : 0 < Fintype.card K - 1 := by omega
  have hprod : 0 < Fintype.card K ^ (2 * s - 2) * (Fintype.card K - 1) :=
    Nat.mul_pos hpos1 hpos2
  by_cases hchar2 : ringChar K = 2
  · have hwt := hammingNorm_traceCodeMap_of_ne_zero_of_charTwo hm hs hchar2 hc hb0
    rw [hb, hammingNorm_zero] at hwt
    split_ifs at hwt <;> omega
  · have hwt := hammingNorm_traceCodeMap_of_ne_zero_of_odd hm hs hchar2 hc hb0
    rw [hb, hammingNorm_zero] at hwt
    split_ifs at hwt with htb
    · omega
    · rcases hwt with h1 | h2 <;> omega

end CodeStructure
end Papers.arxiv_2103_13633
end
