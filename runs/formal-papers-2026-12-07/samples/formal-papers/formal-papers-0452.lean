public section

namespace Papers.arxiv_2603_13720

open Complex Filter MeasureTheory Set

open scoped NumberField Topology

universe u

theorem quotientClassCount_int_four_mul_two_two
    (M : IsDedekindDomain.HeightOneSpectrum ℤ) (hM : M.asIdeal = Ideal.span {(2 : ℤ)}) :
    quotientClassCount (D := ℤ) {x : ℤ | 4 ∣ x} M 2 = 1 :=
  quotientClassCount_int_four_mul_two_add_two M hM 0

end Papers.arxiv_2603_13720
end
