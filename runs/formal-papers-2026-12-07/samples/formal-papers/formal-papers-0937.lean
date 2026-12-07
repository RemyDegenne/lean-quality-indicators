public section

namespace Papers.arxiv_2603_14105

open scoped BigOperators

open MeasureTheory intervalIntegral

section InversionSymmetry

theorem first_born_zone_center_vanishing {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {invOp : H →ₗᵢ[ℂ] H} (hInv : IsInversionOperator invOp)
    {dipoleOp : H →ₗ[ℂ] H} (hOdd : IsParityOddOperator invOp dipoleOp)
    {ψ0 ψi : H} (hψ0 : ψ0 ≠ 0) {η : ℂ}
    (hPar0 : invOp ψ0 = η • ψ0) (hParI : invOp ψi = η • ψi) :
    inner ℂ ψ0 (dipoleOp ψi) = 0 := by
  obtain ⟨hSign, hConj⟩ := parity_sq_eq_one_of_isInversionOperator hInv hψ0 hPar0
  exact zone_center_matrix_element_eq_zero_of_parity hOdd hSign hConj hParI hPar0

end InversionSymmetry
end Papers.arxiv_2603_14105
end
