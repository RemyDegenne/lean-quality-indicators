public section

open Filter Finset Function MeasureTheory Metric OnePoint Polynomial Set TopologicalSpace

open scoped ComplexConjugate Nat Real Topology

namespace Papers.arxiv_2312_12931

noncomputable section

theorem pfmOmega_eq_sum_oldBasisOmega {m : ℕ} {n : ℤ} (hn : n.natAbs ≤ m) :
    pfmOmega m n =
      (-1 : ℂ) ^ n • ∑ j ∈ range (m - n.natAbs + 1),
        ((m.choose (n.natAbs + j) : ℂ) * ((m + n.natAbs + j).choose j : ℂ)) •
          (if 0 ≤ n then oldBasisOmega j (j + n.natAbs)
           else oldBasisOmega (j + n.natAbs) j) := by
  rcases le_or_gt 0 n with hnonneg | hneg
  · have hnd : n = (n.natAbs : ℤ) := (Int.natAbs_of_nonneg hnonneg).symm
    conv_lhs => rw [hnd]
    rw [pfmOmega_eq_sum_oldBasisOmega_nonneg hn]
    have hzpow : (-1 : ℂ) ^ n = (-1 : ℂ) ^ n.natAbs := by
      conv_lhs => rw [hnd, zpow_natCast]
    rw [hzpow]
    congr 1; refine sum_congr rfl fun j _ ↦ ?_
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hnonneg h]
  · have hnd : n = -(n.natAbs : ℤ) := by omega
    conv_lhs => rw [hnd]
    rw [pfmOmega_eq_sum_oldBasisOmega_nonpos hn]
    have hzpow : (-1 : ℂ) ^ n = (-1 : ℂ) ^ n.natAbs := by
      conv_lhs => rw [hnd, zpow_neg, zpow_natCast]
      rw [← inv_pow]; norm_num
    rw [hzpow]
    congr 1; refine sum_congr rfl fun j _ ↦ ?_
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hneg)]

end
end Papers.arxiv_2312_12931
end
