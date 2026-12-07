public section

open Filter Metric Set Topology

open scoped ContDiff BigOperators

namespace Papers.arxiv_2307_00596

section ConstantRatioAndMorse

theorem iteratedDeriv_three_mljRealReducedPotential_one {p q : ℝ} (hq : q < p) :
    iteratedDeriv 3 (mljRealReducedPotential p q) 1 = -p * q * (p + q + 3) := by
  rw [iteratedDeriv_mljRealReducedPotential_one p q 3, descPochhammer_three_neg,
    descPochhammer_three_neg]
  field_simp [(sub_pos.mpr hq).ne']; ring

end ConstantRatioAndMorse
end Papers.arxiv_2307_00596
end
