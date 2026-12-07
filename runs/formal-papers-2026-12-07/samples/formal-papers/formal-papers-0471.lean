public section

noncomputable section

namespace Papers.arxiv_2607_05928

open MeasureTheory Metric Set Filter

open scoped ENNReal NNReal RealInnerProductSpace Topology

theorem dou_zhu_radial_concentration_negConjugate {n : ℕ} (hn : 1 ≤ n) {α p q' t : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq'0 : 0 < q') (hq'1 : q' < 1) (hα : (n : ℝ) < α)
    (hcri : IsReversedHerbstCritical n α p q') (ht0 : 0 < t) (htp : t < p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ε : ℝ) (h : EuclideanSpace ℝ (Fin n) → ℝ),
        0 < ε →
        (∀ x, 0 ≤ h x) →
        IsRadiallySymmetric h →
        MemLp h (ENNReal.ofReal p) volume →
        (∀ x, x ≠ 0 → h x ≤ ε * ‖x‖ ^ (-(n : ℝ) / p)) →
        ENNReal.ofReal (C * ε ^ (1 - p / t)) * realSignedLpNorm h p volume ^ (p / t) ≤
          signedLpNorm (realHerbstPotential n α q' h) (negConjugate q') volume :=
  dou_zhu_radial_concentration hn hp0 hp1 hq'0 hq'1 hα hcri (one_div_negConjugate_add q') ht0 htp

end Papers.arxiv_2607_05928
end
end
