public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability

open scoped NNReal ENNReal Topology InnerProductSpace

namespace ProbabilityTheory

section MonotonicityAndRegularity

theorem monotoneContinuationCoeff_mono {Ω ι n : Type*} [Fintype ι] [Fintype n]
    {T : ℝ≥0} {s β₂ α : ℝ} (hs : s = 1 ∨ s = -1) (_hβ₂ : 0 < β₂) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {b : ℝ≥0 → Ω → WithLp 2 (EuclideanSpace ℝ n ×
      WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))) → EuclideanSpace ℝ n}
    {σ : ℝ≥0 → Ω → WithLp 2 (EuclideanSpace ℝ n ×
      WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))) → EuclideanSpace ℝ (n × ι)}
    {f : ℝ≥0 → Ω → WithLp 2 (EuclideanSpace ℝ n ×
      WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))) → EuclideanSpace ℝ n}
    {g : Ω → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hA_mono : ∀ t ≤ T, ∀ ω : Ω, ∀ w w' : WithLp 2 (EuclideanSpace ℝ n ×
        WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))),
      β₂ * ‖w - w'‖ ^ 2 ≤ s * ⟪WithLp.toLp 2 (-f t ω w, WithLp.toLp 2 (b t ω w, σ t ω w)) -
        WithLp.toLp 2 (-f t ω w', WithLp.toLp 2 (b t ω w', σ t ω w')), w - w'⟫_ℝ)
    (hg_mono : ∀ ω : Ω, ∀ x x' : EuclideanSpace ℝ n,
      β₂ * ‖x - x'‖ ^ 2 ≤ -s * ⟪g ω x - g ω x', x - x'⟫_ℝ) :
    (∀ t ≤ T, ∀ ω : Ω, ∀ w w' : WithLp 2 (EuclideanSpace ℝ n ×
        WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))),
      min 1 β₂ * ‖w - w'‖ ^ 2 ≤
        s * ⟪WithLp.toLp 2 (
            -((1 - α) • (-(s • (WithLp.ofLp w).1)) + α • f t ω w),
            WithLp.toLp 2 (
              (1 - α) • (s • (WithLp.ofLp (WithLp.ofLp w).2).1) + α • b t ω w,
              (1 - α) • (s • (WithLp.ofLp (WithLp.ofLp w).2).2) + α • σ t ω w)) -
          WithLp.toLp 2 (
            -((1 - α) • (-(s • (WithLp.ofLp w').1)) + α • f t ω w'),
            WithLp.toLp 2 (
              (1 - α) • (s • (WithLp.ofLp (WithLp.ofLp w').2).1) + α • b t ω w',
              (1 - α) • (s • (WithLp.ofLp (WithLp.ofLp w').2).2) + α • σ t ω w')),
          w - w'⟫_ℝ) ∧
    (∀ ω : Ω, ∀ x x' : EuclideanSpace ℝ n,
      min 1 β₂ * ‖x - x'‖ ^ 2 ≤
        -s * ⟪((1 - α) • (-(s • x)) + α • g ω x) -
          ((1 - α) • (-(s • x')) + α • g ω x'), x - x'⟫_ℝ) := by
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  constructor
  · intro t ht ω w w'
    have hA_eq (u : PhaseVec n ι) :
        mkPhaseVec (-fCont s α f t ω u) (bCont s α b t ω u) (σCont s α σ t ω u) =
          (1 - α) • (s • u) + α • mkPhaseVec (-f t ω u) (b t ω u) (σ t ω u) := by
      refine WithLp.ofLp_injective 2 (Prod.ext ?_ (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)))
      · ext i
        simp only [fCont, WithLp.ofLp_add, WithLp.ofLp_smul, Prod.fst_add, Prod.smul_fst,
          PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      · ext i
        simp only [bCont, WithLp.ofLp_add, WithLp.ofLp_smul, Prod.snd_add, Prod.smul_snd,
          Prod.fst_add, Prod.smul_fst, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      · ext q
        simp only [σCont, WithLp.ofLp_add, WithLp.ofLp_smul, Prod.snd_add, Prod.smul_snd,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    change min 1 β₂ * ‖w - w'‖ ^ 2 ≤
      s * ⟪mkPhaseVec (-fCont s α f t ω w) (bCont s α b t ω w) (σCont s α σ t ω w) -
        mkPhaseVec (-fCont s α f t ω w') (bCont s α b t ω w') (σCont s α σ t ω w'),
        w - w'⟫_ℝ
    rw [hA_eq w, hA_eq w',
      show ((1 - α) • (s • w) + α • mkPhaseVec (-f t ω w) (b t ω w) (σ t ω w)) -
        ((1 - α) • (s • w') + α • mkPhaseVec (-f t ω w') (b t ω w') (σ t ω w')) =
        (1 - α) • (s • (w - w')) + α • (mkPhaseVec (-f t ω w) (b t ω w) (σ t ω w) -
          mkPhaseVec (-f t ω w') (b t ω w') (σ t ω w')) by
        simp only [smul_sub]; abel,
      inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, mul_add]
    have hlin : s * ((1 - α) * (s * ‖w - w'‖ ^ 2)) = (1 - α) * ‖w - w'‖ ^ 2 := by
      calc s * ((1 - α) * (s * ‖w - w'‖ ^ 2)) = (1 - α) * ((s * s) * ‖w - w'‖ ^ 2) := by ring
        _ = (1 - α) * ‖w - w'‖ ^ 2 := by rw [hs2, one_mul]
    rw [hlin, mul_left_comm s α]
    have h1 : (1 - α) * min 1 β₂ * ‖w - w'‖ ^ 2 ≤ (1 - α) * ‖w - w'‖ ^ 2 := by
      calc (1 - α) * min 1 β₂ * ‖w - w'‖ ^ 2
          = ((1 - α) * ‖w - w'‖ ^ 2) * min 1 β₂ := by ring
        _ ≤ ((1 - α) * ‖w - w'‖ ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
        _ = (1 - α) * ‖w - w'‖ ^ 2 := mul_one _
    have h2 : α * min 1 β₂ * ‖w - w'‖ ^ 2 ≤
        α * (s * ⟪mkPhaseVec (-f t ω w) (b t ω w) (σ t ω w) -
          mkPhaseVec (-f t ω w') (b t ω w') (σ t ω w'), w - w'⟫_ℝ) := by
      have hm := hA_mono t ht ω w w'
      have hb : min 1 β₂ * ‖w - w'‖ ^ 2 ≤ β₂ * ‖w - w'‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hb.trans hm) hα0
    linarith
  · intro ω x x'
    have hdiff : gCont s α g ω x - gCont s α g ω x' =
        (1 - α) • (-(s • (x - x'))) + α • (g ω x - g ω x') := by
      simp only [gCont, smul_sub, smul_neg]; abel
    change min 1 β₂ * ‖x - x'‖ ^ 2 ≤ -s * ⟪gCont s α g ω x - gCont s α g ω x', x - x'⟫_ℝ
    rw [hdiff, inner_add_left, real_inner_smul_left, inner_neg_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, mul_add]
    have hlin : -s * ((1 - α) * -(s * ‖x - x'‖ ^ 2)) = (1 - α) * ‖x - x'‖ ^ 2 := by
      calc -s * ((1 - α) * -(s * ‖x - x'‖ ^ 2)) = (1 - α) * ((s * s) * ‖x - x'‖ ^ 2) := by ring
        _ = (1 - α) * ‖x - x'‖ ^ 2 := by rw [hs2, one_mul]
    rw [hlin, mul_left_comm (-s) α]
    have h1 : (1 - α) * min 1 β₂ * ‖x - x'‖ ^ 2 ≤ (1 - α) * ‖x - x'‖ ^ 2 := by
      calc (1 - α) * min 1 β₂ * ‖x - x'‖ ^ 2
          = ((1 - α) * ‖x - x'‖ ^ 2) * min 1 β₂ := by ring
        _ ≤ ((1 - α) * ‖x - x'‖ ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
        _ = (1 - α) * ‖x - x'‖ ^ 2 := mul_one _
    have h2 : α * min 1 β₂ * ‖x - x'‖ ^ 2 ≤ α * (-s * ⟪g ω x - g ω x', x - x'⟫_ℝ) := by
      have hm := hg_mono ω x x'
      have hb : min 1 β₂ * ‖x - x'‖ ^ 2 ≤ β₂ * ‖x - x'‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hb.trans hm) hα0
    linarith

end MonotonicityAndRegularity
end ProbabilityTheory
end
end
