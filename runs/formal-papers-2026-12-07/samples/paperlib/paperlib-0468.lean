@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set

open scoped Real Topology

namespace SturmLiouville

theorem isCaratheodorySol_expSol {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ : ℂ) :
    IsCaratheodorySol q L ρ (expSol q ρ) := by
  rcases isCaratheodorySol_phiSol hL hq ρ with ⟨p', hp'_cont, hp_int, hp'_int⟩
  rcases isCaratheodorySol_sinSol hL hq ρ with ⟨s', hs'_cont, hs_int, hs'_int⟩
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hp_cont : ContinuousOn (phiSol q ρ) (Icc 0 L) := continuousOn_cauchySol hL hq ρ 1 0
  have hs_cont : ContinuousOn (sinSol q ρ) (Icc 0 L) := continuousOn_cauchySol hL hq ρ 0 1
  refine ⟨fun x ↦ p' x + I * ρ * s' x, hp'_cont.add (hs'_cont.const_mul _), ?_, ?_⟩
  · intro x hx
    have h1 : IntervalIntegrable p' volume 0 x :=
      (hp'_cont.mono (uIcc_subset_Icc h0L hx)).intervalIntegrable
    have h2 : IntervalIntegrable s' volume 0 x :=
      (hs'_cont.mono (uIcc_subset_Icc h0L hx)).intervalIntegrable
    dsimp [expSol]
    rw [hp_int x hx, hs_int x hx, intervalIntegral.integral_add h1 (h2.const_mul _),
      intervalIntegral.integral_const_mul]
    ring
  · intro x hx
    have h1 : IntervalIntegrable (fun t ↦ ((q t : ℂ) - ρ ^ 2) * phiSol q ρ t) volume 0 x :=
      ((intervalIntegrable_q_complex hq h0L hx).sub intervalIntegrable_const).mul_continuousOn
        (hp_cont.mono (uIcc_subset_Icc h0L hx))
    have h2 : IntervalIntegrable (fun t ↦ ((q t : ℂ) - ρ ^ 2) * sinSol q ρ t) volume 0 x :=
      ((intervalIntegrable_q_complex hq h0L hx).sub intervalIntegrable_const).mul_continuousOn
        (hs_cont.mono (uIcc_subset_Icc h0L hx))
    dsimp only
    rw [hp'_int x hx, hs'_int x hx, mul_add,
      add_add_add_comm (p' 0)
        (∫ t in (0 : ℝ)..x, ((q t : ℂ) - ρ ^ 2) * phiSol q ρ t) (I * ρ * s' 0),
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add h1 (h2.const_mul _)]
    have hcongr : (∫ t in (0 : ℝ)..x,
        (((q t : ℂ) - ρ ^ 2) * phiSol q ρ t + I * ρ * (((q t : ℂ) - ρ ^ 2) * sinSol q ρ t))) =
        ∫ t in (0 : ℝ)..x, ((q t : ℂ) - ρ ^ 2) * expSol q ρ t :=
      intervalIntegral.integral_congr fun t _ ↦ by dsimp [expSol]; ring
    rw [hcongr]

end SturmLiouville
end
end
