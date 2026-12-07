public section

open Filter Set Real Complex SchwartzMap WithLp

open scoped Topology FourierTransform ENNReal InnerProductSpace

namespace MeasureTheory

section Witnesses

theorem mellinPlancherelPi_norm_sq_indicator_Ioc_one_fin_two :
    (2 * Real.pi)⁻¹ ^ 2 *
        (∫ t : Fin 2 → ℝ,
          ‖mellinPi
            (Set.indicator (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ioc (0 : ℝ) 1)
              (1 : (Fin 2 → ℝ) → ℂ))
            (fun i ↦ (1 : ℂ) + (t i : ℂ) * I)‖ ^ 2) =
      1 / 4 := by
  let B : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ ↦ Set.Ioc (0 : ℝ) 1
  let f : (Fin 2 → ℝ) → ℂ := Set.indicator B 1
  have hpl : (2 * Real.pi)⁻¹ ^ 2 *
        (∫ t : Fin 2 → ℝ, ‖mellinPi f (fun i ↦ (1 : ℂ) + (t i : ℂ) * I)‖ ^ 2) =
      ∫ x : Fin 2 → ℝ in mellinPosOrthant 2,
        (∏ i : Fin 2, x i ^ (2 * (1 : ℝ) - 1)) * ‖f x‖ ^ 2 := by
    simpa using mellinPlancherelPi_norm_sq (c := fun _ : Fin 2 ↦ 1) (f := f)
      (by simpa using mellinConvergentPi_indicator_Ioc_one_fin_two)
      memLp_two_mellinMeasurePi_indicator_Ioc_one_fin_two
  refine hpl.trans ?_
  have hBsub : B ⊆ mellinPosOrthant 2 := fun x hx ↦ mem_mellinPosOrthant.2 fun i ↦
    (hx i (Set.mem_univ i)).1
  have hBmeas : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have heq : Set.EqOn
      (fun x : Fin 2 → ℝ ↦ (∏ i : Fin 2, x i ^ (2 * (1 : ℝ) - 1)) * ‖f x‖ ^ 2)
      (Set.indicator B (fun x : Fin 2 → ℝ ↦ x 0 * x 1)) (mellinPosOrthant 2) := fun x _ ↦ by
    by_cases hx : x ∈ B <;> simp [f, B, hx, Fin.prod_univ_two]
    norm_num
  rw [setIntegral_congr_fun (measurableSet_mellinPosOrthant 2) heq,
    setIntegral_indicator hBmeas, Set.inter_eq_self_of_subset_right hBsub]
  have hprod : (∫ x : Fin 2 → ℝ in B, x 0 * x 1) =
      (∫ t : ℝ in Set.Ioc 0 1, t) * (∫ t : ℝ in Set.Ioc 0 1, t) := by
    rw [← integral_indicator hBmeas, ← integral_indicator measurableSet_Ioc]
    have hind : (B.indicator fun x : Fin 2 → ℝ ↦ x 0 * x 1) =
        fun x ↦ ∏ i : Fin 2, (Set.Ioc (0 : ℝ) 1).indicator id (x i) := by
      ext x
      by_cases hx : x ∈ B
      · have hx0 : x 0 ∈ Set.Ioc (0 : ℝ) 1 := hx 0 (Set.mem_univ 0)
        have hx1 : x 1 ∈ Set.Ioc (0 : ℝ) 1 := hx 1 (Set.mem_univ 1)
        simp [B, hx, hx0, hx1, Fin.prod_univ_two]
      · simp only [Set.indicator_of_notMem hx]
        obtain ⟨i, hi⟩ : ∃ i : Fin 2, x i ∉ Set.Ioc (0 : ℝ) 1 := by
          by_contra hnot; push Not at hnot; exact hx fun i _ ↦ hnot i
        rw [eq_comm]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)
    rw [hind, integral_fintype_prod_volume_eq_pow]
    simp only [Fintype.card_fin, pow_two]; rfl
  rw [hprod, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
  norm_num

end Witnesses
end MeasureTheory
end
