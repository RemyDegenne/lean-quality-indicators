public section

noncomputable section

open MeasureTheory Metric Set TauCeti TauCeti.Probability

open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace PaperLib.MeasureTheory

section SanityChecks

theorem cubeFaceSphereMap_twoSphere_sanity :
    0 < (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).real
          (cubeFaceSphereMap (0 : Fin 3) (Or.inl rfl) '' cubeSet 2) ∧
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).real
          (cubeFaceSphereMap (0 : Fin 3) (Or.inl rfl) '' cubeSet 2) < 1 ∧
      uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
          (cubeFaceSphereMap (0 : Fin 3) (Or.inl rfl) '' {w : Fin 2 → ℝ | w 0 = 0}) = 0 ∧
      (1 / 4 : ℝ) ≤
        Metric.diam (Metric.openHemisphere (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hge := uniformSphereMeasure_real_cubeFaceSphereMap_ge (0 : Fin 3) (Or.inl rfl)
      (measurableSet_cubeSet 2) Subset.rfl
    have hpos : 0 < cubeFaceMeasureLowerConst 2 *
        (volume : Measure (Fin 2 → ℝ)).real (cubeSet 2) := by
      rw [volume_real_cubeSet]
      exact mul_pos (cubeFaceMeasureLowerConst_pos 2) (by norm_num)
    exact hpos.trans_le hge
  · have hfin : (volume : Measure (Fin 2 → ℝ)) (cubeSet 2) ≠ ⊤ := by
      rw [volume_cubeSet]; norm_num
    have hle := uniformSphereMeasure_real_cubeFaceSphereMap_le (0 : Fin 3) (Or.inl rfl)
      (measurableSet_cubeSet 2) hfin
    have hball : (volume : Measure (EuclideanSpace ℝ (Fin 3))).real (ball 0 1) =
        Real.pi * 4 / 3 := by
      rw [measureReal_def, EuclideanSpace.volume_ball_fin_three]
      simp [ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
    change (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).real
        (cubeFaceSphereMap (0 : Fin 3) (Or.inl rfl) '' cubeSet 2) ≤
      cubeFaceMeasureUpperConst 2 * (volume : Measure (Fin 2 → ℝ)).real (cubeSet 2) at hle
    rw [volume_real_cubeSet, cubeFaceMeasureUpperConst_def, hball] at hle
    have hlt : (1 / ((((2 : ℕ) : ℝ) + 1) * (Real.pi * 4 / 3))) * (2 : ℝ) ^ 2 < 1 := by
      have h2 : (1 / ((((2 : ℕ) : ℝ) + 1) * (Real.pi * 4 / 3))) * (2 : ℝ) ^ 2 =
          1 / Real.pi := by
        push_cast
        field_simp [Real.pi_pos.ne']
        ring
      rw [h2]
      exact (div_lt_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
    exact hle.trans_lt hlt
  · exact uniformSphereMeasure_cubeFaceSphereMap_coord_eq (by omega) (0 : Fin 3) (Or.inl rfl) 0 0
  · set e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
    have he₀ : e₀ ≠ 0 := by
      intro h
      have hval : ⟪EuclideanSpace.single (0 : Fin 3) (1 : ℝ), e₀⟫ = 0 := by simp [h]
      have hcalc : ⟪EuclideanSpace.single (0 : Fin 3) (1 : ℝ), e₀⟫ = 1 := by
        rw [EuclideanSpace.inner_single_left]
        simp [e₀]
      linarith
    have hmeas : (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).real
        (Metric.openHemisphere e₀) = 1 / 2 := by
      rw [measureReal_def, uniformSphereMeasure_openHemisphere
        (by rw [finrank_euclideanSpace_fin]; omega) he₀]
      norm_num
    have hdiam := diam_ge_of_uniformSphereMeasure_real_pos (d := 3) (by omega)
      (V := Metric.openHemisphere e₀) (by rw [hmeas]; norm_num)
    rw [hmeas] at hdiam
    have hval : (2 : ℝ) ^ (-((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) - 1)) *
        (1 / 2 : ℝ) ^ ((1 : ℝ) / (((3 : ℕ) : ℝ) - 1)) = 1 / 4 := by
      push_cast
      have h1 : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
      rw [h1, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
      norm_num
    rwa [hval] at hdiam

end SanityChecks
end PaperLib.MeasureTheory
end
end
