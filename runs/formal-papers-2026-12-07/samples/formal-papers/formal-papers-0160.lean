public section

noncomputable section

open Finset Matrix MeasureTheory

open scoped BigOperators ENNReal InnerProductSpace MatrixOrder

namespace Papers.arxiv_2502_07558

attribute [local instance] instFintypeRealizationCell

section HutchinsonAndChebyshevRecurrence

theorem alg2_freeze_discrepancy_counterexample :
    let H : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
    let Z : Matrix (Fin 1) (Fin 1) ℝ := 1
    (alg2LiteralRun H Z 4).t1 = (alg2LiteralRun H Z 3).t1 ∧
    (alg2LiteralRun H Z 4).t2 = (alg2LiteralRun H Z 3).t2 ∧
    (alg2LiteralRun H Z 5).D 0 5 = -1 ∧ (alg2RepairedRun H Z 5).D 0 5 = 1 ∧
    kidSymmetrizedMoment H 0 5 = 1 ∧
    (alg2LiteralRun H Z 5).D 0 5 ≠ (alg2RepairedRun H Z 5).D 0 5 ∧
    alg2WeightedSum (fun _ ↦ 1) 5 (alg2LiteralRun H Z 5).D 0 = -3 / 2 ∧
    alg2WeightedSum (fun _ ↦ 1) 5 (alg2RepairedRun H Z 5).D 0 = 0 ∧
    alg2WeightedSum (fun _ ↦ 1) 5 (alg2LiteralRun H Z 5).D 0 ≠
      alg2WeightedSum (fun _ ↦ 1) 5 (alg2RepairedRun H Z 5).D 0 := by
  intro H Z
  have h4eq3 : alg2LiteralRun H Z 4 = alg2LiteralRun H Z 3 := by
    rw [alg2LiteralRun_add_three, alg2LiteralStep_of_even _ _ _ (by decide)]
  have h3_eq : alg2LiteralRun H Z 3 = let Tm := (2 : ℝ) • (H * (H * Z)) - Z
      ⟨H * Z, Tm, fun j k ↦ if k = 3 then rowMean (Matrix.hadamard Tm Z) j else 0⟩ := by
    rw [alg2LiteralRun_add_three, alg2LiteralRun_two, alg2LiteralStep_of_odd _ _ _ (by decide),
      alg2LiteralInit_def]
  have ht3_1 : (alg2LiteralRun H Z 3).t1 0 0 = 1 / 2 := by rw [h3_eq]; simp [H, Z]
  have ht3_2 : (alg2LiteralRun H Z 3).t2 0 0 = -1 / 2 := by
    rw [h3_eq]; simp [H, Z, Matrix.mul_apply]; norm_num
  have hlit3 : (alg2LiteralRun H Z 3).D 0 3 = -1 / 2 := by
    rw [h3_eq]; dsimp only
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), rowMean_hadamard_fin1_one]
    simp [H, Z, Matrix.mul_apply]; norm_num
  have h5eq : alg2LiteralRun H Z 5 = alg2LiteralStep H Z (alg2LiteralRun H Z 3) 5 := by
    rw [alg2LiteralRun_add_three, h4eq3]
  have hlit5 : (alg2LiteralRun H Z 5).D 0 5 = -1 := by
    rw [h5eq, alg2LiteralStep_of_odd _ _ _ (by decide)]; dsimp only
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), rowMean_hadamard_fin1_one,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, smul_eq_mul,
      ht3_1, ht3_2]; simp [H]; norm_num
  have hlit3' : (alg2LiteralRun H Z 5).D 0 3 = -1 / 2 := by
    rw [h5eq, alg2LiteralStep_of_odd _ _ _ (by decide)]; dsimp only
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)), hlit3]
  have hT1 : chebyshevMatMulSeq H Z 1 0 0 = 1 / 2 := by simp [chebyshevMatMulSeq, H, Z]
  have hT3 : chebyshevMatMulSeq H Z 3 0 0 = -1 := by
    simp [chebyshevMatMulSeq, H, Z, Matrix.mul_apply]
  have hT5 : chebyshevMatMulSeq H Z 5 0 0 = 1 / 2 := by
    simp [chebyshevMatMulSeq, H, Z, Matrix.mul_apply]; norm_num
  have hrep5 : (alg2RepairedRun H Z 5).D 0 5 = 1 := by
    rw [alg2RepairedRun_fin1_of_odd (by omega) le_rfl (by decide), hT5]; norm_num
  have hmom5 : kidSymmetrizedMoment H 0 5 = 1 := by
    rw [kidSymm_fin1_of_odd (posSemidef_fin1_of_nonneg (by simp [H])) (by decide), hT5]; norm_num
  have hws_lit : alg2WeightedSum (fun _ ↦ 1) 5 (alg2LiteralRun H Z 5).D 0 = -3 / 2 := by
    rw [alg2WeightedSum_apply, show Finset.Icc 1 5 = {1, 2, 3, 4, 5} from by decide]
    simp [alg2LiteralRun_col_one_eq_zero, alg2LiteralRun_even_eq H Z 5 0 (by decide : Even 2),
      alg2LiteralRun_even_eq H Z 5 0 (by decide : Even 4), hlit3', hlit5]; norm_num
  have hws_rep : alg2WeightedSum (fun _ ↦ 1) 5 (alg2RepairedRun H Z 5).D 0 = 0 := by
    rw [alg2WeightedSum_alg2RepairedRun_eq,
      show (Finset.Icc 1 5).filter Odd = {1, 3, 5} from by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      hutchinsonDiag_chebyshevT_fin1 H 1, hutchinsonDiag_chebyshevT_fin1 H 3,
      hutchinsonDiag_chebyshevT_fin1 H 5, hT1, hT3, hT5]; norm_num
  exact ⟨congrArg Alg2State.t1 h4eq3, congrArg Alg2State.t2 h4eq3, hlit5, hrep5, hmom5,
    by linarith, hws_lit, hws_rep, by linarith⟩

end HutchinsonAndChebyshevRecurrence
end Papers.arxiv_2502_07558
end
end
