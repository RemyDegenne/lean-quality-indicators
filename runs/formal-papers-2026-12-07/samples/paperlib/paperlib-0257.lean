public section

noncomputable section

open Filter Function IsLocalRing Metric Module Set Submodule TauCeti ValuativeRel

open scoped IntermediateField NNReal

namespace PaperLib.PadicLattice

section FieldNormAndUniformizer

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {p : ℕ} [Fact p.Prime] [TauCeti.FinitePadicExtension K p]

theorem padicExtNorm_eq_norm_rpow (x : K) :
    padicExtNorm K p x =
      ‖Algebra.norm ℚ_[p] x‖ ^ (1 / (Module.finrank ℚ_[p] K : ℝ)) := by
  have hx : IsIntegral ℚ_[p] x := Algebra.IsIntegral.isIntegral x
  let pb := IntermediateField.adjoin.powerBasis hx
  have hgen : algebraMap ℚ_[p]⟮x⟯ K pb.gen = x := by
    rw [IntermediateField.adjoin.powerBasis_gen]
    rfl
  have hmin : minpoly ℚ_[p] pb.gen = minpoly ℚ_[p] x := by
    rw [← minpoly.algebraMap_eq (algebraMap ℚ_[p]⟮x⟯ K).injective pb.gen, hgen]
  have hnorm_x : ‖Algebra.norm ℚ_[p] x‖ =
      ‖(minpoly ℚ_[p] x).coeff 0‖ ^ Module.finrank ℚ_[p]⟮x⟯ K := by
    rw [Algebra.norm_eq_norm_adjoin ℚ_[p] x, ← IntermediateField.adjoin.powerBasis_gen hx,
      Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb, hmin, norm_pow, norm_mul, norm_pow,
      norm_neg, norm_one, one_pow, one_mul]
  have hspec : padicExtNorm K p x =
      ‖(minpoly ℚ_[p] x).coeff 0‖ ^ (1 / (minpoly ℚ_[p] x).natDegree : ℝ) := by
    let _ := TauCeti.normalizedNontriviallyNormedField ℚ_[p]
    have _ := TauCeti.normalizedNormedField_completeSpace ℚ_[p]
    have _ := TauCeti.normalizedNormedField_isUltrametricDist ℚ_[p]
    have h1 := spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow (K := ℚ_[p]) (L := K) x
    have h2 : @norm ℚ_[p] (TauCeti.normalizedNontriviallyNormedField ℚ_[p]).toNorm
        ((minpoly ℚ_[p] x).coeff 0) = ‖(minpoly ℚ_[p] x).coeff 0‖ := by
      rw [TauCeti.normalizedNormedField_norm_def]
      exact congrArg NNReal.toReal
        (Padic.normalizedAbsoluteValue_eq_nnnorm p ((minpoly ℚ_[p] x).coeff 0))
    rw [padicExtNorm_def, TauCeti.algebraicExtensionNormedField_norm_def, h1, h2]
  have hmul : (minpoly ℚ_[p] x).natDegree * Module.finrank ℚ_[p]⟮x⟯ K =
      Module.finrank ℚ_[p] K := by
    rw [← IntermediateField.adjoin.finrank hx, Module.finrank_mul_finrank]
  have hm_ne : (Module.finrank ℚ_[p]⟮x⟯ K : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have hd_ne : ((minpoly ℚ_[p] x).natDegree : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (minpoly.natDegree_pos hx).ne'
  rw [hspec, hnorm_x, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), ← hmul, Nat.cast_mul]
  congr 1
  field_simp

end FieldNormAndUniformizer
end PaperLib.PadicLattice
end
end
