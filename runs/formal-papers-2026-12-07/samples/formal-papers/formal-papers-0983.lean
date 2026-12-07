public section

open Filter MeasureTheory Topology

open scoped ComplexConjugate ENNReal InnerProductSpace

namespace Papers.arxiv_2603_07258

theorem polyBoundary_mul_mem_hardyTorusSubmodule {d : ℕ} (P : MvPolynomial (Fin d) ℂ)
    {g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))} (hg : g ∈ hardyTorusSubmodule d) :
    MeasureTheory.Lp.multiplicationOperator (contToLinfty (polyBoundary P)) g ∈
      hardyTorusSubmodule d := by
  let M := MeasureTheory.Lp.multiplicationOperator
    (E := ℂ) (μ := (volume : Measure (UnitAddTorus (Fin d)))) (contToLinfty (polyBoundary P))
  change M g ∈ hardyTorusSubmodule d
  have hclosed : IsClosed ((hardyTorusSubmodule d).comap M.toLinearMap :
      Set (Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))))) :=
    (isClosed_hardyTorusSubmodule d).preimage M.continuous
  let spanSub : Submodule ℂ (Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :=
    Submodule.span ℂ
      (Set.range fun α : Fin d →₀ ℕ ↦ mFourierLpVol (d := d) (finsuppToInt α))
  have hspan : spanSub ≤ (hardyTorusSubmodule d).comap M.toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨α, rfl⟩
    change M (mFourierLpVol (d := d) (finsuppToInt α)) ∈ hardyTorusSubmodule d
    have hPsum : polyBoundary P = ∑ m ∈ P.support,
        P.coeff m • UnitAddTorus.mFourier (d := Fin d) (finsuppToInt m) := by
      conv_lhs => rw [polyBoundary, P.as_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [MvPolynomial.toUnitAddTorus_monomial, finsuppToInt_eq_fun]
    have hMeq : M (mFourierLpVol (d := d) (finsuppToInt α)) =
        ∑ m ∈ P.support, P.coeff m • mFourierLpVol (d := d) (finsuppToInt (m + α)) := by
      apply MeasureTheory.Lp.ext
      have hae1 := MeasureTheory.Lp.multiplicationOperator_ae (contToLinfty (polyBoundary P))
        (mFourierLpVol (d := d) (finsuppToInt α))
      have hae2 := contToLinfty_ae (polyBoundary P)
      have hae3 := coeFn_mFourierLpVol (d := d) (finsuppToInt α)
      have hsum_ae : ((∑ m ∈ P.support, P.coeff m •
          mFourierLpVol (d := d) (finsuppToInt (m + α)) :
            Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume]
          fun θ ↦ ∑ m ∈ P.support, P.coeff m *
            UnitAddTorus.mFourier (d := Fin d) (finsuppToInt (m + α)) θ := by
        induction P.support using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          exact Lp.coeFn_zero _ _ _
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          filter_upwards
            [Lp.coeFn_add
              (P.coeff a • mFourierLpVol (d := d) (finsuppToInt (a + α)))
              (∑ m ∈ s, P.coeff m • mFourierLpVol (d := d) (finsuppToInt (m + α))),
            Lp.coeFn_smul (E := ℂ) (p := 2) (μ := (volume : Measure (UnitAddTorus (Fin d))))
              (P.coeff a) (mFourierLpVol (d := d) (finsuppToInt (a + α))),
            coeFn_mFourierLpVol (d := d) (finsuppToInt (a + α)), ih]
            with θ hadd hsmul hfa hih
          rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hfa, hih,
            Finset.sum_insert ha]
      filter_upwards [hae1, hae2, hae3, hsum_ae] with θ h1 h2 h3 h4
      rw [h1, smul_eq_mul, h2, h3, h4, hPsum]
      simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [finsuppToInt_add, UnitAddTorus.mFourier_add, mul_assoc]
    rw [hMeq, hardyTorusSubmodule_eq_topologicalClosure]
    exact Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ <|
      Submodule.le_topologicalClosure _ <| Submodule.subset_span ⟨m + α, rfl⟩
  have hg' : g ∈ spanSub.topologicalClosure := by
    simpa [spanSub, hardyTorusSubmodule_eq_topologicalClosure] using hg
  exact Submodule.topologicalClosure_minimal spanSub hspan hclosed hg'

end Papers.arxiv_2603_07258
end
