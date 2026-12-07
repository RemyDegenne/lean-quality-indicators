public section

noncomputable section

namespace Papers.arxiv_2602_10949

open MeasureTheory ProbabilityTheory Topology Set Filter

open scoped ENNReal NNReal Matrix MatrixGroups LinearAlgebra.Projectivization
  Papers.arxiv_2602_10949

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)

local notation "Mat[" d "]" => Matrix (Fin d) (Fin d) ℝ

local notation "GLMat[" d "]" => Matrix.GeneralLinearGroup (Fin d) ℝ

local notation "Orth[" d "]" => Matrix.orthogonalGroup (Fin d) ℝ

local notation "USphere[" d "]" => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

section SemigroupBridge

private local instance instTopologicalSpaceAdjoinOne {G : Type*} [TopologicalSpace G] :
    TopologicalSpace (AdjoinOne G) :=
  TopologicalSpace.induced adjoinOneToSum inferInstance

private local instance instMeasurableSpaceAdjoinOne {G : Type*} [TopologicalSpace G] :
    MeasurableSpace (AdjoinOne G) := borel (AdjoinOne G)

private local instance instBorelSpaceAdjoinOne {G : Type*} [TopologicalSpace G] :
    BorelSpace (AdjoinOne G) := ⟨rfl⟩

private local instance instMonoidAdjoinOne {G : Type*} [Semigroup G] : Monoid (AdjoinOne G) where
  mul | .one, b => b | a, .one => a | .of g₁, .of g₂ => .of (g₁ * g₂)
  one := .one
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  mul_assoc a b c := by
    cases a <;> cases b <;> cases c <;> try rfl
    exact congrArg AdjoinOne.of (mul_assoc _ _ _)

private local instance instMulActionAdjoinOne {G X : Type*} [Semigroup G] [SMul G X]
    [IsScalarTower G G X] : MulAction (AdjoinOne G) X where
  smul | .one, x => x | .of g, x => g • x
  one_smul _ := rfl
  mul_smul a b x := by
    cases a with
    | one => rfl
    | of g₁ => cases b with | one => rfl | of g₂ => exact smul_assoc g₁ g₂ x

private local instance instContinuousSMulAdjoinOne {G X : Type*} [Semigroup G] [TopologicalSpace G]
    [TopologicalSpace X] [SMul G X] [IsScalarTower G G X] [ContinuousSMul G X] :
    ContinuousSMul (AdjoinOne G) X where
  continuous_smul := continuous_adjoinOne_prod continuous_id continuous_smul

theorem CocycleGeneralResult {G X : Type*} [Semigroup G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [SMul G X] [IsScalarTower G G X] [ContinuousSMul G X]
    {μ : Measure G} [IsProbabilityMeasure μ]
    (hunique : HasUniqueActionStationaryProb μ X) {ν : Measure X} [IsProbabilityMeasure ν]
    (hν : IsActionStationary μ ν) {c : G → X → ℝ} (hc : IsAdditiveCocycle c)
    (hint : Integrable (cocycleSupNorm c) μ) :
    let lam := cocycleLyapunovExponent μ ν c
    (∀ x : X, ∀ᵐ ω ∂(Measure.infinitePi (fun _ : ℕ ↦ μ)),
      Tendsto (fun l : ℕ ↦ (1 / (l : ℝ)) * c (semigroupPrefixProd ω l) x) atTop (𝓝 lam)) ∧
      Tendsto (fun l : ℕ ↦ ⨆ x : X, ∫ ω,
        |(1 / (l : ℝ)) * c (semigroupPrefixProd ω l) x - lam|
        ∂(Measure.infinitePi (fun _ : ℕ ↦ μ))) atTop (𝓝 0) := by
  intro lam
  have _ : Nonempty X := nonempty_of_isProbabilityMeasure ν
  let μ' : Measure (AdjoinOne G) := μ.map AdjoinOne.of
  have hof_meas : Measurable (AdjoinOne.of : G → AdjoinOne G) := continuous_adjoinOne_of.measurable
  have _ : IsProbabilityMeasure μ' :=
    (Measure.isProbabilityMeasure_map_iff hof_meas.aemeasurable).2 inferInstance
  have hc' : IsAdditiveCocycle (extendCocycle c) := isAdditiveCocycle_extendCocycle hc
  have hunique' : HasUniqueActionStationaryProb μ' X :=
    (hasUniqueActionStationaryProb_adjoinOne_iff μ).mpr hunique
  have hν' : IsActionStationary μ' ν := by
    rw [isActionStationary_iff, actionConv_adjoinOne_map]; exact hν
  have hint' : Integrable (cocycleSupNorm (extendCocycle c)) μ' := (integrable_map_measure
    (continuous_cocycleSupNorm hc').measurable.aestronglyMeasurable hof_meas.aemeasurable).mpr hint
  have hlln := cocycle_lln_ae_and_iSup_L1 hunique' hν' hc' hint'
  have hlam : cocycleLyapunovExponent μ' ν (extendCocycle c) = lam := by
    simp only [lam, cocycleLyapunovExponent_def]
    exact integral_congr_ae (.of_forall fun x ↦ cocycleAverage_extendCocycle μ hc x)
  have hmp := measurePreserving_adjoinOnePi μ
  refine ⟨fun x ↦ ?_, ?_⟩
  · filter_upwards [hmp.quasiMeasurePreserving.ae (hlln.1 x)] with ω hω
    rw [← hlam]
    refine hω.congr' (eventually_ge_atTop 1 |>.mono fun l hl ↦ ?_)
    dsimp only; rw [one_div, prefixProd_adjoinOne_of ω hl]; rfl
  · rw [← hlam]
    refine hlln.2.congr' (eventually_ge_atTop 1 |>.mono fun l hl ↦ ?_)
    dsimp only; congr 1; funext x
    have hm_int : Measurable (fun ω' : ℕ → AdjoinOne G ↦
        |(l : ℝ)⁻¹ * extendCocycle c (prefixProd ω' l) x -
          cocycleLyapunovExponent μ' ν (extendCocycle c)|) :=
      ((measurable_const.mul (hc'.measurable_comp_prefixProd x l)).sub measurable_const).norm
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hm_int.aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only; rw [one_div, prefixProd_adjoinOne_of ω hl]; rfl

end SemigroupBridge
end Papers.arxiv_2602_10949
end
end
