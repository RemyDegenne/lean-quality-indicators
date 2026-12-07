module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Nualart, Bhargobjyoti Saikia, "Error
   Distribution Of The Euler Approximation Scheme For Stochastic Volterra Integral Equations",
   arXiv:2203.02460, https://arxiv.org/abs/2203.02460. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02460.CovariationConvergence
public import Papers.arxiv_2203_02460.CrossCovariation
public import Papers.arxiv_2203_02460.FirstTermLimit
public import Papers.arxiv_2203_02460.ModifiedError
public import Papers.arxiv_2203_02460.ErrorEquation
public import Papers.arxiv_2203_02460.Defs
public import Papers.arxiv_2203_02460.VolterraSolution
public import Papers.arxiv_2203_02460.EulerScheme
public import PaperLib.Probability.StochasticCalculus.StableMartingaleTransfer
public import PaperLib.Probability.CentralLimitTheorem.StableConvergence
public import PaperLib.Probability.CentralLimitTheorem.StableSlutsky
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import PaperLib.Probability.FiltrationEnlargement.ProductBrownian
public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace

import Papers.arxiv_2203_02460.ModifiedErrorBounds
import Papers.arxiv_2203_02460.VolterraSVE
import Papers.arxiv_2203_02460.VolterraKernel
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx
import PaperLib.Probability.CentralLimitTheorem.CharFunApproximation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Forcing Term Convergence (`Proposition prop1`) and Theorem `mainthm` Part (i)

This module proves the repaired version of Proposition 4.4 (using `kappa2True`) for the
forcing-plus-remainder vector `tildeA1 + tildeC`, together with a counterexample to the literal
paper statement using `kappa2Paper`, and proves the repaired Part (i) of Theorem 2.1 for
`termA` on `t_i ∈ (0, T]`, together with a counterexample at `t = 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2203_02460

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

section Helpers

private lemma filtration_natural_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hW_sm : ∀ t, StronglyMeasurable (W t)) :
    Filtration.natural W hW_sm ≤ ℱ := by
  intro t
  refine iSup₂_le fun s hst ↦ ?_
  exact le_trans (hW.adapted s).comap_le (ℱ.mono hst)

private lemma isVolterraSolution_mono_filtration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ₁ ℱ₂ : Filtration ℝ≥0 mΩ} (hle : ℱ₁ ≤ ℱ₂) {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW₁ : TauCeti.Probability.IsFilteredPreBrownianReal ℱ₁ W P)
    (hW₂ : TauCeti.Probability.IsFilteredPreBrownianReal ℱ₂ W P)
    (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) {T : ℝ≥0} {X₀ : ℝ}
    {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsVolterraSolution ℱ₁ P hW₁ α T X₀ σ X) :
    IsVolterraSolution ℱ₂ P hW₂ α T X₀ σ X := by
  rw [isVolterraSolution_def] at hX ⊢
  refine ⟨hX.stronglyPredictable.mono (predictable_mono hle),
    hX.memLp_two, hX.eLpNorm_two_bdd, fun t ht ↦ ?_⟩
  obtain ⟨M, hM⟩ := hX.eLpNorm_two_bdd
  have hBI : TauCeti.BrownianIntegrable ℱ₁ P
      (fun s ω ↦ volterraKernel α (t : ℝ) (s : ℝ) * σ (X s ω)) := by
    refine brownianIntegrable_kernel_mul_const (measurable_volterraKernel α (t : ℝ))
      (fun s hs ↦ by simp [volterraKernel_def, hs.not_gt])
      (isStronglyPredictable_comp_of_continuous hσ.continuous hX.stronglyPredictable)
      le_rfl (fun s hs ↦ ?_) (M := |σ 0| + (L : ℝ) * M) (fun s hs ↦ ?_)
      (intervalIntegrable_volterraKernel_sq hα_lo t.coe_nonneg)
    · have hsT : s ≤ T := hs.2.trans ht
      have hlip : ∀ ω, |σ (X s ω)| ≤ |σ 0| + (L : ℝ) * |X s ω| := fun ω ↦ by
        have h1 := hσ.dist_le_mul (X s ω) 0
        rw [Real.dist_eq, Real.dist_eq, sub_zero] at h1
        have := abs_sub_abs_le_abs_sub (σ (X s ω)) (σ 0)
        linarith
      have hsm : AEStronglyMeasurable (fun ω ↦ σ (X s ω)) P :=
        (hσ.continuous.measurable.comp_aemeasurable
          (hX.memLp_two s hsT).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
      have hbd : MemLp (fun ω ↦ |σ 0| + (L : ℝ) * |X s ω|) 2 P :=
        (memLp_const (|σ 0|)).add (((hX.memLp_two s hsT).abs).const_mul (L : ℝ))
      exact hbd.mono' hsm (ae_of_all P fun ω ↦ by simpa using hlip ω)
    · have hsT : s ≤ T := hs.2.trans ht
      have hX_s := hX.memLp_two s hsT
      have hsm : AEStronglyMeasurable (fun ω ↦ σ (X s ω)) P :=
        (hσ.continuous.measurable.comp_aemeasurable
          hX_s.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
      have h1 : eLpNorm (fun ω ↦ σ (X s ω)) 2 P ≤
          eLpNorm (fun _ : Ω ↦ |σ 0|) 2 P + eLpNorm (fun ω ↦ (L : ℝ) * |X s ω|) 2 P := by
        calc eLpNorm (fun ω ↦ σ (X s ω)) 2 P
            ≤ eLpNorm (fun ω ↦ |σ 0| + (L : ℝ) * |X s ω|) 2 P := by
              refine eLpNorm_mono_real hsm fun ω ↦ ?_
              have h1 := hσ.dist_le_mul (X s ω) 0
              rw [Real.dist_eq, Real.dist_eq, sub_zero] at h1
              have := abs_sub_abs_le_abs_sub (σ (X s ω)) (σ 0)
              rw [Real.norm_eq_abs]
              linarith
          _ ≤ eLpNorm (fun _ : Ω ↦ |σ 0|) 2 P + eLpNorm (fun ω ↦ (L : ℝ) * |X s ω|) 2 P :=
              eLpNorm_add_le one_le_two
      have hc2 : eLpNorm (fun _ : Ω ↦ |σ 0|) 2 P = ENNReal.ofReal |σ 0| := by
        rw [eLpNorm_const (|σ 0|) (by norm_num) (IsProbabilityMeasure.ne_zero P)]
        simp [Real.eNorm_eq_ofReal_abs, abs_abs]
      have hl2 : eLpNorm (fun ω ↦ (L : ℝ) * |X s ω|) 2 P ≤
          ENNReal.ofReal (L : ℝ) * eLpNorm (X s) 2 P := by
        have h_eq : (fun ω ↦ (L : ℝ) * |X s ω|) = (L : ℝ) • (fun ω ↦ |X s ω|) := rfl
        rw [h_eq, eLpNorm_const_smul, Real.eNorm_eq_ofReal L.coe_nonneg]
        refine mul_le_mul_of_nonneg_left ?_ bot_le
        exact eLpNorm_mono hX_s.abs.aestronglyMeasurable fun ω ↦ by
          simp [Real.norm_eq_abs, abs_abs]
      have h1' : eLpNorm (fun ω ↦ σ (X s ω)) 2 P ≤
          ENNReal.ofReal |σ 0| + ENNReal.ofReal (L : ℝ) * eLpNorm (X s) 2 P :=
        h1.trans (by rw [hc2]; exact add_le_add_right hl2 _)
      have htop : (ENNReal.ofReal |σ 0| + ENNReal.ofReal (L : ℝ) * eLpNorm (X s) 2 P) ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top hX_s.eLpNorm_ne_top⟩
      calc (eLpNorm (fun ω ↦ σ (X s ω)) 2 P).toReal
          ≤ (ENNReal.ofReal |σ 0| + ENNReal.ofReal (L : ℝ) * eLpNorm (X s) 2 P).toReal :=
            ENNReal.toReal_mono htop h1'
        _ = |σ 0| + (L : ℝ) * (eLpNorm (X s) 2 P).toReal := by
            rw [ENNReal.toReal_add ENNReal.ofReal_ne_top
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hX_s.eLpNorm_ne_top),
              ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul,
              ENNReal.toReal_ofReal L.coe_nonneg]
        _ ≤ |σ 0| + (L : ℝ) * M :=
            add_le_add_right (mul_le_mul_of_nonneg_left (hM s hsT) L.coe_nonneg) _
  have heq := hW₁.itoIntegral_mono_filtration_indist hW₂ hle hc hBI
  exact (hX.eq_ae t ht).trans (heq.mono fun ω hω ↦ by simp only [(hω t).symm])

private lemma stronglyMeasurable_trunc_prod {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} (T : ℝ≥0) {Z : ℝ≥0 → Ω → ℝ}
    (hZ : IsStronglyPredictable 𝒢 Z) :
    StronglyMeasurable[((inferInstance : MeasurableSpace ℝ≥0).prod (𝒢 T))]
      (fun q : ℝ≥0 × Ω ↦ if q.1 ≤ T then Z q.1 q.2 else 0) := by
  let mProd : MeasurableSpace (ℝ≥0 × Ω) := (inferInstance : MeasurableSpace ℝ≥0).prod (𝒢 T)
  have hmZ : Measurable[𝒢.predictable] (Function.uncurry Z) := hZ.measurable
  let φ : ℝ≥0 × Ω → ℝ≥0 × Ω := fun q ↦ if q.1 ≤ T then q else (0, q.2)
  have hφ : @Measurable (ℝ≥0 × Ω) (ℝ≥0 × Ω) mProd 𝒢.predictable φ := by
    rw [Filtration.predictable_eq_generateFrom_elementarySets]
    refine @measurable_generateFrom (ℝ≥0 × Ω) (ℝ≥0 × Ω) mProd _ _ fun u hu ↦ ?_
    rw [Filtration.mem_elementarySets_iff] at hu
    rcases hu with ⟨A, hA, rfl⟩ | ⟨a, b, A, hA, rfl⟩
    · have hA_T : MeasurableSet[𝒢 T] A := 𝒢.mono (bot_le : (0 : ℝ≥0) ≤ T) A hA
      have hset : φ ⁻¹' (({(0 : ℝ≥0)} : Set ℝ≥0) ×ˢ A) =
          (({(0 : ℝ≥0)} ∪ Set.Ioi T) : Set ℝ≥0) ×ˢ A := by
        ext ⟨s, ω⟩
        simp only [φ, Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, Set.mem_union,
          Set.mem_Ioi]
        by_cases hs : s ≤ T
        · simp [hs, hs.not_gt]
        · have hs' : T < s := lt_of_not_ge hs
          simp [hs, hs']
      rw [show (⊥ : ℝ≥0) = 0 from rfl, hset]
      exact @MeasurableSet.prod ℝ≥0 Ω _ (𝒢 T) _ _
        ((measurableSet_singleton (0 : ℝ≥0)).union measurableSet_Ioi) hA_T
    · by_cases ha : a < T
      · have hA_T : MeasurableSet[𝒢 T] A := 𝒢.mono ha.le A hA
        have hset : φ ⁻¹' (Set.Ioc a b ×ˢ A) = (Set.Ioc a b ∩ Set.Iic T) ×ˢ A := by
          ext ⟨s, ω⟩
          simp only [φ, Set.mem_preimage, Set.mem_prod, Set.mem_inter_iff, Set.mem_Ioc,
            Set.mem_Iic]
          by_cases hs : s ≤ T
          · simp [hs]
          · simp [hs]
        rw [hset]
        exact @MeasurableSet.prod ℝ≥0 Ω _ (𝒢 T) _ _
          (measurableSet_Ioc.inter measurableSet_Iic) hA_T
      · have hTa : T ≤ a := not_lt.mp ha
        have hset : φ ⁻¹' (Set.Ioc a b ×ˢ A) = ∅ := by
          ext ⟨s, ω⟩
          simp only [φ, Set.mem_preimage, Set.mem_prod, Set.mem_Ioc, Set.mem_empty_iff_false,
            iff_false, not_and]
          intro hs _
          by_cases hT : s ≤ T
          · simp only [hT, ↓reduceIte] at hs
            exact not_le.mpr hs.1 (le_trans hT hTa)
          · simp only [hT, ↓reduceIte] at hs
            exact not_le.mpr hs.1 (bot_le : (0 : ℝ≥0) ≤ a)
        rw [hset]
        exact @MeasurableSet.empty _ mProd
  have h1 : @Measurable (ℝ≥0 × Ω) ℝ mProd _ (fun q : ℝ≥0 × Ω ↦ Z (φ q).1 (φ q).2) :=
    hmZ.comp hφ
  have h_le : @MeasurableSet (ℝ≥0 × Ω) mProd {q : ℝ≥0 × Ω | q.1 ≤ T} :=
    (@measurable_fst ℝ≥0 Ω _ (𝒢 T)) measurableSet_Iic
  have h2 : @Measurable (ℝ≥0 × Ω) ℝ mProd _
      (fun q : ℝ≥0 × Ω ↦ if q.1 ≤ T then Z (φ q).1 (φ q).2 else 0) :=
    Measurable.ite (m := mProd) h_le h1 (@measurable_const ℝ (ℝ≥0 × Ω) _ mProd 0)
  have h_eq : (fun q : ℝ≥0 × Ω ↦ if q.1 ≤ T then Z (φ q).1 (φ q).2 else 0) =
      (fun q : ℝ≥0 × Ω ↦ if q.1 ≤ T then Z q.1 q.2 else 0) := by
    ext q
    by_cases hq : q.1 ≤ T
    · simp [φ, hq]
    · simp [hq]
  rw [← h_eq]
  exact h2.stronglyMeasurable

private lemma measurable_prod_le_predictable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℋ : Filtration ℝ≥0 mΩ} {mG : MeasurableSpace Ω} (hmG : mG ≤ ℋ 0) :
    (inferInstance : MeasurableSpace ℝ≥0).prod mG ≤ ℋ.predictable := by
  refine sup_le ?_ ?_
  · exact @Measurable.comap_le (ℝ≥0 × Ω) ℝ≥0 ℋ.predictable _ Prod.fst
      (Filtration.measurable_fst_predictable ℋ)
  · rw [MeasurableSpace.comap_le_iff_le_map]
    intro A hA
    have hA0 : MeasurableSet[ℋ 0] A := hmG A hA
    have h_pre : (Prod.snd : ℝ≥0 × Ω → Ω) ⁻¹' A = (Set.univ : Set ℝ≥0) ×ˢ A := by
      ext ⟨s, ω⟩; simp
    have h_eq : ((Set.univ : Set ℝ≥0) ×ˢ A) =
        ({(0 : ℝ≥0)} ×ˢ A) ∪ ⋃ n : ℕ, (Set.Ioc (0 : ℝ≥0) (n : ℝ≥0) ×ˢ A) := by
      ext ⟨s, ω⟩
      simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_union, Set.mem_singleton_iff,
        Set.mem_iUnion, Set.mem_Ioc]
      constructor
      · intro hω
        rcases eq_or_ne s 0 with rfl | hs0
        · exact Or.inl ⟨rfl, hω⟩
        · obtain ⟨n, hn⟩ := exists_nat_ge (s : ℝ)
          refine Or.inr ⟨n, ⟨pos_iff_ne_zero.mpr hs0, ?_⟩, hω⟩
          exact_mod_cast hn
      · rintro (⟨_, hω⟩ | ⟨n, _, hω⟩) <;> exact hω
    have hset0 : MeasurableSet[ℋ.predictable] (({(0 : ℝ≥0)} : Set ℝ≥0) ×ˢ A) := by
      rw [Filtration.predictable_eq_generateFrom_elementarySets]
      exact @MeasurableSpace.measurableSet_generateFrom (ℝ≥0 × Ω) (Filtration.elementarySets ℋ) _
        (by rw [Filtration.mem_elementarySets_iff]; exact Or.inl ⟨A, hA0, rfl⟩)
    have hset_n : ∀ n : ℕ, MeasurableSet[ℋ.predictable] (Set.Ioc (0 : ℝ≥0) (n : ℝ≥0) ×ˢ A) :=
      fun n ↦ by
        rw [Filtration.predictable_eq_generateFrom_elementarySets]
        exact @MeasurableSpace.measurableSet_generateFrom (ℝ≥0 × Ω) (Filtration.elementarySets ℋ) _
          (by rw [Filtration.mem_elementarySets_iff]; exact Or.inr ⟨0, (n : ℝ≥0), A, hA0, rfl⟩)
    change MeasurableSet[ℋ.predictable] (Prod.snd ⁻¹' A)
    rw [h_pre, h_eq]
    exact @MeasurableSet.union _ ℋ.predictable _ _ hset0
      (@MeasurableSet.iUnion (ℝ≥0 × Ω) ℕ ℋ.predictable _ _ hset_n)

private def prop1Integrand {Ω : Type*} (α : ℝ) (t : ℝ≥0) (σ' σ : ℝ → ℝ)
    (Z : ℝ≥0 → Ω → ℝ) (s : ℝ) (ω : Ω) : ℝ :=
  volterraKernel α (t : ℝ) s * (σ' (Z s.toNNReal ω) * σ (Z s.toNNReal ω))

private lemma prop1Integrand_eq_trunc {Ω : Type*} (α : ℝ) {t T : ℝ≥0} (ht : t ≤ T)
    (σ' σ : ℝ → ℝ) (Z : ℝ≥0 → Ω → ℝ) (s : ℝ) (ω : Ω) :
    prop1Integrand α t σ' σ Z s ω =
      volterraKernel α (t : ℝ) s *
        (σ' (if s.toNNReal ≤ T then Z s.toNNReal ω else 0) *
          σ (if s.toNNReal ≤ T then Z s.toNNReal ω else 0)) := by
  by_cases hst : s < (t : ℝ)
  · have hsT : s.toNNReal ≤ T :=
      le_trans (Real.toNNReal_le_iff_le_coe.mpr hst.le) ht
    simp [prop1Integrand, hsT]
  · have hle : (t : ℝ) ≤ s := not_lt.mp hst
    simp [prop1Integrand, volterraKernel_def, hle.not_gt]

private lemma stronglyMeasurable_prop1Integrand {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} (T : ℝ≥0) (α : ℝ) {t : ℝ≥0} (ht : t ≤ T)
    {σ' σ : ℝ → ℝ} (hσ' : Measurable σ') (hσ : Measurable σ)
    {Z : ℝ≥0 → Ω → ℝ} (hZ : IsStronglyPredictable 𝒢 Z) :
    StronglyMeasurable[((inferInstance : MeasurableSpace ℝ).prod (𝒢 T))]
      (Function.uncurry (prop1Integrand α t σ' σ Z)) := by
  let mRΩ : MeasurableSpace (ℝ × Ω) := (inferInstance : MeasurableSpace ℝ).prod (𝒢 T)
  let mNΩ : MeasurableSpace (ℝ≥0 × Ω) := (inferInstance : MeasurableSpace ℝ≥0).prod (𝒢 T)
  have hm_trunc : @Measurable (ℝ≥0 × Ω) ℝ mNΩ _
      (fun q : ℝ≥0 × Ω ↦ if q.1 ≤ T then Z q.1 q.2 else 0) :=
    (stronglyMeasurable_trunc_prod T hZ).measurable
  have hmap : @Measurable (ℝ × Ω) (ℝ≥0 × Ω) mRΩ mNΩ (fun q : ℝ × Ω ↦ (q.1.toNNReal, q.2)) :=
    @Measurable.prodMk (ℝ × Ω) mRΩ ℝ≥0 Ω _ (𝒢 T) _ _
      (continuous_real_toNNReal.measurable.comp (@measurable_fst ℝ Ω _ (𝒢 T)))
      (@measurable_snd ℝ Ω _ (𝒢 T))
  have hmZ : @Measurable (ℝ × Ω) ℝ mRΩ _
      (fun q : ℝ × Ω ↦ if q.1.toNNReal ≤ T then Z q.1.toNNReal q.2 else 0) :=
    hm_trunc.comp hmap
  have hmK : @Measurable (ℝ × Ω) ℝ mRΩ _ (fun q : ℝ × Ω ↦ volterraKernel α (t : ℝ) q.1) :=
    (measurable_volterraKernel α (t : ℝ)).comp (@measurable_fst ℝ Ω _ (𝒢 T))
  have hprod : @Measurable (ℝ × Ω) ℝ mRΩ _
      (fun q : ℝ × Ω ↦ prop1Integrand α t σ' σ Z q.1 q.2) := by
    have h_eq : (fun q : ℝ × Ω ↦ prop1Integrand α t σ' σ Z q.1 q.2) =
        (fun q : ℝ × Ω ↦ volterraKernel α (t : ℝ) q.1 *
          (σ' (if q.1.toNNReal ≤ T then Z q.1.toNNReal q.2 else 0) *
            σ (if q.1.toNNReal ≤ T then Z q.1.toNNReal q.2 else 0))) := by
      ext ⟨s, ω⟩
      exact prop1Integrand_eq_trunc α ht σ' σ Z s ω
    rw [h_eq]
    exact hmK.mul ((hσ'.comp hmZ).mul (hσ.comp hmZ))
  exact hprod.stronglyMeasurable

private def prop1RawCov {Ω ι : Type*} (α : ℝ) (ts : ι → ℝ≥0) (σ' σ : ℝ → ℝ)
    (Z : ℝ≥0 → Ω → ℝ) (ω : Ω) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    kappa2TrueSq α *
      ∫ s in (0 : ℝ)..(min (ts i : ℝ) (ts j : ℝ)),
        ((ts i : ℝ) - s) ^ α * ((ts j : ℝ) - s) ^ α *
          (σ' (Z s.toNNReal ω) * σ (Z s.toNNReal ω)) ^ 2

private def prop1RegCov {Ω ι : Type*} (T : ℝ≥0) (α : ℝ) (ts : ι → ℝ≥0) (σ' σ : ℝ → ℝ)
    (Z : ℝ≥0 → Ω → ℝ) (ω : Ω) : Matrix ι ι ℝ := by
  classical
  exact if ∀ i : ι, IntegrableOn (fun s ↦ prop1Integrand α (ts i) σ' σ Z s ω ^ 2)
      (Set.Icc 0 (T : ℝ)) volume then
    prop1RawCov α ts σ' σ Z ω
  else 0

private lemma prop1Integrand_mul_eq_Ioo {Ω : Type*} (α : ℝ) {t₁ t₂ : ℝ≥0}
    (σ' σ : ℝ → ℝ) (Z : ℝ≥0 → Ω → ℝ) (s : ℝ) (ω : Ω)
    (hs : s ∈ Set.Ioo (0 : ℝ) (min (t₁ : ℝ) (t₂ : ℝ))) :
    prop1Integrand α t₁ σ' σ Z s ω * prop1Integrand α t₂ σ' σ Z s ω =
      ((t₁ : ℝ) - s) ^ α * ((t₂ : ℝ) - s) ^ α *
        (σ' (Z s.toNNReal ω) * σ (Z s.toNNReal ω)) ^ 2 := by
  have h1 : s < (t₁ : ℝ) := lt_of_lt_of_le hs.2 (min_le_left _ _)
  have h2 : s < (t₂ : ℝ) := lt_of_lt_of_le hs.2 (min_le_right _ _)
  simp only [prop1Integrand, volterraKernel_def, h1, h2, ↓reduceIte]
  ring

private lemma measurable_prop1RawCov {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} (T : ℝ≥0) (α : ℝ) {ts : ι → ℝ≥0} (hts : ∀ i, ts i ≤ T)
    {σ' σ : ℝ → ℝ} (hσ' : Measurable σ') (hσ : Measurable σ)
    {Z : ℝ≥0 → Ω → ℝ} (hZ : IsStronglyPredictable 𝒢 Z) :
    Measurable[𝒢 T] (prop1RawCov α ts σ' σ Z) := by
  refine @Measurable.of_eval _ _ _ (𝒢 T) _ _ fun i ↦
    @Measurable.of_eval _ _ _ (𝒢 T) _ _ fun j ↦ ?_
  have hsm_i := stronglyMeasurable_prop1Integrand T α (hts i) hσ' hσ hZ
  have hsm_j := stronglyMeasurable_prop1Integrand T α (hts j) hσ' hσ hZ
  have hsm_prod : StronglyMeasurable[((inferInstance : MeasurableSpace ℝ).prod (𝒢 T))]
      (Function.uncurry fun s ω ↦
        prop1Integrand α (ts i) σ' σ Z s ω * prop1Integrand α (ts j) σ' σ Z s ω) :=
    hsm_i.mul hsm_j
  let m := min (ts i : ℝ) (ts j : ℝ)
  have hm0 : 0 ≤ m := le_min (ts i).coe_nonneg (ts j).coe_nonneg
  have hint_m : StronglyMeasurable[𝒢 T] fun ω ↦
      ∫ s in Set.Ioc 0 m,
        prop1Integrand α (ts i) σ' σ Z s ω * prop1Integrand α (ts j) σ' σ Z s ω :=
    @StronglyMeasurable.integral_prod_left ℝ Ω ℝ _ (𝒢 T)
      (volume.restrict (Set.Ioc 0 m)) _ _ _ _ hsm_prod
  have h_eq : (fun ω ↦ prop1RawCov α ts σ' σ Z ω i j) =
      fun ω ↦ kappa2TrueSq α * ∫ s in Set.Ioc 0 m,
        prop1Integrand α (ts i) σ' σ Z s ω * prop1Integrand α (ts j) σ' σ Z s ω := by
    ext ω
    simp only [prop1RawCov, Matrix.of_apply]
    congr 1
    rw [intervalIntegral.integral_of_le hm0]
    refine setIntegral_congr_ae₀ measurableSet_Ioc.nullMeasurableSet ?_
    have hne0 : ∀ᵐ s ∂volume, s ≠ (0 : ℝ) := by
      rw [ae_iff]; simpa only [not_not, Set.ofPred_eq_eq_singleton] using measure_singleton (0 : ℝ)
    have hnem : ∀ᵐ s ∂volume, s ≠ m := by
      rw [ae_iff]; simpa only [not_not, Set.ofPred_eq_eq_singleton] using measure_singleton m
    filter_upwards [hne0, hnem] with s hs0 hsm_ne hmem
    have hs_oo : s ∈ Set.Ioo (0 : ℝ) m :=
      ⟨lt_of_le_of_ne hmem.1.le (Ne.symm hs0), lt_of_le_of_ne hmem.2 hsm_ne⟩
    exact (prop1Integrand_mul_eq_Ioo α σ' σ Z s ω hs_oo).symm
  rw [h_eq]
  exact hint_m.measurable.const_mul (kappa2TrueSq α)

private lemma measurableSet_good_prop1RegCov {Ω ι : Type*} [Finite ι]
    {mΩ : MeasurableSpace Ω} {𝒢 : Filtration ℝ≥0 mΩ} (T : ℝ≥0) (α : ℝ)
    {ts : ι → ℝ≥0} (hts : ∀ i, ts i ≤ T) {σ' σ : ℝ → ℝ}
    (hσ' : Measurable σ') (hσ : Measurable σ) {Z : ℝ≥0 → Ω → ℝ}
    (hZ : IsStronglyPredictable 𝒢 Z) :
    MeasurableSet[𝒢 T] {ω | ∀ i : ι,
      IntegrableOn (fun s ↦ prop1Integrand α (ts i) σ' σ Z s ω ^ 2)
        (Set.Icc 0 (T : ℝ)) volume} := by
  have h_set : {ω | ∀ i : ι, IntegrableOn (fun s ↦ prop1Integrand α (ts i) σ' σ Z s ω ^ 2)
      (Set.Icc 0 (T : ℝ)) volume} =
      ⋂ i : ι, {ω | IntegrableOn (fun s ↦ prop1Integrand α (ts i) σ' σ Z s ω ^ 2)
        (Set.Icc 0 (T : ℝ)) volume} := by
    ext ω; simp
  rw [h_set]
  refine @MeasurableSet.iInter Ω ι (𝒢 T) _ _ fun i ↦ ?_
  have hsm := stronglyMeasurable_prop1Integrand T α (hts i) hσ' hσ hZ
  have hm_sq : @Measurable (ℝ × Ω) ENNReal ((inferInstance : MeasurableSpace ℝ).prod (𝒢 T)) _
      (fun q : ℝ × Ω ↦ ENNReal.ofReal (prop1Integrand α (ts i) σ' σ Z q.1 q.2 ^ 2)) :=
    (hsm.measurable.pow_const 2).ennreal_ofReal
  have hm_lint : Measurable[𝒢 T] fun ω ↦
      ∫⁻ s in Set.Icc 0 (T : ℝ), ENNReal.ofReal (prop1Integrand α (ts i) σ' σ Z s ω ^ 2) :=
    @Measurable.lintegral_prod_left' ℝ Ω _ (𝒢 T) (volume.restrict (Set.Icc 0 (T : ℝ))) _ _ hm_sq
  have h_eq : {ω | IntegrableOn (fun s ↦ prop1Integrand α (ts i) σ' σ Z s ω ^ 2)
      (Set.Icc 0 (T : ℝ)) volume} =
      {ω | ∫⁻ s in Set.Icc 0 (T : ℝ),
        ENNReal.ofReal (prop1Integrand α (ts i) σ' σ Z s ω ^ 2) < ⊤} := by
    ext ω
    dsimp only [Set.mem_ofPred_eq]
    have hsm_ω : StronglyMeasurable fun s ↦ prop1Integrand α (ts i) σ' σ Z s ω ^ 2 :=
      ((hsm.measurable.comp
        (@measurable_prodMk_right ℝ Ω inferInstance (𝒢 T) ω)).pow_const 2).stronglyMeasurable
    constructor
    · intro hInt
      have hfin := hInt.hasFiniteIntegral
      simp only [HasFiniteIntegral] at hfin
      refine lt_of_eq_of_lt ?_ hfin
      refine lintegral_congr fun s ↦ ?_
      exact (Real.eNorm_eq_ofReal (sq_nonneg _)).symm
    · intro hlt
      refine ⟨hsm_ω.aestronglyMeasurable, ?_⟩
      simp only [HasFiniteIntegral]
      refine lt_of_eq_of_lt ?_ hlt
      refine lintegral_congr fun s ↦ ?_
      exact Real.eNorm_eq_ofReal (sq_nonneg _)
  rw [h_eq]
  exact hm_lint measurableSet_Iio

private lemma measurable_prop1RegCov {Ω ι : Type*} [Finite ι] {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} (T : ℝ≥0) (α : ℝ) {ts : ι → ℝ≥0} (hts : ∀ i, ts i ≤ T)
    {σ' σ : ℝ → ℝ} (hσ' : Measurable σ') (hσ : Measurable σ)
    {Z : ℝ≥0 → Ω → ℝ} (hZ : IsStronglyPredictable 𝒢 Z) :
    Measurable[𝒢 T] (prop1RegCov T α ts σ' σ Z) := by
  classical
  exact @Measurable.ite Ω (Matrix ι ι ℝ) _ _ (𝒢 T) _ _ _
    (measurableSet_good_prop1RegCov T α hts hσ' hσ hZ)
    (measurable_prop1RawCov T α hts hσ' hσ hZ)
    (@measurable_const (Matrix ι ι ℝ) Ω _ (𝒢 T) 0)

private lemma prop1RawCov_eq_Ioc_T {Ω ι : Type*} (T : ℝ≥0) (α : ℝ)
    {ts : ι → ℝ≥0} (hts : ∀ i, ts i ≤ T) (i j : ι)
    (σ' σ : ℝ → ℝ) (Z : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    prop1RawCov α ts σ' σ Z ω i j =
      kappa2TrueSq α * ∫ s in Set.Ioc 0 (T : ℝ),
        prop1Integrand α (ts i) σ' σ Z s ω * prop1Integrand α (ts j) σ' σ Z s ω := by
  let m := min (ts i : ℝ) (ts j : ℝ)
  have hm0 : 0 ≤ m := le_min (ts i).coe_nonneg (ts j).coe_nonneg
  have hmT : m ≤ (T : ℝ) := le_trans (min_le_left _ _) (NNReal.coe_le_coe.mpr (hts i))
  have h_int_eq : ∫ s in Set.Ioc 0 m,
      prop1Integrand α (ts i) σ' σ Z s ω * prop1Integrand α (ts j) σ' σ Z s ω =
      ∫ s in Set.Ioc 0 (T : ℝ),
        prop1Integrand α (ts i) σ' σ Z s ω * prop1Integrand α (ts j) σ' σ Z s ω := by
    rw [← Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right hmT),
      ← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    by_cases hsm : s ≤ m
    · have hmem : s ∈ Set.Ioc 0 m := ⟨hs.1, hsm⟩
      simp [Set.indicator_of_mem hmem]
    · have hms : m ≤ s := (lt_of_not_ge hsm).le
      have hmem : s ∉ Set.Ioc 0 m := fun h ↦ hsm h.2
      have hmul0 :
          prop1Integrand α (ts i) σ' σ Z s ω * prop1Integrand α (ts j) σ' σ Z s ω = 0 := by
        rcases min_le_iff.mp hms with h1 | h2
        · simp [prop1Integrand, volterraKernel_def, h1.not_gt]
        · simp [prop1Integrand, volterraKernel_def, h2.not_gt]
      rw [Set.indicator_of_notMem hmem, hmul0]
  rw [← h_int_eq]
  simp only [prop1RawCov, Matrix.of_apply]
  congr 1
  rw [intervalIntegral.integral_of_le hm0]
  refine setIntegral_congr_ae₀ measurableSet_Ioc.nullMeasurableSet ?_
  have hne0 : ∀ᵐ s ∂volume, s ≠ (0 : ℝ) := by
    rw [ae_iff]; simpa only [not_not, Set.ofPred_eq_eq_singleton] using measure_singleton (0 : ℝ)
  have hnem : ∀ᵐ s ∂volume, s ≠ m := by
    rw [ae_iff]; simpa only [not_not, Set.ofPred_eq_eq_singleton] using measure_singleton m
  filter_upwards [hne0, hnem] with s hs0 hsm_ne hmem
  have hs_oo : s ∈ Set.Ioo (0 : ℝ) m :=
    ⟨lt_of_le_of_ne hmem.1.le (Ne.symm hs0), lt_of_le_of_ne hmem.2 hsm_ne⟩
  exact (prop1Integrand_mul_eq_Ioo α σ' σ Z s ω hs_oo).symm

private lemma integrable_finset_sum_aux {α ι : Type*} {m : MeasurableSpace α} {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_aux {α ι : Type*} {m : MeasurableSpace α} {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      rw [integral_add (hf i (Finset.mem_insert_self i s))
        (integrable_finset_sum_aux s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
        ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma posSemidef_prop1RegCov {Ω ι : Type*} [Finite ι] {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} (T : ℝ≥0) {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α)
    {ts : ι → ℝ≥0} (hts : ∀ i, ts i ≤ T) {σ' σ : ℝ → ℝ}
    (hσ' : Measurable σ') (hσ : Measurable σ) {Z : ℝ≥0 → Ω → ℝ}
    (hZ : IsStronglyPredictable 𝒢 Z) (ω : Ω) :
    (prop1RegCov T α ts σ' σ Z ω).PosSemidef := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  by_cases hgood : ∀ i : ι, IntegrableOn (fun s ↦ prop1Integrand α (ts i) σ' σ Z s ω ^ 2)
      (Set.Icc 0 (T : ℝ)) volume
  · have hreg : prop1RegCov T α ts σ' σ Z ω = prop1RawCov α ts σ' σ Z ω := by
      simp [prop1RegCov, hgood]
    rw [hreg]
    have h_eq : ∀ i j, prop1RawCov α ts σ' σ Z ω i j =
        kappa2TrueSq α * ∫ s in Set.Ioc 0 (T : ℝ),
          prop1Integrand α (ts i) σ' σ Z s ω * prop1Integrand α (ts j) σ' σ Z s ω :=
      fun i j ↦ prop1RawCov_eq_Ioc_T T α hts i j σ' σ Z ω
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun u ↦ ?_⟩
    · ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, h_eq, mul_comm]
    · have hint_ij : ∀ i j, IntegrableOn
          (fun s ↦ (u i * prop1Integrand α (ts i) σ' σ Z s ω) *
            (u j * prop1Integrand α (ts j) σ' σ Z s ω))
          (Set.Ioc 0 (T : ℝ)) volume := by
        intro i j
        have hsm_i : StronglyMeasurable fun s ↦ prop1Integrand α (ts i) σ' σ Z s ω :=
          (stronglyMeasurable_prop1Integrand T α (hts i) hσ' hσ hZ).comp_measurable
            (@measurable_id ℝ _ |>.prodMk (@measurable_const Ω ℝ _ _ ω))
        have hsm_j : StronglyMeasurable fun s ↦ prop1Integrand α (ts j) σ' σ Z s ω :=
          (stronglyMeasurable_prop1Integrand T α (hts j) hσ' hσ hZ).comp_measurable
            (@measurable_id ℝ _ |>.prodMk (@measurable_const Ω ℝ _ _ ω))
        have hIoc_i : IntegrableOn (fun s ↦ prop1Integrand α (ts i) σ' σ Z s ω ^ 2)
            (Set.Ioc 0 (T : ℝ)) volume :=
          (hgood i).mono_set Set.Ioc_subset_Icc_self
        have hIoc_j : IntegrableOn (fun s ↦ prop1Integrand α (ts j) σ' σ Z s ω ^ 2)
            (Set.Ioc 0 (T : ℝ)) volume :=
          (hgood j).mono_set Set.Ioc_subset_Icc_self
        have hbound : IntegrableOn
            (fun s ↦ |u i * u j| * ((prop1Integrand α (ts i) σ' σ Z s ω ^ 2 +
              prop1Integrand α (ts j) σ' σ Z s ω ^ 2) / 2))
            (Set.Ioc 0 (T : ℝ)) volume :=
          (((hIoc_i.add hIoc_j).div_const 2).const_mul |u i * u j|)
        refine hbound.mono'
          ((hsm_i.const_mul (u i)).mul (hsm_j.const_mul (u j))).aestronglyMeasurable ?_
        filter_upwards with s
        rw [Real.norm_eq_abs]
        have h1 : |(u i * prop1Integrand α (ts i) σ' σ Z s ω) *
            (u j * prop1Integrand α (ts j) σ' σ Z s ω)| =
            |u i * u j| * |prop1Integrand α (ts i) σ' σ Z s ω *
              prop1Integrand α (ts j) σ' σ Z s ω| := by
          rw [← abs_mul]
          congr 1
          ring
        rw [h1]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        nlinarith [sq_nonneg (|prop1Integrand α (ts i) σ' σ Z s ω| -
          |prop1Integrand α (ts j) σ' σ Z s ω|),
          sq_abs (prop1Integrand α (ts i) σ' σ Z s ω),
          sq_abs (prop1Integrand α (ts j) σ' σ Z s ω),
          abs_mul (prop1Integrand α (ts i) σ' σ Z s ω)
            (prop1Integrand α (ts j) σ' σ Z s ω)]
      have h_quad : star u ⬝ᵥ (prop1RawCov α ts σ' σ Z ω).mulVec u =
          kappa2TrueSq α * ∫ s in Set.Ioc 0 (T : ℝ),
            (∑ i : ι, u i * prop1Integrand α (ts i) σ' σ Z s ω) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec_apply, star_trivial]
        have hsum : ∀ s, (∑ i : ι, u i * prop1Integrand α (ts i) σ' σ Z s ω) ^ 2 =
            ∑ i : ι, ∑ j : ι, (u i * prop1Integrand α (ts i) σ' σ Z s ω) *
              (u j * prop1Integrand α (ts j) σ' σ Z s ω) := fun s ↦ by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
        simp_rw [hsum]
        rw [integral_finset_sum_aux _ fun i _ ↦ ?_]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [integral_finset_sum_aux _ fun j _ ↦ hint_ij i j,
            Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have h_pull : ∫ s in Set.Ioc 0 (T : ℝ),
              (u i * prop1Integrand α (ts i) σ' σ Z s ω) *
                (u j * prop1Integrand α (ts j) σ' σ Z s ω) =
              (u i * u j) * ∫ s in Set.Ioc 0 (T : ℝ),
                prop1Integrand α (ts i) σ' σ Z s ω * prop1Integrand α (ts j) σ' σ Z s ω := by
            rw [← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by ring
          change u i * (prop1RawCov α ts σ' σ Z ω i j * u j) = _
          rw [h_eq i j, h_pull]
          ring
        · exact integrable_finset_sum_aux _ fun j _ ↦ hint_ij i j
      rw [h_quad]
      exact mul_nonneg (kappa2TrueSq_pos hα_lo).le (integral_nonneg fun _ ↦ sq_nonneg _)
  · have hreg : prop1RegCov T α ts σ' σ Z ω = 0 := by
      simp [prop1RegCov, hgood]
    rw [hreg]
    exact Matrix.PosSemidef.zero

private lemma prop1RegCov_ae_eq_raw {Ω ι : Type*} [Finite ι] {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : TauCeti.Probability.IsFilteredPreBrownianReal 𝒢 W P)
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (T : ℝ≥0) {X₀ : ℝ}
    {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ) (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    (hσ'_m : Measurable σ') {ts : ι → ℝ≥0} (hts : ∀ i, ts i ≤ T)
    {Z : ℝ≥0 → Ω → ℝ} (hZ : IsVolterraSolution 𝒢 P hW α T X₀ σ Z) :
    prop1RegCov T α ts σ' σ Z =ᵐ[P] prop1RawCov α ts σ' σ Z := by
  classical
  have hZ_pred := hZ.stronglyPredictable
  obtain ⟨M, hM⟩ := hZ.eLpNorm_two_bdd
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg.trans (hM 0 bot_le)
  have h_deriv_bd : ∀ x, |σ' x| ≤ (L : ℝ) := fun x ↦ abs_deriv_le_of_lipschitz hσ (hσ' x)
  have h_sig_bd : ∀ x, |σ x| ≤ |σ 0| + (L : ℝ) * |x| := fun x ↦ by
    have h1 := hσ.dist_le_mul x 0
    rw [Real.dist_eq, Real.dist_eq, sub_zero] at h1
    have := abs_sub_abs_le_abs_sub (σ x) (σ 0)
    linarith
  have h_g_bd : ∀ x, (σ' x * σ x) ^ 2 ≤ 2 * (L : ℝ) ^ 2 * (|σ 0| ^ 2 + (L : ℝ) ^ 2 * x ^ 2) :=
    fun x ↦ by
      have h1 : |σ' x * σ x| ≤ (L : ℝ) * (|σ 0| + (L : ℝ) * |x|) := by
        rw [abs_mul]
        exact mul_le_mul (h_deriv_bd x) (h_sig_bd x) (abs_nonneg _) L.coe_nonneg
      have hsq : |σ' x * σ x| ^ 2 ≤ ((L : ℝ) * (|σ 0| + (L : ℝ) * |x|)) ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg (σ' x * σ x), h1]) h1
      rw [sq_abs] at hsq
      calc (σ' x * σ x) ^ 2 ≤ (L : ℝ) ^ 2 * (|σ 0| + (L : ℝ) * |x|) ^ 2 := by
            linarith [hsq, show ((L : ℝ) * (|σ 0| + (L : ℝ) * |x|)) ^ 2 =
              (L : ℝ) ^ 2 * (|σ 0| + (L : ℝ) * |x|) ^ 2 by ring]
        _ ≤ (L : ℝ) ^ 2 * (2 * (|σ 0| ^ 2 + ((L : ℝ) * |x|) ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (by nlinarith [sq_nonneg (|σ 0| - (L : ℝ) * |x|)]) (sq_nonneg _)
        _ = 2 * (L : ℝ) ^ 2 * (|σ 0| ^ 2 + (L : ℝ) ^ 2 * x ^ 2) := by
            simp_rw [mul_pow, sq_abs]
            ring
  let C_unif : ℝ := 2 * (L : ℝ) ^ 2 * (|σ 0| ^ 2 + (L : ℝ) ^ 2 * M ^ 2)
  have h_lint_i : ∀ i : ι, ∀ᵐ ω ∂P,
      IntegrableOn (fun s ↦ prop1Integrand α (ts i) σ' σ Z s ω ^ 2)
        (Set.Icc 0 (T : ℝ)) volume := by
    intro i
    have hsm := stronglyMeasurable_prop1Integrand T α (hts i) hσ'_m hσ.continuous.measurable hZ_pred
    have hm_sq : @Measurable (ℝ × Ω) ENNReal ((inferInstance : MeasurableSpace ℝ).prod (𝒢 T)) _
        (fun q : ℝ × Ω ↦ ENNReal.ofReal (prop1Integrand α (ts i) σ' σ Z q.1 q.2 ^ 2)) :=
      (hsm.measurable.pow_const 2).ennreal_ofReal
    have hm_sq' : Measurable (fun q : ℝ × Ω ↦
        ENNReal.ofReal (prop1Integrand α (ts i) σ' σ Z q.1 q.2 ^ 2)) :=
      hm_sq.mono (MeasurableSpace.prod_mono le_rfl (𝒢.le T)) le_rfl
    have hswap : ∫⁻ ω, (∫⁻ s in Set.Icc 0 (T : ℝ),
          ENNReal.ofReal (prop1Integrand α (ts i) σ' σ Z s ω ^ 2) ∂volume) ∂P =
        ∫⁻ s in Set.Icc 0 (T : ℝ), (∫⁻ ω,
          ENNReal.ofReal (prop1Integrand α (ts i) σ' σ Z s ω ^ 2) ∂P) ∂volume :=
      lintegral_lintegral_swap (hm_sq'.comp measurable_swap).aemeasurable
    have h_inner : ∀ s ∈ Set.Icc 0 (T : ℝ),
        ∫⁻ ω, ENNReal.ofReal (prop1Integrand α (ts i) σ' σ Z s ω ^ 2) ∂P ≤
          ENNReal.ofReal (volterraKernel α (ts i : ℝ) s ^ 2 * C_unif) := by
      intro s hs
      have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
      have hZ_s := hZ.memLp_two s.toNNReal hsT
      have h_int_Z2 : Integrable (fun ω ↦ Z s.toNNReal ω ^ 2) P :=
        (memLp_two_iff_integrable_sq hZ_s.aestronglyMeasurable).mp hZ_s
      have h_sq_bd : ∫ ω, Z s.toNNReal ω ^ 2 ∂P ≤ M ^ 2 := by
        have h_lint_sq : ∫⁻ ω, ‖Z s.toNNReal ω‖ₑ ^ (2 : ℝ) ∂P =
            eLpNorm (Z s.toNNReal) 2 P ^ (2 : ℝ) := by
          have he := eLpNorm_eq_lintegral_rpow_eNorm_toReal (OfNat.ofNat_ne_zero 2)
            ENNReal.ofNat_ne_top hZ_s.aestronglyMeasurable
          simp only [ENNReal.toReal_ofNat, one_div] at he
          rw [he, ← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]
        have h_ofReal : ENNReal.ofReal (∫ ω, Z s.toNNReal ω ^ 2 ∂P) =
            eLpNorm (Z s.toNNReal) 2 P ^ (2 : ℝ) := by
          rw [ofReal_integral_eq_lintegral_ofReal h_int_Z2 (ae_of_all P fun ω ↦ sq_nonneg _),
            ← h_lint_sq]
          refine lintegral_congr fun ω ↦ ?_
          rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _) 2,
            sq_abs]
        have hle_M : eLpNorm (Z s.toNNReal) 2 P ≤ ENNReal.ofReal M :=
          le_of_eq_of_le (ENNReal.ofReal_toReal hZ_s.eLpNorm_ne_top).symm
            (ENNReal.ofReal_le_ofReal (hM s.toNNReal hsT))
        have h_enn : ENNReal.ofReal (∫ ω, Z s.toNNReal ω ^ 2 ∂P) ≤ ENNReal.ofReal (M ^ 2) := by
          calc ENNReal.ofReal (∫ ω, Z s.toNNReal ω ^ 2 ∂P)
              = eLpNorm (Z s.toNNReal) 2 P ^ (2 : ℝ) := h_ofReal
            _ = eLpNorm (Z s.toNNReal) 2 P ^ 2 := ENNReal.rpow_two _
            _ ≤ (ENNReal.ofReal M) ^ 2 := pow_le_pow_left' hle_M 2
            _ = ENNReal.ofReal (M ^ 2) := (ENNReal.ofReal_pow hM_nn 2).symm
        exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg M)).mp h_enn
      have h_pt : ∀ ω, ENNReal.ofReal (prop1Integrand α (ts i) σ' σ Z s ω ^ 2) ≤
          ENNReal.ofReal (volterraKernel α (ts i : ℝ) s ^ 2 *
            (2 * (L : ℝ) ^ 2 * (|σ 0| ^ 2 + (L : ℝ) ^ 2 * Z s.toNNReal ω ^ 2))) := by
        intro ω
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [prop1Integrand, mul_pow]
        rw [← mul_pow]
        exact mul_le_mul_of_nonneg_left (h_g_bd _) (sq_nonneg _)
      calc ∫⁻ ω, ENNReal.ofReal (prop1Integrand α (ts i) σ' σ Z s ω ^ 2) ∂P
          ≤ ∫⁻ ω, ENNReal.ofReal (volterraKernel α (ts i : ℝ) s ^ 2 *
              (2 * (L : ℝ) ^ 2 * (|σ 0| ^ 2 + (L : ℝ) ^ 2 * Z s.toNNReal ω ^ 2))) ∂P :=
            lintegral_mono h_pt
        _ = ENNReal.ofReal (∫ ω, volterraKernel α (ts i : ℝ) s ^ 2 *
              (2 * (L : ℝ) ^ 2 * (|σ 0| ^ 2 + (L : ℝ) ^ 2 * Z s.toNNReal ω ^ 2)) ∂P) := by
            refine (ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all P fun ω ↦ ?_)).symm
            · exact (((integrable_const (|σ 0| ^ 2)).add
                (h_int_Z2.const_mul _)).const_mul _).const_mul _
            · exact mul_nonneg (sq_nonneg _)
                (mul_nonneg (by positivity) (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _)
                  (sq_nonneg _))))
        _ ≤ ENNReal.ofReal (volterraKernel α (ts i : ℝ) s ^ 2 * C_unif) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [integral_const_mul, integral_const_mul, integral_add (integrable_const _)
              (h_int_Z2.const_mul _), integral_const, probReal_univ, one_smul,
              integral_const_mul]
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (add_le_add_right (mul_le_mul_of_nonneg_left h_sq_bd (sq_nonneg _)) _)
              (by positivity)) (sq_nonneg _)
    have hK_int : IntegrableOn (fun s ↦ volterraKernel α (ts i : ℝ) s ^ 2)
        (Set.Icc 0 (T : ℝ)) volume := by
      have h1 : IntervalIntegrable (fun s ↦ volterraKernel α (ts i : ℝ) s ^ 2)
          volume 0 (ts i : ℝ) :=
        intervalIntegrable_volterraKernel_sq hα_lo (ts i).coe_nonneg
      have h2 : IntervalIntegrable (fun s ↦ volterraKernel α (ts i : ℝ) s ^ 2)
          volume (ts i : ℝ) (T : ℝ) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_le_coe.mpr (hts i))]
        refine (integrableOn_const (C := (0 : ℝ))
          (hs := measure_Ioc_lt_top.ne)).congr_fun ?_ measurableSet_Ioc
        intro s hs
        simp [volterraKernel_def, hs.1.le.not_gt]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le T.coe_nonneg).mp (h1.trans h2)
    have h_lt_top : ∫⁻ ω, (∫⁻ s in Set.Icc 0 (T : ℝ),
        ENNReal.ofReal (prop1Integrand α (ts i) σ' σ Z s ω ^ 2) ∂volume) ∂P < ⊤ := by
      rw [hswap]
      calc ∫⁻ s in Set.Icc 0 (T : ℝ), (∫⁻ ω,
              ENNReal.ofReal (prop1Integrand α (ts i) σ' σ Z s ω ^ 2) ∂P) ∂volume
          ≤ ∫⁻ s in Set.Icc 0 (T : ℝ),
              ENNReal.ofReal (volterraKernel α (ts i : ℝ) s ^ 2 * C_unif) ∂volume :=
            setLIntegral_mono' measurableSet_Icc h_inner
        _ < ⊤ := by
            have hfin := (hK_int.mul_const C_unif).hasFiniteIntegral
            simp only [HasFiniteIntegral] at hfin
            refine lt_of_eq_of_lt ?_ hfin
            refine lintegral_congr fun s ↦ ?_
            exact (Real.eNorm_eq_ofReal (mul_nonneg (sq_nonneg _)
              (mul_nonneg (by positivity) (add_nonneg (sq_nonneg _)
                (mul_nonneg (sq_nonneg _) (sq_nonneg _)))))).symm
    have hm_lint : Measurable fun ω ↦
        ∫⁻ s in Set.Icc 0 (T : ℝ), ENNReal.ofReal (prop1Integrand α (ts i) σ' σ Z s ω ^ 2) :=
      @Measurable.lintegral_prod_left' ℝ Ω _ mΩ (volume.restrict (Set.Icc 0 (T : ℝ))) _ _ hm_sq'
    filter_upwards [ae_lt_top hm_lint h_lt_top.ne] with ω hω
    have hsm_ω : StronglyMeasurable fun s ↦ prop1Integrand α (ts i) σ' σ Z s ω ^ 2 :=
      ((hsm.measurable.comp
        (@measurable_prodMk_right ℝ Ω inferInstance (𝒢 T) ω)).pow_const 2).stronglyMeasurable
    refine ⟨hsm_ω.aestronglyMeasurable, ?_⟩
    simp only [HasFiniteIntegral]
    refine lt_of_eq_of_lt ?_ hω
    refine lintegral_congr fun s ↦ ?_
    exact Real.eNorm_eq_ofReal (sq_nonneg _)
  filter_upwards [eventually_all.mpr h_lint_i] with ω hω
  simp [prop1RegCov, hω]

private lemma prop1RawCov_ae_eq_of_ae_eq {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢₁ 𝒢₂ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (T : ℝ≥0) (α : ℝ) {ts : ι → ℝ≥0} (hts : ∀ i, ts i ≤ T)
    (σ' σ : ℝ → ℝ) {Z₁ Z₂ : ℝ≥0 → Ω → ℝ}
    (hZ₁ : IsStronglyPredictable 𝒢₁ Z₁) (hZ₂ : IsStronglyPredictable 𝒢₂ Z₂)
    (hae : ∀ s ≤ T, Z₁ s =ᵐ[P] Z₂ s) :
    prop1RawCov α ts σ' σ Z₁ =ᵐ[P] prop1RawCov α ts σ' σ Z₂ := by
  classical
  have hm₁ : Measurable (Function.uncurry fun s ω ↦ if s ≤ T then Z₁ s ω else 0) :=
    (stronglyMeasurable_trunc_prod T hZ₁).measurable.mono
      (MeasurableSpace.prod_mono le_rfl (𝒢₁.le T)) le_rfl
  have hm₂ : Measurable (Function.uncurry fun s ω ↦ if s ≤ T then Z₂ s ω else 0) :=
    (stronglyMeasurable_trunc_prod T hZ₂).measurable.mono
      (MeasurableSpace.prod_mono le_rfl (𝒢₂.le T)) le_rfl
  have hm_map : Measurable (fun q : ℝ × Ω ↦ (q.1.toNNReal, q.2)) :=
    (continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd
  have hm_eq : MeasurableSet {q : ℝ × Ω |
      (if q.1.toNNReal ≤ T then Z₁ q.1.toNNReal q.2 else 0) =
      (if q.1.toNNReal ≤ T then Z₂ q.1.toNNReal q.2 else 0)} :=
    measurableSet_eq_fun (hm₁.comp hm_map) (hm₂.comp hm_map)
  let ind : ℝ → Ω → ENNReal := fun s ω ↦
    if s ∈ Set.Icc 0 (T : ℝ) ∧
        (if s.toNNReal ≤ T then Z₁ s.toNNReal ω else 0) ≠
        (if s.toNNReal ≤ T then Z₂ s.toNNReal ω else 0) then 1 else 0
  have hind_m : Measurable (Function.uncurry ind) :=
    Measurable.ite ((measurableSet_Icc.preimage measurable_fst).inter hm_eq.compl)
      measurable_const measurable_const
  have h_zero_left : ∫⁻ ω, (∫⁻ s in Set.Icc 0 (T : ℝ), ind s ω ∂volume) ∂P = 0 := by
    rw [lintegral_lintegral_swap (f := fun ω s ↦ ind s ω)
      (hind_m.comp measurable_swap).aemeasurable]
    refine setLIntegral_eq_zero (measurableSet_Icc (a := (0 : ℝ)) (b := (T : ℝ))) fun s hs ↦ ?_
    have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
    refine lintegral_eq_zero_iff (hind_m.comp measurable_prodMk_left) |>.mpr ?_
    filter_upwards [hae s.toNNReal hsT] with ω hω
    simp [ind, hsT, hω]
  have h_ae_ω : ∀ᵐ ω ∂P, ∫⁻ s in Set.Icc 0 (T : ℝ), ind s ω ∂volume = 0 :=
    (lintegral_eq_zero_iff (hind_m.lintegral_prod_left')).mp h_zero_left
  filter_upwards [h_ae_ω] with ω hω_int
  have h_ae_s : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 (T : ℝ))), ind s ω = 0 :=
    (lintegral_eq_zero_iff (hind_m.comp measurable_prodMk_right)).mp hω_int
  ext i j
  simp only [prop1RawCov, Matrix.of_apply]
  congr 1
  let m := min (ts i : ℝ) (ts j : ℝ)
  have hm0 : 0 ≤ m := le_min (ts i).coe_nonneg (ts j).coe_nonneg
  have hmT : m ≤ (T : ℝ) := le_trans (min_le_left _ _) (NNReal.coe_le_coe.mpr (hts i))
  rw [intervalIntegral.integral_of_le hm0, intervalIntegral.integral_of_le hm0]
  refine setIntegral_congr_ae₀ measurableSet_Ioc.nullMeasurableSet ?_
  have hsub : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 m)), ind s ω = 0 :=
    ae_mono (Measure.restrict_mono (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right hmT))
      le_rfl) h_ae_s
  filter_upwards [ae_restrict_iff' measurableSet_Ioc |>.mp hsub] with s hs_eq hs_mem
  have hsIcc : s ∈ Set.Icc 0 (T : ℝ) := ⟨hs_mem.1.le, le_trans hs_mem.2 hmT⟩
  have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hsIcc.2
  have h0 := hs_eq hs_mem
  simp only [ind, hsIcc, hsT, ↓reduceIte, true_and, ne_eq, ite_eq_right_iff, one_ne_zero,
    imp_false, not_not] at h0
  rw [h0]

private lemma brownianIntegrable_prop1Integrand {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 ℋ : Filtration ℝ≥0 mΩ} (T : ℝ≥0) (h𝒢ℋ : 𝒢 T ≤ ℋ 0) {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal 𝒢 W P)
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) {X₀ : ℝ}
    {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ) (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    (hσ'_m : Measurable σ') {Z : ℝ≥0 → Ω → ℝ}
    (hZ : IsVolterraSolution 𝒢 P hW α T X₀ σ Z) {t : ℝ≥0} (ht : t ≤ T) :
    TauCeti.BrownianIntegrable ℋ P
      (fun s ω ↦ volterraKernel α (t : ℝ) (s : ℝ) * (σ' (Z s ω) * σ (Z s ω))) := by
  let Z_trunc : ℝ≥0 → Ω → ℝ := fun s ω ↦ if s ≤ T then Z s ω else 0
  let G : ℝ≥0 → Ω → ℝ := fun s ω ↦ σ' (Z_trunc s ω) * σ (Z_trunc s ω)
  have hZ_sm := stronglyMeasurable_trunc_prod T hZ.stronglyPredictable
  have hG_pred : IsStronglyPredictable ℋ G := by
    have hm_Z : Measurable[ℋ.predictable] (Function.uncurry Z_trunc) :=
      hZ_sm.measurable.mono (MeasurableSpace.prod_mono le_rfl h𝒢ℋ |>.trans
        (measurable_prod_le_predictable le_rfl)) le_rfl
    have hm_G : Measurable[ℋ.predictable] (Function.uncurry G) :=
      (hσ'_m.comp hm_Z).mul (hσ.continuous.measurable.comp hm_Z)
    exact hm_G.stronglyMeasurable
  obtain ⟨M, hM⟩ := hZ.eLpNorm_two_bdd
  have h_deriv_bd : ∀ x, |σ' x| ≤ (L : ℝ) := fun x ↦ abs_deriv_le_of_lipschitz hσ (hσ' x)
  have h_sig_bd : ∀ x, |σ x| ≤ |σ 0| + (L : ℝ) * |x| := fun x ↦ by
    have h1 := hσ.dist_le_mul x 0
    rw [Real.dist_eq, Real.dist_eq, sub_zero] at h1
    have := abs_sub_abs_le_abs_sub (σ x) (σ 0)
    linarith
  have hG_lp : ∀ s ∈ Set.Ioc 0 t, MemLp (G s) (2 * 1 : ℕ) P := by
    intro s hs
    have hsT : s ≤ T := hs.2.trans ht
    have hZ_s := hZ.memLp_two s hsT
    have hsm : AEStronglyMeasurable (G s) P :=
      ((hσ'_m.mul hσ.continuous.measurable).comp_aemeasurable
        (by simpa [Z_trunc, hsT] using hZ_s.aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
    have hbd : MemLp (fun ω ↦ (L : ℝ) * (|σ 0| + (L : ℝ) * |Z s ω|)) 2 P :=
      ((memLp_const (|σ 0|)).add (hZ_s.abs.const_mul (L : ℝ))).const_mul (L : ℝ)
    refine hbd.mono' hsm (ae_of_all P fun ω ↦ ?_)
    simp only [G, Z_trunc, hsT, ↓reduceIte, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (h_deriv_bd _) (h_sig_bd _) (abs_nonneg _) L.coe_nonneg
  have hG_le : ∀ s ∈ Set.Ioc 0 t,
      (eLpNorm (G s) (2 * 1 : ℕ) P).toReal ≤ (L : ℝ) * (|σ 0| + (L : ℝ) * M) := by
    intro s hs
    have hsT : s ≤ T := hs.2.trans ht
    have hZ_s := hZ.memLp_two s hsT
    have hsm_G : AEStronglyMeasurable (G s) P := (hG_lp s hs).aestronglyMeasurable
    have h1 : eLpNorm (G s) 2 P ≤
        (ENNReal.ofReal (L : ℝ)) *
          (ENNReal.ofReal |σ 0| + ENNReal.ofReal (L : ℝ) * eLpNorm (Z s) 2 P) := by
      have h_pt : ∀ ω, |G s ω| ≤ (L : ℝ) * |σ 0| + ((L : ℝ) * (L : ℝ)) * |Z s ω| := fun ω ↦ by
        simp only [G, Z_trunc, hsT, ↓reduceIte, abs_mul]
        have := mul_le_mul (h_deriv_bd (Z s ω)) (h_sig_bd (Z s ω)) (abs_nonneg _) L.coe_nonneg
        linarith
      have hc2 : eLpNorm (fun _ : Ω ↦ (L : ℝ) * |σ 0|) 2 P = ENNReal.ofReal ((L : ℝ) * |σ 0|) := by
        rw [eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero P)]
        simp [Real.eNorm_eq_ofReal_abs]
      have hl2 : eLpNorm (fun ω ↦ ((L : ℝ) * (L : ℝ)) * |Z s ω|) 2 P ≤
          ENNReal.ofReal ((L : ℝ) * (L : ℝ)) * eLpNorm (Z s) 2 P := by
        have h_eq : (fun ω ↦ ((L : ℝ) * (L : ℝ)) * |Z s ω|) =
            ((L : ℝ) * (L : ℝ)) • (fun ω ↦ |Z s ω|) := rfl
        rw [h_eq, eLpNorm_const_smul,
          Real.eNorm_eq_ofReal (mul_nonneg L.coe_nonneg L.coe_nonneg)]
        refine mul_le_mul_of_nonneg_left ?_ bot_le
        exact eLpNorm_mono hZ_s.abs.aestronglyMeasurable fun ω ↦ by
          simp [Real.norm_eq_abs, abs_abs]
      calc eLpNorm (G s) 2 P
          ≤ eLpNorm (fun ω ↦ (L : ℝ) * |σ 0| + ((L : ℝ) * (L : ℝ)) * |Z s ω|) 2 P := by
            refine eLpNorm_mono_real hsm_G fun ω ↦ ?_
            rw [Real.norm_eq_abs]
            exact h_pt ω
        _ ≤ eLpNorm (fun _ : Ω ↦ (L : ℝ) * |σ 0|) 2 P +
              eLpNorm (fun ω ↦ ((L : ℝ) * (L : ℝ)) * |Z s ω|) 2 P :=
            eLpNorm_add_le one_le_two
        _ ≤ ENNReal.ofReal ((L : ℝ) * |σ 0|) +
              ENNReal.ofReal ((L : ℝ) * (L : ℝ)) * eLpNorm (Z s) 2 P := by
            rw [hc2]
            exact add_le_add_right hl2 _
        _ = ENNReal.ofReal (L : ℝ) *
              (ENNReal.ofReal |σ 0| + ENNReal.ofReal (L : ℝ) * eLpNorm (Z s) 2 P) := by
            rw [ENNReal.ofReal_mul L.coe_nonneg, ENNReal.ofReal_mul L.coe_nonneg,
              mul_add, ← mul_assoc]
    have htop : ENNReal.ofReal (L : ℝ) *
        (ENNReal.ofReal |σ 0| + ENNReal.ofReal (L : ℝ) * eLpNorm (Z s) 2 P) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr
        ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZ_s.eLpNorm_ne_top⟩)
    calc (eLpNorm (G s) (2 * 1 : ℕ) P).toReal
        = (eLpNorm (G s) 2 P).toReal := by norm_num
      _ ≤ (ENNReal.ofReal (L : ℝ) *
            (ENNReal.ofReal |σ 0| + ENNReal.ofReal (L : ℝ) * eLpNorm (Z s) 2 P)).toReal :=
          ENNReal.toReal_mono htop h1
      _ = (L : ℝ) * (|σ 0| + (L : ℝ) * (eLpNorm (Z s) 2 P).toReal) := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal L.coe_nonneg,
            ENNReal.toReal_add ENNReal.ofReal_ne_top
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZ_s.eLpNorm_ne_top),
            ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul,
            ENNReal.toReal_ofReal L.coe_nonneg]
      _ ≤ (L : ℝ) * (|σ 0| + (L : ℝ) * M) :=
          mul_le_mul_of_nonneg_left
            (add_le_add_right (mul_le_mul_of_nonneg_left (hM s hsT) L.coe_nonneg) _)
            L.coe_nonneg
  have hBI_trunc := brownianIntegrable_kernel_mul_const
    (measurable_volterraKernel α (t : ℝ))
    (fun s hs ↦ by simp [volterraKernel_def, hs.not_gt])
    hG_pred le_rfl hG_lp hG_le (intervalIntegrable_volterraKernel_sq hα_lo t.coe_nonneg)
  have h_eq : (fun (s : ℝ≥0) (ω : Ω) ↦ volterraKernel α (t : ℝ) (s : ℝ) * G s ω) =
      fun (s : ℝ≥0) (ω : Ω) ↦ volterraKernel α (t : ℝ) (s : ℝ) * (σ' (Z s ω) * σ (Z s ω)) := by
    ext s ω
    by_cases hs : s ≤ T
    · simp [G, Z_trunc, hs]
    · have hts : (t : ℝ) ≤ (s : ℝ) :=
        NNReal.coe_le_coe.mpr (le_trans ht (lt_of_not_ge hs).le)
      simp [volterraKernel_def, hts.not_gt]
  rwa [← h_eq]

private lemma measurable_itoIntegral_always {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (H : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) :
    Measurable (hW.itoIntegral H t) := by
  classical
  by_cases h : (∀ᵐ ω ∂P, Continuous fun s ↦ W s ω) ∧ TauCeti.BrownianIntegrable ℱ P H
  · exact (((hW.isStronglyPredictable_itoIntegral h.1 h.2).stronglyAdapted t).mono
      (ℱ.le t)).measurable
  · have h0 : hW.itoIntegral H t = 0 := by
      have hd := TauCeti.Probability.IsFilteredPreBrownianReal.itoIntegral_def hW H
      rw [hd, dite_eq_right_iff.mpr fun h' ↦ absurd h' h]
      rfl
    rw [h0]
    exact measurable_const

end Helpers

section Prop1

/-- **Proposition `prop1` (repaired with `kappa2True`, `main.tex:555–561`)**:
`ℱ^W_T`-stable kernel convergence of the forcing-plus-remainder vector `tildeA1 + tildeC` to the
centered multivariate Gaussian kernel with covariance
`S_lim ω i j = kappa2TrueSq α * ∫ s in 0..min (ts i) (ts j), (ts i - s)^α (ts j - s)^α *`
`(σ'(X_nat s ω) * σ(X_nat s ω))^2`. -/
theorem tendstoStablyKernel_vec_tildeA1_add_tildeC
    {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    (T : ℝ≥0) (X₀ : ℝ) {L : ℝ≥0} {σ σ' : ℝ → ℝ}
    (hσ : LipschitzWith L σ) (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {H β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hσ'_hol : ∀ x y, |σ' x - σ' y| ≤ H * |x - y| ^ β)
    {X_n : ℕ → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} {A_mod : ℕ → ℝ≥0 → Ω → ℝ}
    (hX_n : ∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution ℱ P hW n α T X₀ σ (X_n n))
    (hX : IsVolterraSolution ℱ P hW α T X₀ σ X)
    (hA_pred : ∀ {n : ℕ}, 0 < n → IsStronglyPredictable ℱ (A_mod n))
    (hA_ae : ∀ {n : ℕ}, 0 < n → ∀ s ≤ T, A_mod n s =ᵐ[P] tildeA hW n α σ X s)
    {ts : ι → ℝ≥0} (hts : ∀ i, ts i ≤ T) :
    let hW_sm : ∀ t, StronglyMeasurable (W t) :=
      fun t ↦ Measurable.stronglyMeasurable ((hW.adapted t).mono (ℱ.le t) le_rfl)
    let ℱ_nat := Filtration.natural W hW_sm
    let hW_nat := hW.toIsPreBrownianReal.isFilteredPreBrownianReal_natural hW_sm
    ∃ X_nat,
      IsVolterraSolution ℱ_nat P hW_nat α T X₀ σ X_nat ∧
        (∀ s ≤ T, X s =ᵐ[P] X_nat s) ∧
        TendstoStablyKernel
          (fun n ω ↦ WithLp.toLp 2 fun i : ι ↦
            tildeA1 hW α σ' X (A_mod n) (ts i) ω +
              tildeC hW n α σ' (X_n n) X (ts i) ω)
          atTop
          (fun ω ↦ multivariateGaussian 0
            (Matrix.of fun i j ↦
              kappa2TrueSq α *
                ∫ s in (0 : ℝ)..(min (ts i : ℝ) (ts j : ℝ)),
                  ((ts i : ℝ) - s) ^ α * ((ts j : ℝ) - s) ^ α *
                    (σ' (X_nat s.toNNReal ω) * σ (X_nat s.toNNReal ω)) ^ 2))
          (ℱ_nat T) P := by
  intro hW_sm ℱ_nat hW_nat
  obtain ⟨X_nat, hX_nat, -⟩ :=
    exists_isVolterraSolution hW_nat hc hα_lo hα_hi T X₀ hσ
  have hle : ℱ_nat ≤ ℱ := filtration_natural_le hW hW_sm
  have hX_nat_lift : IsVolterraSolution ℱ P hW α T X₀ σ X_nat :=
    isVolterraSolution_mono_filtration hle hW_nat hW hc hα_lo hσ hX_nat
  have hX_ae : ∀ s ≤ T, X s =ᵐ[P] X_nat s :=
    fun s hs ↦ isVolterraSolution_ae_eq hW hc hα_lo hσ hX hX_nat_lift s hs
  refine ⟨X_nat, hX_nat, hX_ae, ?_⟩
  have hσ'_c : Continuous σ' := continuous_of_holder hβ0 hσ'_hol
  have hσ'_m : Measurable σ' := hσ'_c.measurable
  let H_n : ℕ → ι → ℝ≥0 → Ω → ℝ := fun n i ↦
    if 0 < n then volterraPredIntegrand n α (ts i) σ' X (X_n n) (A_mod n) else 0
  have hH_n : ∀ n i, TauCeti.BrownianIntegrable ℱ P (H_n n i) := by
    intro n i
    by_cases hn : 0 < n
    · simp only [H_n, hn, ↓reduceIte]
      exact brownianIntegrable_volterraPredIntegrand hW hc hα_lo hα_hi hσ hσ'
        hX_n hX hA_pred hA_ae hn (hts i)
    · simp only [H_n, hn, ↓reduceIte]
      exact ⟨(@measurable_const ℝ (ℝ≥0 × Ω) _ ℱ.predictable 0).stronglyMeasurable,
        fun _ ↦ memLp_const (0 : ℝ)⟩
  let S_reg := prop1RegCov T α ts σ' σ X_nat
  have hS_m : Measurable[(ℱ_nat T)] S_reg :=
    measurable_prop1RegCov T α hts hσ'_m hσ.continuous.measurable hX_nat.stronglyPredictable
  have hS_psd : ∀ ω, (S_reg ω).PosSemidef :=
    posSemidef_prop1RegCov T hα_lo hts hσ'_m hσ.continuous.measurable hX_nat.stronglyPredictable
  have hS_ae_reg : S_reg =ᵐ[P] prop1RawCov α ts σ' σ X_nat :=
    prop1RegCov_ae_eq_raw hW_nat hα_lo T hσ hσ' hσ'_m hts hX_nat
  have hS_ae_X : prop1RawCov α ts σ' σ X =ᵐ[P] prop1RawCov α ts σ' σ X_nat :=
    prop1RawCov_ae_eq_of_ae_eq T α hts σ' σ hX.stronglyPredictable
      hX_nat.stronglyPredictable hX_ae
  have hcov : ∀ i j,
      TendstoInMeasure P
        (fun n ω ↦ itoCovariation (H_n n i) (H_n n j) T ω)
        atTop (fun ω ↦ S_reg ω i j) := by
    intro i j
    have ht_cov := tendstoInMeasure_itoCovariation_volterraPredIntegrand
      hW hc hα_lo hα_hi hσ hσ' hβ0 hβ1 hσ'_hol hX_n hX hA_pred hA_ae
      (hts i) (hts j)
    have h_left : ∀ᶠ n in atTop,
        (fun ω ↦ itoCovariation (volterraPredIntegrand n α (ts i) σ' X (X_n n) (A_mod n))
          (volterraPredIntegrand n α (ts j) σ' X (X_n n) (A_mod n)) T ω) =ᵐ[P]
        fun ω ↦ itoCovariation (H_n n i) (H_n n j) T ω := by
      refine eventually_atTop.mpr ⟨1, fun n hn ↦ ae_of_all P fun ω ↦ ?_⟩
      simp only [H_n, show 0 < n from hn, ↓reduceIte]
    have h_right : (fun ω ↦ kappa2TrueSq α *
        ∫ s in (0 : ℝ)..(min (ts i : ℝ) (ts j : ℝ)),
          ((ts i : ℝ) - s) ^ α * ((ts j : ℝ) - s) ^ α *
            (σ' (X s.toNNReal ω) * σ (X s.toNNReal ω)) ^ 2) =ᵐ[P]
        fun ω ↦ S_reg ω i j := by
      filter_upwards [hS_ae_X, hS_ae_reg] with ω h1 h2
      have h1' := congr_fun (congr_fun h1 i) j
      have h2' := congr_fun (congr_fun h2 i) j
      exact h1'.trans h2'.symm
    exact ht_cov.congr' h_left h_right
  have hcovW : ∀ i, ∀ τ ≤ T,
      TendstoInMeasure P (fun n ω ↦ itoCovariation (H_n n i) 1 τ ω) atTop 0 := by
    intro i τ hτ
    have ht_one := tendstoInMeasure_itoCovariation_thetaPred_one
      hW hc hα_lo hα_hi hσ hσ' hβ0 hβ1 hσ'_hol hX_n hX hA_pred hA_ae (hts i) hτ
    refine ht_one.congr' ?_ (.of_forall fun _ ↦ rfl)
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ae_of_all P fun ω ↦ ?_⟩
    have hfun : (fun (s : ℝ≥0) (ω' : Ω) ↦ volterraKernel α (ts i : ℝ) (s : ℝ) * σ' (X s ω') *
        thetaPred n α (X_n n) (A_mod n) s ω') = H_n n i := by
      ext s ω'
      simp only [H_n, show 0 < n from hn, ↓reduceIte, volterraPredIntegrand_apply]
    rw [hfun]
  have h_ito := tendstoStablyKernel_vec_itoIntegral_of_covariation_tendsto
    hW hc hH_n T hS_m hS_psd hcov hcovW
  have h_congr_seq : TendstoStablyKernel
      (fun n ω ↦ WithLp.toLp 2 fun i : ι ↦
        tildeA1 hW α σ' X (A_mod n) (ts i) ω +
          tildeC hW n α σ' (X_n n) X (ts i) ω)
      atTop (fun ω ↦ multivariateGaussian 0 (S_reg ω)) (ℱ_nat T) P := by
    refine h_ito.congr' (fun n ↦ ?_) ?_
    · refine Measurable.aemeasurable ?_
      refine (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable.comp
        (Measurable.of_eval fun i ↦ ?_)
      have hA1 : Measurable (tildeA1 hW α σ' X (A_mod n) (ts i)) := by
        have h_eq : tildeA1 hW α σ' X (A_mod n) (ts i) =
            hW.itoIntegral (fun s ω' ↦ volterraKernel α (ts i : ℝ) (s : ℝ) *
              (σ' (X s ω') * A_mod n s ω')) (ts i) := by
          ext ω; rw [tildeA1_def]
        rw [h_eq]
        exact measurable_itoIntegral_always hW _ (ts i)
      have hC : Measurable (tildeC hW n α σ' (X_n n) X (ts i)) := by
        have h_eq : tildeC hW n α σ' (X_n n) X (ts i) = fun ω ↦
            (n : ℝ) ^ (α + 1 / 2) * hW.itoIntegral (fun s ω' ↦
              volterraKernel α (ts i : ℝ) (s : ℝ) *
                (σ' (X s ω') * (X_n n (etaLeft n s) ω' - X_n n s ω'))) (ts i) ω := by
          ext ω; rw [tildeC_def]
        rw [h_eq]
        exact measurable_const.mul (measurable_itoIntegral_always hW _ (ts i))
      exact hA1.add hC
    · refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
      have h_i : ∀ i : ι, (fun ω ↦ tildeA1 hW α σ' X (A_mod n) (ts i) ω +
            tildeC hW n α σ' (X_n n) X (ts i) ω) =ᵐ[P]
          fun ω ↦ hW.itoIntegral (H_n n i) T ω := by
        intro i
        have heq := tildeA1_add_tildeC_ae_eq_itoIntegral_volterraPredIntegrand
          hW hc hα_lo hα_hi hσ hσ' hX_n hX hA_pred hA_ae hn (hts i)
        have hH_eq : H_n n i = volterraPredIntegrand n α (ts i) σ' X (X_n n) (A_mod n) :=
          ite_eq_left_iff.mpr fun h' ↦ absurd hn h'
        rwa [hH_eq]
      filter_upwards [eventually_all.mpr h_i] with ω hω
      congr 1
      ext i
      exact (hω i).symm
  refine h_congr_seq.congr_kernel_ae
    (fun ω ↦ inferInstance) (fun s hs ↦ ?_) ?_
  · have h_raw_m : Measurable[ℱ_nat T] (prop1RawCov α ts σ' σ X_nat) :=
      measurable_prop1RawCov T α hts hσ'_m hσ.continuous.measurable hX_nat.stronglyPredictable
    have hm_gauss : @Measurable Ω (Measure (EuclideanSpace ℝ ι)) (ℱ_nat T) _
        fun ω ↦ multivariateGaussian 0 (prop1RawCov α ts σ' σ X_nat ω) :=
      @Measurable.comp Ω (EuclideanSpace ℝ ι × Matrix ι ι ℝ) (Measure (EuclideanSpace ℝ ι))
        (ℱ_nat T) _ _ _ _ measurable_multivariateGaussian
        (@Measurable.prodMk Ω (ℱ_nat T) (EuclideanSpace ℝ ι) (Matrix ι ι ℝ) _ _ _ _
          (@measurable_const (EuclideanSpace ℝ ι) Ω _ (ℱ_nat T) 0) h_raw_m)
    exact (@Measure.measurable_measure Ω (EuclideanSpace ℝ ι) (ℱ_nat T) _).mp hm_gauss s hs
  · filter_upwards [hS_ae_reg] with ω hω
    change multivariateGaussian 0 (S_reg ω) = multivariateGaussian 0 (prop1RawCov α ts σ' σ X_nat ω)
    rw [hω]

end Prop1

end Papers.arxiv_2203_02460
