module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Berk Bozkurt, Aditya Mahajan, Ashutosh
   Nayyar, Yi Ouyang, "Sub-optimality bounds for certainty equivalent policies in partially
   observed systems", arXiv:2602.02814, https://arxiv.org/abs/2602.02814. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_02814.Model

/-!
# Approximate Information States (AIS) and Sub-Optimality Bound (Theorem 3)

This module formalizes Section 4.2 of Bozkurt, Mahajan, Nayyar, and Ouyang (`arXiv:2602.02814`):

- **Lipschitz semi-norm helper `lipConst`**: real-valued Lipschitz constant
  `(MeasureTheory.lipENorm f).toReal` together with the Kantorovich–Rubinstein expectation-gap
  bound `abs_integral_sub_integral_le_lipConst_of_wassersteinEDist_one_le` (covering both finite
  Lipschitz functions and the `δ = 0` zero-Wasserstein degenerate case).
- **Definition 2 (`AISGenerator` and `IsAISGenerator`)**: an `(ε, δ)`-approximate information
  state generator `(σ^{AIS}, c^{AIS}, P^{AIS})` satisfying `(AP1)` (approximately sufficient for
  performance evaluation), `(AP2)` (approximately sufficient for predicting itself in `W_1`), and
  `(M)` (measurable selection for `M^{AIS}`).
- **Theorem 3 (`theorem_3_ais`)**: unconditional backward-induction proof that the AIS-optimal
  policy `μ^{AIS}_t(h_t) = π^{AIS}_t(σ^{AIS}_t(h_t))` satisfies
  `W^{P, μ^{AIS}}_t(h_t) - W^P_t(h_t) ≤ 2 α_t`, where
  `α_t = ε_t + ∑_{τ=t}^{T-2} [δ_τ Lip(V^{AIS}_{τ+1}) + ε_{τ+1}]`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2602_02814

universe u₁ u₂ u₃ u₄

/-! ### 1. Real-valued Lipschitz constant and Kantorovich–Rubinstein expectation bound -/

/-- The minimal real-valued Lipschitz constant `Lip(f) = (lipENorm f).toReal` of `f : Z → ℝ`
(`0` if `f` is not globally Lipschitz). -/
@[expose] def lipConst {Z : Type*} [PseudoMetricSpace Z] (f : Z → ℝ) : ℝ :=
  (MeasureTheory.lipENorm f).toReal

@[simp]
theorem lipConst_apply {Z : Type*} [PseudoMetricSpace Z] (f : Z → ℝ) :
    lipConst f = (MeasureTheory.lipENorm f).toReal := rfl

theorem lipConst_nonneg {Z : Type*} [PseudoMetricSpace Z] (f : Z → ℝ) :
    0 ≤ lipConst f :=
  ENNReal.toReal_nonneg

theorem lipConst_le_of_lipschitzWith {Z : Type*} [PseudoMetricSpace Z] {K : ℝ≥0} {f : Z → ℝ}
    (hf : LipschitzWith K f) :
    lipConst f ≤ K := by
  have h1 : MeasureTheory.lipENorm f ≤ K := MeasureTheory.lipENorm_le_coe.2 hf
  exact (ENNReal.toReal_mono ENNReal.coe_ne_top h1).trans_eq (ENNReal.coe_toReal K)

/-- Kantorovich–Rubinstein expectation bound in terms of `lipConst`: when `W_1(μ, ν) ≤ ofReal δ`
with `0 ≤ δ`, and either `δ = 0` or `lipENorm f ≠ ⊤`,
we have `|∫ f dμ - ∫ f dν| ≤ δ * lipConst f`. -/
theorem abs_integral_sub_integral_le_lipConst_of_wassersteinEDist_one_le
    {Z : Type*} [PseudoMetricSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {μ ν : Measure Z} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Z → ℝ} (hμ : Integrable f μ) (hν : Integrable f ν)
    {δ : ℝ} (hδ : 0 ≤ δ) (hW : TauCeti.wassersteinEDist 1 μ ν ≤ ENNReal.ofReal δ)
    (hfin : δ = 0 ∨ MeasureTheory.lipENorm f ≠ ⊤) :
    |∫ z, f z ∂μ - ∫ z, f z ∂ν| ≤ δ * lipConst f := by
  rcases hfin with rfl | htop
  · have hW0 : TauCeti.wassersteinEDist 1 μ ν = 0 :=
      nonpos_iff_eq_zero.1 (by simpa using hW)
    have hμν : μ = ν :=
      (TauCeti.wassersteinEDist_eq_zero_iff one_ne_zero ENNReal.one_ne_top μ ν).1 hW0
    subst hμν
    simp
  · have hLip : LipschitzWith (MeasureTheory.lipENorm f).toNNReal f :=
      MeasureTheory.lipschitzWith_toNNReal_of_lipENorm_ne_top htop
    have h1 := MeasureTheory.abs_integral_sub_integral_le_mul_of_wassersteinEDist_one_le
      hLip hμ hν hδ hW
    have hcoe : ((MeasureTheory.lipENorm f).toNNReal : ℝ) = lipConst f := by
      simp [lipConst, ENNReal.toReal]
    rw [hcoe] at h1
    linarith

/-! ### 2. Approximate Information State (AIS) generator (Definition 2) -/

/-- Candidate AIS-generator `(σ^{AIS}, c^{AIS}, P^{AIS})` over state representation space `Z`
(Definition 2, Section 4.2). -/
structure AISGenerator (Y : Type u₁) (A : Type u₂) (Z : Type u₃)
    [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace Z] where
  /-- Time horizon `T : ℕ`. -/
  horizon : ℕ
  /-- History compression functions `σ^{AIS}_t : H_t → Z`. -/
  compress : (t : ℕ) → History Y A t → Z
  /-- Measurability of `σ^{AIS}_t`. -/
  compressMeasurable : ∀ t : ℕ, Measurable (compress t)
  /-- Approximate per-step cost functions `c^{AIS}_t : Z × A → ℝ`. -/
  cost : ℕ → Z → A → ℝ
  /-- Joint measurability of `c^{AIS}_t`. -/
  costMeasurable : ∀ t : ℕ, Measurable (fun p : Z × A ↦ cost t p.1 p.2)
  /-- Uniform upper bound on `|c^{AIS}_t(z, a)|`. -/
  costBound : ℝ
  /-- Non-negativity of `costBound`. -/
  costBound_nonneg : 0 ≤ costBound
  /-- Uniform boundedness `|c^{AIS}_t(z, a)| ≤ costBound` for `t < T`. -/
  cost_abs_le : ∀ t < horizon, ∀ z a, |cost t z a| ≤ costBound
  /-- Approximate dynamics kernels `P^{AIS}_t : Z × A → Δ(Z)`. -/
  kernel : ℕ → Kernel (Z × A) Z
  /-- Each approximate dynamics kernel is a Markov kernel. -/
  isMarkovKernel : ∀ t : ℕ, IsMarkovKernel (kernel t)

instance instIsMarkovKernelAISGenerator {Y : Type u₁} {A : Type u₂} {Z : Type u₃}
    [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace Z]
    (G : AISGenerator Y A Z) (t : ℕ) : IsMarkovKernel (G.kernel t) :=
  G.isMarkovKernel t

/-- Approximate MDP `M^{AIS} = ⟨Z, A, {P^{AIS}_t}, {c^{AIS}_t}, T⟩` induced by `G`. -/
@[expose] def AISGenerator.toMDP {Y : Type u₁} {A : Type u₂} {Z : Type u₃}
    [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace Z]
    (G : AISGenerator Y A Z) : MDPModel Z A where
  horizon := G.horizon
  kernel := G.kernel
  isMarkovKernel := G.isMarkovKernel
  cost := G.cost
  costMeasurable := G.costMeasurable
  costBound := G.costBound
  costBound_nonneg := G.costBound_nonneg
  cost_abs_le := G.cost_abs_le

section AISTheory

variable {S : Type u₁} {Y : Type u₂} {A : Type u₃} {Z : Type u₄}
  [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
  [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
  [MeasurableSpace A]
  [PseudoMetricSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]

/-- One-step true predictive distribution `ν_t(· | h_t, a_t) ∈ Δ(Z)` of
`Z_{t+1} = σ^{AIS}_{t+1}(H_{t+1})` given `(h_t, a_t)` (eq. 780). -/
@[expose] def aisNextDist (P : POMDPModel S Y A) (G : AISGenerator Y A Z) (t : ℕ)
    (h : History Y A t) (a : A) : Measure Z :=
  (predObsBelief P t (h, a)).map (fun y' ↦ G.compress (t + 1) (History.step h a y'))

instance instIsProbabilityMeasureAISNextDist (P : POMDPModel S Y A) (G : AISGenerator Y A Z)
    (t : ℕ) (h : History Y A t) (a : A) : IsProbabilityMeasure (aisNextDist P G t h a) := by
  have hf : Measurable (fun y' : Y ↦ G.compress (t + 1) (History.step h a y')) :=
    (G.compressMeasurable (t + 1)).comp
      ((measurable_historyStep t).comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  exact ⟨by
    rw [aisNextDist, Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- **Definition 2 (`(ε, δ)`-Approximate Information State generator, Section 4.2).**
`G` is an `(ε, δ)`-AIS generator for POMDP `P` if:
- `(AP1)`: `|𝔼[c_t(S_t, a) | h_t] - c^{AIS}_t(σ^{AIS}_t(h_t), a)| ≤ ε_t`,
- `(AP2)`: `W_1(ν_t(· | h_t, a), P^{AIS}_t(· | σ^{AIS}_t(h_t), a)) ≤ δ_t`,
- `(M)`: `M^{AIS}` satisfies measurable selection. -/
structure IsAISGenerator (P : POMDPModel S Y A) (G : AISGenerator Y A Z)
    (ε δ : ℕ → ℝ) : Prop where
  /-- Horizon compatibility. -/
  horizon_eq : G.horizon = P.horizon
  /-- Non-negativity of `ε_t`. -/
  eps_nonneg : ∀ t < P.horizon, 0 ≤ ε t
  /-- Non-negativity of `δ_t`. -/
  delta_nonneg : ∀ t, t + 1 < P.horizon → 0 ≤ δ t
  /-- `(AP1)`: approximate sufficiency for performance evaluation. -/
  ap1 : ∀ t < P.horizon, ∀ (h : History Y A t) (a : A),
    |condExpState P t (fun s ↦ P.cost t s a) h - G.cost t (G.compress t h) a| ≤ ε t
  /-- `(AP2)`: approximate sufficiency for predicting the next AIS in Wasserstein-1 distance. -/
  ap2 : ∀ t, t + 1 < P.horizon → ∀ (h : History Y A t) (a : A),
    TauCeti.wassersteinEDist 1 (aisNextDist P G t h a) (G.kernel t (G.compress t h, a)) ≤
      ENNReal.ofReal (δ t)
  /-- `(M)`: measurable selection for `M^{AIS}`. -/
  measurableSelection : SatisfiesMeasurableSelection G.toMDP

/-- Optimal value functions `{V^{AIS}_t}` of the approximate MDP `M^{AIS}` (eq. 794). -/
@[expose] def aisOptimalValue [Nonempty A] (P : POMDPModel S Y A) (G : AISGenerator Y A Z)
    {ε δ : ℕ → ℝ} (hAIS : IsAISGenerator P G ε δ) (t : ℕ) (z : Z) : ℝ :=
  mdpOptimalValue G.toMDP hAIS.measurableSelection t z

/-- Optimal Markov policy `{π^{AIS}_t}` of the approximate MDP `M^{AIS}`. -/
@[expose] def aisOptimalPolicy [Nonempty A] (P : POMDPModel S Y A) (G : AISGenerator Y A Z)
    {ε δ : ℕ → ℝ} (hAIS : IsAISGenerator P G ε δ) (t : ℕ) (z : Z) : A :=
  mdpOptimalPolicy G.toMDP hAIS.measurableSelection t z

/-- History-dependent POMDP policy `μ^{AIS}_t(h_t) = π^{AIS}_t(σ^{AIS}_t(h_t))` induced by an
AIS generator (Theorem 3, eq. 805). -/
@[expose] def aisPolicy [Nonempty A] (P : POMDPModel S Y A) (G : AISGenerator Y A Z)
    {ε δ : ℕ → ℝ} (hAIS : IsAISGenerator P G ε δ) (t : ℕ) (h : History Y A t) : A :=
  aisOptimalPolicy P G hAIS t (G.compress t h)

omit [Nonempty Y] [PolishSpace Z] [BorelSpace Z] in
theorem measurable_aisPolicy [Nonempty A] (P : POMDPModel S Y A) (G : AISGenerator Y A Z)
    {ε δ : ℕ → ℝ} (hAIS : IsAISGenerator P G ε δ) :
    MeasurableHistoryPolicy (aisPolicy P G hAIS) := fun t ↦
  (measurable_mdpOptimalPolicy G.toMDP hAIS.measurableSelection t).comp (G.compressMeasurable t)

/-- Sub-optimality bound sequence `α_t = ε_t + ∑_{τ=t}^{T-2} [δ_τ Lip(V_{τ+1}) + ε_{τ+1}]`
(eq. 814). -/
def aisBound (T : ℕ) (ε δ : ℕ → ℝ) (V : ℕ → Z → ℝ) (t : ℕ) : ℝ :=
  if t < T then
    ε t + ∑ τ ∈ Finset.Ico t (T - 1), (δ τ * lipConst (V (τ + 1)) + ε (τ + 1))
  else
    0

omit [StandardBorelSpace S] [Nonempty S] [StandardBorelSpace Y] [Nonempty Y]
  [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z] in
theorem aisBound_of_lt {T : ℕ} (ε δ : ℕ → ℝ) (V : ℕ → Z → ℝ) {t : ℕ} (ht : t < T) :
    aisBound T ε δ V t =
      ε t + ∑ τ ∈ Finset.Ico t (T - 1), (δ τ * lipConst (V (τ + 1)) + ε (τ + 1)) := by
  simp [aisBound, ht]

omit [StandardBorelSpace S] [Nonempty S] [StandardBorelSpace Y] [Nonempty Y]
  [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z] in
theorem aisBound_last {T : ℕ} (ε δ : ℕ → ℝ) (V : ℕ → Z → ℝ) {t : ℕ} (ht : t + 1 = T) :
    aisBound T ε δ V t = ε t := by
  have htT : t < T := by omega
  have hsub : T - 1 = t := by omega
  simp [aisBound, htT, hsub]

omit [StandardBorelSpace S] [Nonempty S] [StandardBorelSpace Y] [Nonempty Y]
  [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z] in
theorem aisBound_step {T : ℕ} (ε δ : ℕ → ℝ) (V : ℕ → Z → ℝ) {t : ℕ} (ht : t + 1 < T) :
    aisBound T ε δ V t =
      ε t + δ t * lipConst (V (t + 1)) + aisBound T ε δ V (t + 1) := by
  have htT : t < T := by omega
  have ht1T : t + 1 < T := ht
  have ht_sub : t < T - 1 := by omega
  simp only [aisBound, htT, ht1T, ↓reduceIte]
  rw [Finset.sum_eq_sum_Ico_succ_bot ht_sub]
  ring

omit [Nonempty Y] in
/-- **Backward-induction upper and lower value approximation bounds for AIS (Theorem 3 core).**
For every stage `t < T` with `T - t = k + 1`:
1. `W^{P, μ^{AIS}}_t(h_t) - V^{AIS}_t(σ^{AIS}_t(h_t)) ≤ α_t`, and
2. `V^{AIS}_t(σ^{AIS}_t(h_t)) - W^{P, μ}_t(h_t) ≤ α_t` for every measurable policy `μ`. -/
theorem ais_induction_bounds [Nonempty A] (P : POMDPModel S Y A) (G : AISGenerator Y A Z)
    {ε δ : ℕ → ℝ} (hAIS : IsAISGenerator P G ε δ)
    (hfin : ∀ τ, τ + 1 < P.horizon →
      δ τ = 0 ∨ MeasureTheory.lipENorm (aisOptimalValue P G hAIS (τ + 1)) ≠ ⊤) :
    ∀ (k t : ℕ), t < P.horizon → P.horizon - t = k + 1 → ∀ (h : History Y A t),
      (pomdpPolicyValue P (aisPolicy P G hAIS) t h -
        aisOptimalValue P G hAIS t (G.compress t h) ≤
          aisBound P.horizon ε δ (aisOptimalValue P G hAIS) t) ∧
      (∀ (μ : HistoryPolicy Y A), MeasurableHistoryPolicy μ →
        aisOptimalValue P G hAIS t (G.compress t h) - pomdpPolicyValue P μ t h ≤
          aisBound P.horizon ε δ (aisOptimalValue P G hAIS) t)
  | 0, t, ht, hkt, h => by
    have hlast : t + 1 = P.horizon := by omega
    have hlast_M : t + 1 = G.toMDP.horizon := hlast.trans hAIS.horizon_eq.symm
    have ht_G : t < G.toMDP.horizon := by omega
    have hα : aisBound P.horizon ε δ (aisOptimalValue P G hAIS) t = ε t :=
      aisBound_last ε δ (aisOptimalValue P G hAIS) hlast
    rw [hα]
    refine ⟨?_, ?_⟩
    · rw [pomdpPolicyValue_eq P (aisPolicy P G hAIS) ht h]
      simp only [pomdpPolicyValue_eq_zero P _ hlast.ge, integral_zero, add_zero]
      have hbell := mdpOptimalValue_eq_bellman G.toMDP hAIS.measurableSelection ht_G
        (G.compress t h)
      have hv_hor : mdpOptimalValue G.toMDP hAIS.measurableSelection (t + 1) = fun _ ↦ 0 := by
        funext z'
        rw [hlast_M, mdpOptimalValue_horizon]
      change condExpState P t (fun s ↦ P.cost t s (aisPolicy P G hAIS t h)) h -
          mdpOptimalValue G.toMDP hAIS.measurableSelection t (G.compress t h) ≤ ε t
      rw [hbell, hv_hor]
      simp only [integral_zero, add_zero]
      exact (abs_le.1 (hAIS.ap1 t ht h (aisPolicy P G hAIS t h))).2
    · intro μ _
      rw [pomdpPolicyValue_eq P μ ht h]
      simp only [pomdpPolicyValue_eq_zero P _ hlast.ge, integral_zero, add_zero]
      have hbell := mdpOptimalValue_le_bellman G.toMDP hAIS.measurableSelection ht_G
        (G.compress t h) (μ t h)
      have hv_hor : mdpOptimalValue G.toMDP hAIS.measurableSelection (t + 1) = fun _ ↦ 0 := by
        funext z'
        rw [hlast_M, mdpOptimalValue_horizon]
      change mdpOptimalValue G.toMDP hAIS.measurableSelection t (G.compress t h) -
          condExpState P t (fun s ↦ P.cost t s (μ t h)) h ≤ ε t
      rw [hv_hor] at hbell
      simp only [integral_zero, add_zero] at hbell
      have hap1 := (abs_le.1 (hAIS.ap1 t ht h (μ t h))).1
      have hcost_eq : G.toMDP.cost t (G.compress t h) (μ t h) = G.cost t (G.compress t h) (μ t h) :=
        rfl
      linarith
  | k + 1, t, ht, hkt, h => by
    have ht1 : t + 1 < P.horizon := by omega
    have hkt1 : P.horizon - (t + 1) = k + 1 := by omega
    have ht_G : t < G.horizon := by rw [hAIS.horizon_eq]; exact ht
    have hα := aisBound_step ε δ (aisOptimalValue P G hAIS) ht1
    rw [hα]
    have hV_meas : Measurable (aisOptimalValue P G hAIS (t + 1)) :=
      measurable_mdpOptimalValue G.toMDP hAIS.measurableSelection (t + 1)
    have hV_bdd : ∀ z', |aisOptimalValue P G hAIS (t + 1) z'| ≤
        ((G.horizon - (t + 1) : ℕ) : ℝ) * G.costBound :=
      abs_mdpOptimalValue_le G.toMDP hAIS.measurableSelection (t + 1)
    have hstep_y : Measurable
        (fun y' : Y ↦ G.compress (t + 1) (History.step h (aisPolicy P G hAIS t h) y')) :=
      (G.compressMeasurable (t + 1)).comp
        ((measurable_historyStep t).comp
          (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
    have hkr_for_action : ∀ a : A,
        |∫ y', aisOptimalValue P G hAIS (t + 1) (G.compress (t + 1) (History.step h a y'))
            ∂predObsBelief P t (h, a) -
          ∫ z', aisOptimalValue P G hAIS (t + 1) z' ∂G.kernel t (G.compress t h, a)| ≤
        δ t * lipConst (aisOptimalValue P G hAIS (t + 1)) := by
      intro a
      have hf_a : Measurable (fun y' : Y ↦ G.compress (t + 1) (History.step h a y')) :=
        (G.compressMeasurable (t + 1)).comp
          ((measurable_historyStep t).comp
            (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
      have hint_map : ∫ z', aisOptimalValue P G hAIS (t + 1) z' ∂aisNextDist P G t h a =
          ∫ y', aisOptimalValue P G hAIS (t + 1) (G.compress (t + 1) (History.step h a y'))
            ∂predObsBelief P t (h, a) :=
        integral_map hf_a.aemeasurable hV_meas.aestronglyMeasurable
      rw [← hint_map]
      have hint1 : Integrable (aisOptimalValue P G hAIS (t + 1)) (aisNextDist P G t h a) :=
        Integrable.of_bound hV_meas.aestronglyMeasurable
          (((G.horizon - (t + 1) : ℕ) : ℝ) * G.costBound)
          (.of_forall fun z' ↦ by rw [Real.norm_eq_abs]; exact hV_bdd z')
      have hint2 : Integrable (aisOptimalValue P G hAIS (t + 1)) (G.kernel t (G.compress t h, a)) :=
        Integrable.of_bound hV_meas.aestronglyMeasurable
          (((G.horizon - (t + 1) : ℕ) : ℝ) * G.costBound)
          (.of_forall fun z' ↦ by rw [Real.norm_eq_abs]; exact hV_bdd z')
      exact abs_integral_sub_integral_le_lipConst_of_wassersteinEDist_one_le
        hint1 hint2 (hAIS.delta_nonneg t ht1) (hAIS.ap2 t ht1 h a) (hfin t ht1)
    refine ⟨?_, ?_⟩
    · set a := aisPolicy P G hAIS t h
      rw [pomdpPolicyValue_eq P (aisPolicy P G hAIS) ht h]
      have hbell := mdpOptimalValue_eq_bellman G.toMDP hAIS.measurableSelection ht_G
        (G.compress t h)
      change condExpState P t (fun s ↦ P.cost t s a) h +
          ∫ y', pomdpPolicyValue P (aisPolicy P G hAIS) (t + 1) (History.step h a y')
            ∂predObsBelief P t (h, a) -
          mdpOptimalValue G.toMDP hAIS.measurableSelection t (G.compress t h) ≤
        ε t + δ t * lipConst (aisOptimalValue P G hAIS (t + 1)) +
          aisBound P.horizon ε δ (aisOptimalValue P G hAIS) (t + 1)
      rw [hbell]
      dsimp only [AISGenerator.toMDP]
      have hc_le := (abs_le.1 (hAIS.ap1 t ht h a)).2
      have hkr_le := (abs_le.1 (hkr_for_action a)).2
      have hint_w : Integrable
          (fun y' ↦ pomdpPolicyValue P (aisPolicy P G hAIS) (t + 1) (History.step h a y'))
          (predObsBelief P t (h, a)) :=
        Integrable.of_bound
          ((measurable_pomdpPolicyValue P (measurable_aisPolicy P G hAIS) ht1.le).comp
            ((measurable_historyStep t).comp
              (measurable_const.prodMk
                (measurable_const.prodMk measurable_id)))).aestronglyMeasurable
          (((P.horizon - (t + 1) : ℕ) : ℝ) * P.costBound)
          (.of_forall fun y' ↦ by
            rw [Real.norm_eq_abs]
            exact abs_pomdpPolicyValue_le P (measurable_aisPolicy P G hAIS) ht1.le _)
      have hint_v : Integrable
          (fun y' ↦ aisOptimalValue P G hAIS (t + 1) (G.compress (t + 1) (History.step h a y')))
          (predObsBelief P t (h, a)) :=
        Integrable.of_bound (hV_meas.comp hstep_y).aestronglyMeasurable
          (((G.horizon - (t + 1) : ℕ) : ℝ) * G.costBound)
          (.of_forall fun y' ↦ by rw [Real.norm_eq_abs]; exact hV_bdd _)
      have hfuture :
          ∫ y', pomdpPolicyValue P (aisPolicy P G hAIS) (t + 1) (History.step h a y')
              ∂predObsBelief P t (h, a) -
            ∫ y', aisOptimalValue P G hAIS (t + 1) (G.compress (t + 1) (History.step h a y'))
              ∂predObsBelief P t (h, a) ≤
          aisBound P.horizon ε δ (aisOptimalValue P G hAIS) (t + 1) := by
        rw [← integral_sub hint_w hint_v]
        calc ∫ y', (pomdpPolicyValue P (aisPolicy P G hAIS) (t + 1) (History.step h a y') -
              aisOptimalValue P G hAIS (t + 1) (G.compress (t + 1) (History.step h a y')))
              ∂predObsBelief P t (h, a)
            ≤ ∫ _ : Y, aisBound P.horizon ε δ (aisOptimalValue P G hAIS) (t + 1)
                ∂predObsBelief P t (h, a) :=
              integral_mono (hint_w.sub hint_v) (integrable_const _) fun y' ↦
                (ais_induction_bounds P G hAIS hfin k (t + 1) ht1 hkt1 (History.step h a y')).1
          _ = aisBound P.horizon ε δ (aisOptimalValue P G hAIS) (t + 1) := by simp
      change condExpState P t (fun s ↦ P.cost t s a) h +
          ∫ y', pomdpPolicyValue P (aisPolicy P G hAIS) (t + 1) (History.step h a y')
            ∂predObsBelief P t (h, a) -
          (G.cost t (G.compress t h) a +
            ∫ z', aisOptimalValue P G hAIS (t + 1) z' ∂G.kernel t (G.compress t h, a)) ≤ _
      linarith
    · intro μ hμ
      set a := μ t h
      rw [pomdpPolicyValue_eq P μ ht h]
      have hbell := mdpOptimalValue_le_bellman G.toMDP hAIS.measurableSelection ht_G
        (G.compress t h) a
      dsimp only [AISGenerator.toMDP] at hbell
      have hc_le := (abs_le.1 (hAIS.ap1 t ht h a)).1
      have hkr_le := (abs_le.1 (hkr_for_action a)).1
      have hstep_a : Measurable (fun y' : Y ↦ History.step h a y') :=
        (measurable_historyStep t).comp
          (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      have hint_w : Integrable
          (fun y' ↦ pomdpPolicyValue P μ (t + 1) (History.step h a y'))
          (predObsBelief P t (h, a)) :=
        Integrable.of_bound
          ((measurable_pomdpPolicyValue P hμ ht1.le).comp hstep_a).aestronglyMeasurable
          (((P.horizon - (t + 1) : ℕ) : ℝ) * P.costBound)
          (.of_forall fun y' ↦ by
            rw [Real.norm_eq_abs]; exact abs_pomdpPolicyValue_le P hμ ht1.le _)
      have hint_v : Integrable
          (fun y' ↦ aisOptimalValue P G hAIS (t + 1) (G.compress (t + 1) (History.step h a y')))
          (predObsBelief P t (h, a)) :=
        Integrable.of_bound
          (hV_meas.comp ((G.compressMeasurable (t + 1)).comp hstep_a)).aestronglyMeasurable
          (((G.horizon - (t + 1) : ℕ) : ℝ) * G.costBound)
          (.of_forall fun y' ↦ by rw [Real.norm_eq_abs]; exact hV_bdd _)
      have hfuture :
          ∫ y', aisOptimalValue P G hAIS (t + 1) (G.compress (t + 1) (History.step h a y'))
              ∂predObsBelief P t (h, a) -
            ∫ y', pomdpPolicyValue P μ (t + 1) (History.step h a y')
              ∂predObsBelief P t (h, a) ≤
          aisBound P.horizon ε δ (aisOptimalValue P G hAIS) (t + 1) := by
        rw [← integral_sub hint_v hint_w]
        calc ∫ y', (aisOptimalValue P G hAIS (t + 1) (G.compress (t + 1) (History.step h a y')) -
              pomdpPolicyValue P μ (t + 1) (History.step h a y'))
              ∂predObsBelief P t (h, a)
            ≤ ∫ _ : Y, aisBound P.horizon ε δ (aisOptimalValue P G hAIS) (t + 1)
                ∂predObsBelief P t (h, a) :=
              integral_mono (hint_v.sub hint_w) (integrable_const _) fun y' ↦
                (ais_induction_bounds P G hAIS hfin k (t + 1) ht1 hkt1 (History.step h a y')).2 μ hμ
          _ = aisBound P.horizon ε δ (aisOptimalValue P G hAIS) (t + 1) := by simp
      change aisOptimalValue P G hAIS t (G.compress t h) -
          (condExpState P t (fun s ↦ P.cost t s a) h +
            ∫ y', pomdpPolicyValue P μ (t + 1) (History.step h a y')
              ∂predObsBelief P t (h, a)) ≤ _
      change aisOptimalValue P G hAIS t (G.compress t h) ≤
        G.cost t (G.compress t h) a +
          ∫ z', aisOptimalValue P G hAIS (t + 1) z' ∂G.kernel t (G.compress t h, a) at hbell
      linarith

omit [Nonempty Y] in
/-- **Theorem 3 (`thm:AIS`, Section 4.2).**
For any `(ε, δ)`-AIS generator `G = (σ^{AIS}, c^{AIS}, P^{AIS})` on a Polish Borel space `Z`
such that `δ_τ = 0` or `Lip(V^{AIS}_{τ+1}) < ∞` at every future stage `τ`, the AIS-optimal
policy `μ^{AIS}_t(h_t) = π^{AIS}_t(σ^{AIS}_t(h_t))` satisfies
`W^{P, μ^{AIS}}_t(h_t) - W^P_t(h_t) ≤ 2 α_t` for every `t < T` and every history `h_t`. -/
theorem theorem_3_ais [Nonempty A] (P : POMDPModel S Y A) (G : AISGenerator Y A Z)
    {ε δ : ℕ → ℝ} (hAIS : IsAISGenerator P G ε δ)
    (hfin : ∀ τ, τ + 1 < P.horizon →
      δ τ = 0 ∨ MeasureTheory.lipENorm (aisOptimalValue P G hAIS (τ + 1)) ≠ ⊤)
    {t : ℕ} (ht : t < P.horizon) (h : History Y A t) :
    pomdpPolicyValue P (aisPolicy P G hAIS) t h - pomdpOptimalValue P t h ≤
      2 * aisBound P.horizon ε δ (aisOptimalValue P G hAIS) t := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, P.horizon - t = k + 1 := ⟨P.horizon - t - 1, by omega⟩
  obtain ⟨hup, hlow⟩ := ais_induction_bounds P G hAIS hfin k t ht hk h
  have hopt : aisOptimalValue P G hAIS t (G.compress t h) -
      aisBound P.horizon ε δ (aisOptimalValue P G hAIS) t ≤ pomdpOptimalValue P t h := by
    refine le_pomdpOptimalValue P t h fun μ hμ ↦ ?_
    linarith [hlow μ hμ]
  linarith

end AISTheory

end Papers.arxiv_2602_02814
