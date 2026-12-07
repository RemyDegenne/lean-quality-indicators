module

public import PaperLib.Probability.RandomMatrixUniversality.AiryDiscreteEmbed

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Grid Sampling and Discrete IMS Localization for the Stochastic Airy Operator

Provides the two remaining deterministic tools connecting `AiryFormSpace` and the discrete coupled
tridiagonal quadratic form:

* `ProbabilityTheory.airyGridSample` and `ProbabilityTheory.norm_airyDiscreteEmbed_sample_sub_le`:
  grid sampling of compactly supported piecewise-linear functions in `AiryFormSpace` with `O(√h)`
  convergence in `AiryFormSpace` norm (for the upper-bound half of the eigenvalue limit).
* `ProbabilityTheory.imsCutoffVec`, `ProbabilityTheory.imsTailVec`, and
  `ProbabilityTheory.airyDetForm_add_wienerForm_ims_le`: discrete cosine/sine IMS localization on
  `[k_L, k_{L+1})` (for the lower-bound half of the eigenvalue limit).
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace BigOperators

namespace ProbabilityTheory

/-! ### Piecewise-linear grid sampling and `AiryFormSpace` convergence -/

/-- Grid sampling `u_i = √h * ψ((i + 1) * h)` for `i < M`, `0` for `i ≥ M`. -/
def airyGridSample (N : ℕ) (M : ℕ) (ψ : AiryFormSpace) : Fin N → ℝ :=
  fun i ↦ if i.val < M then Real.sqrt (airyMesh N) * airyEval ψ (((i.val + 1 : ℕ) : ℝ) * airyMesh N)
    else 0

/-- Definitional expansion of `ProbabilityTheory.airyGridSample`. -/
theorem airyGridSample_def (N : ℕ) (M : ℕ) (ψ : AiryFormSpace) (i : Fin N) :
    airyGridSample N M ψ i =
      if i.val < M then Real.sqrt (airyMesh N) * airyEval ψ (((i.val + 1 : ℕ) : ℝ) * airyMesh N)
      else 0 := by rfl

@[simp]
theorem airyGridSample_zero (N M : ℕ) : airyGridSample N M 0 = 0 := by
  ext i
  rw [airyGridSample_def, Pi.zero_apply]
  have h0x : (0 : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) * airyMesh N := by
    have hh : 0 ≤ airyMesh N := by rw [airyMesh_def]; positivity
    exact mul_nonneg (Nat.cast_nonneg _) hh
  have h0 : airyEval 0 (((i.val + 1 : ℕ) : ℝ) * airyMesh N) = 0 := by
    have h := map_zero (airyEvalCLM h0x)
    rwa [airyEvalCLM_apply h0x] at h
  rw [h0, mul_zero]; split_ifs <;> rfl

theorem airyGridSample_of_ge {N M : ℕ} (ψ : AiryFormSpace) {j : Fin N} (hj : M ≤ j.val) :
    airyGridSample N M ψ j = 0 := by
  rw [airyGridSample_def, ite_eq_right (not_lt.mpr hj)]

theorem airyGridSample_add (N M : ℕ) (ψ₁ ψ₂ : AiryFormSpace) :
    airyGridSample N M (ψ₁ + ψ₂) = airyGridSample N M ψ₁ + airyGridSample N M ψ₂ := by
  ext i
  simp only [airyGridSample_def, Pi.add_apply]
  split_ifs with hi
  · have h0 : (0 : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) * airyMesh N := by
      have hh : 0 ≤ airyMesh N := by rw [airyMesh_def]; positivity
      exact mul_nonneg (Nat.cast_nonneg _) hh
    have hev : airyEval (ψ₁ + ψ₂) (((i.val + 1 : ℕ) : ℝ) * airyMesh N) =
        airyEval ψ₁ (((i.val + 1 : ℕ) : ℝ) * airyMesh N) +
        airyEval ψ₂ (((i.val + 1 : ℕ) : ℝ) * airyMesh N) := by
      have h := map_add (airyEvalCLM h0) ψ₁ ψ₂
      rwa [airyEvalCLM_apply h0, airyEvalCLM_apply h0, airyEvalCLM_apply h0] at h
    rw [hev, mul_add]
  · ring

theorem airyGridSample_smul (N M : ℕ) (c : ℝ) (ψ : AiryFormSpace) :
    airyGridSample N M (c • ψ) = c • airyGridSample N M ψ := by
  ext i
  simp only [airyGridSample_def, Pi.smul_apply, smul_eq_mul]
  split_ifs with hi
  · have h0 : (0 : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) * airyMesh N := by
      have hh : 0 ≤ airyMesh N := by rw [airyMesh_def]; positivity
      exact mul_nonneg (Nat.cast_nonneg _) hh
    have hev : airyEval (c • ψ) (((i.val + 1 : ℕ) : ℝ) * airyMesh N) =
        c * airyEval ψ (((i.val + 1 : ℕ) : ℝ) * airyMesh N) := by
      have h := map_smul (airyEvalCLM h0) c ψ
      rwa [airyEvalCLM_apply h0, airyEvalCLM_apply h0, smul_eq_mul] at h
    rw [hev]; ring
  · ring

/-- Grid-sampled piecewise-linear interpolation of a compactly supported piecewise-linear
function `ψ ∈ AiryFormSpace` converges to `ψ` in `AiryFormSpace` norm at rate `O(√h)`. -/
theorem norm_airyDiscreteEmbed_sample_sub_le {N : ℕ} (hN : 1 ≤ N) {M L K : ℕ}
    (hK : 0 < K) (hM : M ≤ N - 1) (hLM : (L : ℝ) ≤ (M : ℝ) * airyMesh N)
    {R M_c : ℝ} (hR : ((M + 1 : ℕ) : ℝ) * airyMesh N ≤ R) (hMc : 0 ≤ M_c)
    {ψ : AiryFormSpace} {c : Fin (L * K) → ℝ} (hc : ∀ m, |c m| ≤ M_c)
    (hψ_zero : ∀ x ≥ (L : ℝ), airyEval ψ x = 0)
    (hψ_deriv : (airyDeriv ψ : ℝ → ℝ) =ᵐ[airyMeasure] fun x ↦
      ∑ m : Fin (L * K), c m *
        Set.indicator (Ioc ((m.val : ℝ) / K) (((m.val + 1 : ℕ) : ℝ) / K)) (fun _ ↦ 1) x) :
    ‖airyDiscreteEmbed N hN M (airyGridSample N M ψ) - ψ‖ ^ 2 ≤
      (1 + R ^ 2 * (1 + R)) * ((L * K + 1 : ℕ) : ℝ) * (2 * M_c) ^ 2 * airyMesh N := by
  have hh := airyMesh_pos hN
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  set h := airyMesh N
  set u := airyGridSample N M ψ
  set φ := airyDiscreteEmbed N hN M u
  set Lh : ℝ := ((M + 1 : ℕ) : ℝ) * h
  have hLh_nn : 0 ≤ Lh := by positivity
  have hL_le_Lh : (L : ℝ) ≤ Lh := hLM.trans (by dsimp only [Lh]; push_cast; nlinarith only [hh])
  have hR_nn : 0 ≤ R := hLh_nn.trans hR
  -- Step 1: Node values match `airyEval ψ (k * h)` for all `k ≤ M + 1`.
  have hnode : ∀ k ≤ M + 1, airyDiscreteNode N M u k = airyEval ψ ((k : ℝ) * h) := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0; simp
    · by_cases hkM : k ≤ M
      · have hiM : k - 1 < M := by omega
        have hiN : k - 1 < N := by omega
        have hk_eq : k = (k - 1) + 1 := by omega
        conv_lhs => rw [hk_eq]
        rw [airyDiscreteNode_succ hiM hiN u]
        dsimp only [u]
        rw [airyGridSample_def, ite_eq_left hiM]
        have hsqrt_ne : Real.sqrt h ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
        rw [← mul_assoc, inv_mul_cancel₀ hsqrt_ne, one_mul, ← hk_eq]
      · have hk1 : k = M + 1 := by omega
        rw [hk1, airyDiscreteNode_of_gt (Nat.lt_succ_self M) u, hψ_zero _ hL_le_Lh]
  -- Step 2: Pointwise bound on step derivative `g_ψ`.
  let gψ : ℝ → ℝ := fun x ↦ ∑ m : Fin (L * K), c m *
    Set.indicator (Ioc ((m.val : ℝ) / K) (((m.val + 1 : ℕ) : ℝ) / K)) (fun _ ↦ 1) x
  have hgψ_abs : ∀ x : ℝ, |gψ x| ≤ M_c := fun x ↦ by
    by_cases hex : ∃ m : Fin (L * K), x ∈ Ioc ((m.val : ℝ) / K) (((m.val + 1 : ℕ) : ℝ) / K)
    · obtain ⟨m, hm⟩ := hex
      have hval : gψ x = c m := by
        dsimp only [gψ]; rw [Finset.sum_eq_single m]
        · rw [Set.indicator_of_mem hm, mul_one]
        · intro j _ hjm
          refine mul_eq_zero_of_right _ (Set.indicator_of_notMem (fun hjx ↦ ?_) _)
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjm) with hlt | hgt
          · have hle : ((j.val + 1 : ℕ) : ℝ) / K ≤ (m.val : ℝ) / K :=
              div_le_div_of_nonneg_right (by exact_mod_cast hlt) hKpos.le
            linarith only [hm.1, hjx.2, hle]
          · have hle : ((m.val + 1 : ℕ) : ℝ) / K ≤ (j.val : ℝ) / K :=
              div_le_div_of_nonneg_right (by exact_mod_cast hgt) hKpos.le
            linarith only [hm.2, hjx.1, hle]
        · intro h; exact absurd (Finset.mem_univ m) h
      rw [hval]; exact hc m
    · push Not at hex
      have hval : gψ x = 0 := Finset.sum_eq_zero fun m _ ↦ by
        rw [Set.indicator_of_notMem (hex m), mul_zero]
      rw [hval, abs_zero]; exact hMc
  have hgψ_zero_gt : ∀ x : ℝ, (L : ℝ) < x → gψ x = 0 := fun x hx ↦
    Finset.sum_eq_zero fun m _ ↦ by
      have hle : ((m.val + 1 : ℕ) : ℝ) / K ≤ (L : ℝ) := by
        rw [div_le_iff₀ hKpos]; exact_mod_cast Nat.succ_le_of_lt m.isLt
      exact mul_eq_zero_of_right _
        (Set.indicator_of_notMem (fun hm ↦ by linarith only [hx, hm.2, hle]) _)
  -- Step 3: Slope of `φ` is the exact average of `airyDeriv ψ` on `(k * h, (k + 1) * h]`.
  have hslope_eq : ∀ k ≤ M, airyDiscreteSlope N M u k =
      h⁻¹ * ∫ t in Ioc ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h), gψ t := by
    intro k hk
    rw [airyDiscreteSlope_def, hnode (k + 1) (Nat.succ_le_succ hk), hnode k (Nat.le_succ_of_le hk)]
    congr 1
    have h0k : (0 : ℝ) ≤ (k : ℝ) * h := by positivity
    have hkk : (k : ℝ) * h ≤ ((k + 1 : ℕ) : ℝ) * h := by push_cast; nlinarith only [hh]
    rw [airyEval_def, airyEval_def, intervalIntegral.integral_of_le (h0k.trans hkk),
      intervalIntegral.integral_of_le h0k]
    have hint1 : IntegrableOn (airyDeriv ψ : ℝ → ℝ) (Ioc (0 : ℝ) (((k + 1 : ℕ) : ℝ) * h)) volume :=
      integrableOn_Ioc_of_airyL2 (airyDeriv ψ) le_rfl
    rw [← Ioc_union_Ioc_eq_Ioc h0k hkk,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint1.mono_set (Ioc_subset_Ioc_right hkk)) (hint1.mono_set (Ioc_subset_Ioc_left h0k)),
      add_sub_cancel_left]
    exact integral_congr_ae
      (ae_restrict_of_airyMeasure (fun _ (ht : _ ∈ Ioc ((k : ℝ) * h) _) ↦ lt_of_le_of_lt h0k ht.1)
        hψ_deriv)
  -- Step 4: Count "bad" mesh intervals containing a breakpoint `m / K` in `(k * h, (k + 1) * h)`.
  let isBad (k : ℕ) : Prop := ∃ m ∈ Finset.range (L * K + 1),
    (k : ℝ) * h < (m : ℝ) / K ∧ (m : ℝ) / K < ((k + 1 : ℕ) : ℝ) * h
  classical
  let badSet : Finset ℕ := (Finset.range (M + 1)).filter isBad
  have hbad_card : badSet.card ≤ L * K + 1 := by
    have hsub : badSet ⊆
        (Finset.range (L * K + 1)).image (fun m : ℕ ↦ ⌊((m : ℝ) / K) / h⌋₊) := by
      intro k hk
      obtain ⟨m, hm, h1, h2⟩ := (Finset.mem_filter.mp hk).2
      refine Finset.mem_image.mpr ⟨m, hm, ?_⟩
      have hle : (k : ℝ) ≤ ((m : ℝ) / K) / h := (le_div_iff₀ hh).mpr h1.le
      have hlt : ((m : ℝ) / K) / h < ((k + 1 : ℕ) : ℝ) := (div_lt_iff₀ hh).mpr h2
      have hfloor_ge : k ≤ ⌊((m : ℝ) / K) / h⌋₊ := Nat.le_floor hle
      have hfloor_lt : ⌊((m : ℝ) / K) / h⌋₊ < k + 1 :=
        (Nat.floor_lt (by positivity)).mpr hlt
      omega
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  -- Step 5: Bound `‖airyDeriv (φ - ψ)‖²`.
  have hderiv_sq : ‖airyDeriv (φ - ψ)‖ ^ 2 ≤
      ((L * K + 1 : ℕ) : ℝ) * (2 * M_c) ^ 2 * h := by
    rw [airyL2_norm_sq_eq_integral]
    have hzero_out : (fun x ↦ (airyDeriv (φ - ψ) x) ^ 2) =ᵐ[volume.restrict (Ioi Lh)] 0 := by
      filter_upwards [ae_restrict_of_airyMeasure (Ioi_subset_Ioi hLh_nn)
          (Lp.coeFn_sub (airyDeriv φ) (airyDeriv ψ)),
        airyDeriv_airyDiscreteEmbed_ae_zero_Ioi hN M u,
        ae_restrict_of_airyMeasure (Ioi_subset_Ioi hLh_nn) hψ_deriv,
        ae_restrict_mem measurableSet_Ioi] with x hsub h1 h2 (hx : Lh < x)
      simp only [airyDeriv_sub, Pi.sub_apply] at hsub ⊢
      rw [hsub, h1, Pi.zero_apply, h2]
      change (0 - gψ x) ^ 2 = 0
      rw [hgψ_zero_gt x (lt_of_le_of_lt hL_le_Lh hx), sub_zero, zero_pow two_ne_zero]
    have hint_diff : Integrable (fun x ↦ (airyDeriv (φ - ψ) x) ^ 2) airyMeasure :=
      (Lp.memLp _).integrable_sq
    rw [integral_airyMeasure_eq_Ioc_of_ae_zero hLh_nn _ hint_diff hzero_out,
      integral_Ioc_mesh_split hh (M + 1) _
        (hint_diff.mono_measure (restrict_le_airyMeasure (fun _ ht ↦ ht.1)))]
    have hseg : ∀ k ∈ Finset.range (M + 1),
        ∫ x in Ioc ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h), (airyDeriv (φ - ψ) x) ^ 2 ≤
          if k ∈ badSet then (2 * M_c) ^ 2 * h else 0 := by
      intro k hk
      have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      set a : ℝ := (k : ℝ) * h
      set b : ℝ := ((k + 1 : ℕ) : ℝ) * h
      have hba : b - a = h := by dsimp only [a, b]; push_cast; ring
      have hsubk : Ioc a b ⊆ Ioi (0 : ℝ) := fun _ ht ↦ lt_of_le_of_lt (by positivity) ht.1
      have hae : (fun x ↦ (airyDeriv (φ - ψ) x) ^ 2) =ᵐ[volume.restrict (Ioc a b)]
          fun x ↦ (airyDiscreteSlope N M u k - gψ x) ^ 2 := by
        filter_upwards [ae_restrict_of_airyMeasure hsubk (Lp.coeFn_sub (airyDeriv φ) (airyDeriv ψ)),
          ae_restrict_of_airyMeasure hsubk (airyDeriv_airyDiscreteEmbed_ae hN M u),
          ae_restrict_of_airyMeasure hsubk hψ_deriv,
          ae_restrict_mem measurableSet_Ioc] with x h1 h2 h3 hx
        simp only [airyDeriv_sub, Pi.sub_apply] at h1 ⊢
        rw [h1, h2, airyDiscreteDerivFn_eq_on_Ioc hN M u hkM hx, h3]
      rw [integral_congr_ae hae]
      by_cases hbad : k ∈ badSet
      · rw [ite_eq_left hbad]
        have hslope_le : |airyDiscreteSlope N M u k| ≤ M_c := by
          rw [hslope_eq k hkM, abs_mul, abs_of_pos (inv_pos.mpr hh)]
          have hint_gψ : IntegrableOn gψ (Ioc a b) volume :=
            (integrableOn_Ioc_of_airyL2 (airyDeriv ψ) (by positivity)).congr
              (ae_restrict_of_airyMeasure hsubk hψ_deriv)
          have h1 : |∫ t in Ioc a b, gψ t| ≤ ∫ t in Ioc a b, M_c :=
            (abs_integral_le_integral_abs).trans
              (setIntegral_mono_on hint_gψ.abs
                (integrableOn_const (by simp [Real.volume_Ioc])) measurableSet_Ioc
                fun t _ ↦ hgψ_abs t)
          rw [setIntegral_const, smul_eq_mul, Measure.real_def,
            Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith only [hba, hh]), hba] at h1
          have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hh.le)
          rwa [← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul] at hmul
        have hpt : ∀ x ∈ Ioc a b, (airyDiscreteSlope N M u k - gψ x) ^ 2 ≤ (2 * M_c) ^ 2 := by
          intro x _
          have htri : |airyDiscreteSlope N M u k - gψ x| ≤ 2 * M_c :=
            (abs_sub _ _).trans (by linarith only [hslope_le, hgψ_abs x])
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) htri 2
        refine (setIntegral_mono_on
          ((hint_diff.mono_measure (restrict_le_airyMeasure hsubk)).congr hae)
          (integrableOn_const (by simp [Real.volume_Ioc])) measurableSet_Ioc hpt).trans ?_
        rw [setIntegral_const, smul_eq_mul, Measure.real_def,
          Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith only [hba, hh]), hba, mul_comm]
      · rw [ite_eq_right hbad]
        -- Good interval: `gψ` is constant on `(a, b]`, so equals its average `airyDiscreteSlope`!
        have hnotbad : ∀ m ≤ L * K, ¬ (a < (m : ℝ) / K ∧ (m : ℝ) / K < b) := by
          intro m hm hcond
          exact hbad (Finset.mem_filter.mpr ⟨hk, m, Finset.mem_range.mpr (Nat.lt_succ_of_le hm),
            hcond⟩)
        have hconst : ∃ v : ℝ, ∀ x ∈ Ioc a b, gψ x = v := by
          by_cases hgeL : (L : ℝ) ≤ a
          · refine ⟨0, fun x hx ↦ hgψ_zero_gt x (lt_of_le_of_lt hgeL hx.1)⟩
          · push Not at hgeL
            let m0 : ℕ := ⌊a * (K : ℝ)⌋₊
            have hm0_le : (m0 : ℝ) / K ≤ a :=
              (div_le_iff₀ hKpos).mpr (Nat.floor_le (by positivity))
            have hm0_lt : a < ((m0 + 1 : ℕ) : ℝ) / K := by
              rw [Nat.cast_add, Nat.cast_one]
              exact (lt_div_iff₀ hKpos).mpr (Nat.lt_floor_add_one _)
            have hm0_LK : m0 < L * K := by
              have hlt : a * (K : ℝ) < ((L * K : ℕ) : ℝ) := by
                push_cast; exact mul_lt_mul_of_pos_right hgeL hKpos
              exact (Nat.floor_lt (by positivity)).mpr hlt
            have hb_le : b ≤ ((m0 + 1 : ℕ) : ℝ) / K := by
              by_contra hgt; push Not at hgt
              exact hnotbad (m0 + 1) (Nat.succ_le_of_lt hm0_LK) ⟨hm0_lt, hgt⟩
            refine ⟨c ⟨m0, hm0_LK⟩, fun x hx ↦ ?_⟩
            have hxm : x ∈ Ioc ((m0 : ℝ) / K) (((m0 + 1 : ℕ) : ℝ) / K) :=
              ⟨lt_of_le_of_lt hm0_le hx.1, hx.2.trans hb_le⟩
            dsimp only [gψ]; rw [Finset.sum_eq_single ⟨m0, hm0_LK⟩]
            · rw [Set.indicator_of_mem hxm, mul_one]
            · intro j _ hjm
              refine mul_eq_zero_of_right _ (Set.indicator_of_notMem (fun hjx ↦ ?_) _)
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjm) with hlt | hgt
              · have hle : ((j.val + 1 : ℕ) : ℝ) / K ≤ (m0 : ℝ) / K :=
                  div_le_div_of_nonneg_right (by exact_mod_cast hlt) hKpos.le
                linarith only [hxm.1, hjx.2, hle]
              · have hle : ((m0 + 1 : ℕ) : ℝ) / K ≤ (j.val : ℝ) / K :=
                  div_le_div_of_nonneg_right (by exact_mod_cast hgt) hKpos.le
                linarith only [hxm.2, hjx.1, hle]
            · intro h; exact absurd (Finset.mem_univ _) h
        obtain ⟨v, hv⟩ := hconst
        have hsl : airyDiscreteSlope N M u k = v := by
          rw [hslope_eq k hkM, setIntegral_congr_fun measurableSet_Ioc hv, setIntegral_const,
            smul_eq_mul, Measure.real_def, Real.volume_Ioc,
            ENNReal.toReal_ofReal (by linarith only [hba, hh]), hba, ← mul_assoc,
            inv_mul_cancel₀ hh.ne', one_mul]
        rw [setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
          rw [hsl, hv x hx, sub_self, zero_pow two_ne_zero]]
    refine (Finset.sum_le_sum hseg).trans ?_
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
      Finset.sum_const, nsmul_eq_mul]
    have hcard_cast : (badSet.card : ℝ) ≤ ((L * K + 1 : ℕ) : ℝ) := by exact_mod_cast hbad_card
    have hmul := mul_le_mul_of_nonneg_right hcard_cast (by positivity : 0 ≤ (2 * M_c) ^ 2 * h)
    linarith only [hmul]
  -- Step 6: Bound `‖airyWeight (φ - ψ)‖² ≤ R² (1 + R) ‖airyDeriv (φ - ψ)‖²`.
  have hweight_sq : ‖airyWeight (φ - ψ)‖ ^ 2 ≤ R ^ 2 * (1 + R) * ‖airyDeriv (φ - ψ)‖ ^ 2 := by
    rw [airyL2_norm_sq_eq_integral]
    have hzero_out : (fun x ↦ (airyWeight (φ - ψ) x) ^ 2) =ᵐ[volume.restrict (Ioi Lh)] 0 := by
      filter_upwards [ae_restrict_of_airyMeasure (Ioi_subset_Ioi hLh_nn) (airyWeight_ae_eq (φ - ψ)),
        ae_restrict_mem measurableSet_Ioi] with x h1 (hx : Lh < x)
      have hev : airyEval (φ - ψ) x = 0 := by
        have h0x : 0 ≤ x := hLh_nn.trans hx.le
        have hsub_ev := map_sub (airyEvalCLM h0x) φ ψ
        rw [airyEvalCLM_apply h0x, airyEvalCLM_apply h0x, airyEvalCLM_apply h0x] at hsub_ev
        rw [hsub_ev, airyEval_airyDiscreteEmbed_of_ge hN M u hx.le,
          hψ_zero x (hL_le_Lh.trans hx.le), sub_self]
      rw [h1, hev, mul_zero, zero_pow two_ne_zero]; rfl
    rw [integral_airyMeasure_eq_Ioc_of_ae_zero hLh_nn _ (Lp.memLp _).integrable_sq hzero_out]
    have hsubLh : Ioc (0 : ℝ) Lh ⊆ Ioi (0 : ℝ) := fun _ ht ↦ ht.1
    have hpt : ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) Lh),
        (airyWeight (φ - ψ) x) ^ 2 ≤ R * (1 + R) * ‖airyDeriv (φ - ψ)‖ ^ 2 := by
      filter_upwards [ae_restrict_of_airyMeasure hsubLh (airyWeight_ae_eq (φ - ψ)),
        ae_restrict_mem measurableSet_Ioc] with x h1 hx
      rw [h1, mul_pow, Real.sq_sqrt (by linarith only [hx.1])]
      have hev_le : |airyEval (φ - ψ) x| ≤ Real.sqrt x * ‖airyDeriv (φ - ψ)‖ := by
        simpa [abs_of_nonneg hx.1.le] using abs_airyEval_sub_le (φ - ψ) le_rfl hx.1.le
      have hev_sq : (airyEval (φ - ψ) x) ^ 2 ≤ x * ‖airyDeriv (φ - ψ)‖ ^ 2 := by
        rw [← sq_abs]
        calc |airyEval (φ - ψ) x| ^ 2 ≤ (Real.sqrt x * ‖airyDeriv (φ - ψ)‖) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hev_le 2
          _ = x * ‖airyDeriv (φ - ψ)‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hx.1.le]
      have hxR : x ≤ R := hx.2.trans hR
      calc (1 + x) * (airyEval (φ - ψ) x) ^ 2
          ≤ (1 + R) * (R * ‖airyDeriv (φ - ψ)‖ ^ 2) :=
            mul_le_mul (by linarith only [hxR])
              (hev_sq.trans (mul_le_mul_of_nonneg_right hxR (sq_nonneg _)))
              (sq_nonneg _) (by linarith only [hR_nn])
        _ = R * (1 + R) * ‖airyDeriv (φ - ψ)‖ ^ 2 := by ring
    refine (integral_mono_ae
      ((Lp.memLp (airyWeight (φ - ψ))).integrable_sq.mono_measure
        (restrict_le_airyMeasure hsubLh))
      (integrableOn_const (by simp [Real.volume_Ioc])) hpt).trans ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real_def,
      Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hLh_nn]
    have hmul := mul_le_mul_of_nonneg_right hR
      (by positivity : 0 ≤ R * (1 + R) * ‖airyDeriv (φ - ψ)‖ ^ 2)
    linarith only [hmul]
  rw [airyFormSpace_norm_sq_eq]
  have hcomb : ‖airyDeriv (φ - ψ)‖ ^ 2 + ‖airyWeight (φ - ψ)‖ ^ 2 ≤
      (1 + R ^ 2 * (1 + R)) * ‖airyDeriv (φ - ψ)‖ ^ 2 := by linarith only [hweight_sq]
  exact hcomb.trans (by
    have hmul := mul_le_mul_of_nonneg_left hderiv_sq (by positivity : 0 ≤ 1 + R ^ 2 * (1 + R))
    linarith only [hmul])

/-! ### Discrete cosine/sine IMS localization -/

/-- Piecewise-linear phase `θ_i ∈ [0, π / 2]` ramping across block `L`, i.e., `[k_L, k_{L+1})`. -/
def imsPhase (N L : ℕ) (i : ℕ) : ℝ :=
  if i ≤ coupledBlockStart N L then 0
  else if coupledBlockStart N (L + 1) ≤ i then Real.pi / 2
  else (Real.pi / 2) * (((i - coupledBlockStart N L : ℕ) : ℝ) /
    ((coupledBlockStart N (L + 1) - coupledBlockStart N L : ℕ) : ℝ))

/-- Definitional expansion of `ProbabilityTheory.imsPhase`. -/
theorem imsPhase_def (N L i : ℕ) :
    imsPhase N L i =
      if i ≤ coupledBlockStart N L then 0
      else if coupledBlockStart N (L + 1) ≤ i then Real.pi / 2
      else (Real.pi / 2) * (((i - coupledBlockStart N L : ℕ) : ℝ) /
        ((coupledBlockStart N (L + 1) - coupledBlockStart N L : ℕ) : ℝ)) := by rfl

@[simp]
theorem imsPhase_zero (N L : ℕ) : imsPhase N L 0 = 0 := by
  rw [imsPhase_def, ite_eq_left (Nat.zero_le _)]

/-- Cosine cutoff weight `cos(imsPhase N L i)`. -/
def imsCos (N L i : ℕ) : ℝ := Real.cos (imsPhase N L i)

/-- Sine tail weight `sin(imsPhase N L i)`. -/
def imsSin (N L i : ℕ) : ℝ := Real.sin (imsPhase N L i)

/-- Definitional expansion of `ProbabilityTheory.imsCos`. -/
theorem imsCos_def (N L i : ℕ) : imsCos N L i = Real.cos (imsPhase N L i) := by rfl

/-- Definitional expansion of `ProbabilityTheory.imsSin`. -/
theorem imsSin_def (N L i : ℕ) : imsSin N L i = Real.sin (imsPhase N L i) := by rfl

/-- Cutoff vector `v_i = imsCos N L i * w_i`, supported on `i < coupledBlockStart N (L + 1)`. -/
def imsCutoffVec (N L : ℕ) (w : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ imsCos N L i.val * w i

/-- Tail vector `z_i = imsSin N L i * w_i`, supported on `coupledBlockStart N L < i`. -/
def imsTailVec (N L : ℕ) (w : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ imsSin N L i.val * w i

/-- Definitional expansion of `ProbabilityTheory.imsCutoffVec`. -/
theorem imsCutoffVec_def (N L : ℕ) (w : Fin N → ℝ) (i : Fin N) :
    imsCutoffVec N L w i = imsCos N L i.val * w i := by rfl

/-- Definitional expansion of `ProbabilityTheory.imsTailVec`. -/
theorem imsTailVec_def (N L : ℕ) (w : Fin N → ℝ) (i : Fin N) :
    imsTailVec N L w i = imsSin N L i.val * w i := by rfl

theorem imsCutoffVec_eq_zero_of_ge {N : ℕ} (hN : 8 ≤ N) (L : ℕ) (w : Fin N → ℝ)
    {j : Fin N} (hj : coupledBlockStart N (L + 1) ≤ j.val) :
    imsCutoffVec N L w j = 0 := by
  have hlt := coupledBlockStart_lt_succ hN L
  rw [imsCutoffVec_def, imsCos_def, imsPhase_def, ite_eq_right (by omega), ite_eq_left hj,
    Real.cos_pi_div_two, zero_mul]

theorem imsTailVec_eq_zero_of_le (N L : ℕ) (w : Fin N → ℝ)
    {j : Fin N} (hj : j.val ≤ coupledBlockStart N L) :
    imsTailVec N L w j = 0 := by
  rw [imsTailVec_def, imsSin_def, imsPhase_def, ite_eq_left hj, Real.sin_zero, zero_mul]

private lemma imsPhase_step_eq {N : ℕ} (hN : 8 ≤ N) (L i : ℕ) :
    imsPhase N L (i + 1) - imsPhase N L i =
      if coupledBlockStart N L ≤ i ∧ i < coupledBlockStart N (L + 1) then
        (Real.pi / 2) / ((coupledBlockStart N (L + 1) - coupledBlockStart N L : ℕ) : ℝ)
      else 0 := by
  set a := coupledBlockStart N L
  set b := coupledBlockStart N (L + 1)
  have hab : a < b := coupledBlockStart_lt_succ hN L
  have hba_pos : (0 : ℝ) < ((b - a : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hab)
  have hba_ne : ((b - a : ℕ) : ℝ) ≠ 0 := hba_pos.ne'
  simp only [imsPhase_def]
  by_cases hi1 : i < a
  · rw [ite_eq_left (by omega : i + 1 ≤ a), ite_eq_left (by omega : i ≤ a),
      ite_eq_right (by omega), sub_self]
  · by_cases hi2 : b ≤ i
    · rw [ite_eq_right (by omega : ¬ i + 1 ≤ a), ite_eq_left (by omega : b ≤ i + 1),
        ite_eq_right (by omega : ¬ i ≤ a), ite_eq_left hi2, ite_eq_right (by omega), sub_self]
    · rw [ite_eq_right (by omega : ¬ i + 1 ≤ a),
        ite_eq_left (⟨by omega, by omega⟩ : a ≤ i ∧ i < b)]
      by_cases hia : i = a
      · subst hia
        rw [ite_eq_left le_rfl, sub_zero]
        by_cases hba1 : b ≤ a + 1
        · rw [ite_eq_left hba1]
          have h1 : b - a = 1 := by omega
          rw [h1, Nat.cast_one, div_one]
        · rw [ite_eq_right hba1]
          have h1 : a + 1 - a = 1 := by omega
          rw [h1, Nat.cast_one]; ring
      · rw [ite_eq_right (by omega : ¬ i ≤ a), ite_eq_right hi2]
        have ha_eq : coupledBlockStart N L = a := rfl
        have hb_eq : coupledBlockStart N (L + 1) = b := rfl
        rw [ha_eq, hb_eq]
        by_cases hib : b ≤ i + 1
        · rw [ite_eq_left hib]
          have h1 : i - a + 1 = b - a := by omega
          have hcast : ((i - a : ℕ) : ℝ) + 1 = ((b - a : ℕ) : ℝ) := by exact_mod_cast h1
          field_simp [hba_ne]; linarith only [hcast]
        · rw [ite_eq_right hib]
          have h1 : i + 1 - a = (i - a) + 1 := by omega
          rw [h1, Nat.cast_add, Nat.cast_one]
          field_simp [hba_ne]; ring

/-- **Discrete IMS Localization**: for `64 ≤ N`, `1 ≤ L`, `L + 1 ≤ coupledCutoffBlocks N`,
assuming `3 * airyDiscreteShift C ≤ L` and `8 * airyDiscreteShift C ≤ N^{2/3}`, the cutoff vector
`v = imsCutoffVec N L w` satisfies the IMS form bound, mass bound, and energy bound. -/
theorem airyDetForm_add_wienerForm_ims_le {N L : ℕ} (hN : 64 ≤ N) (hL : 1 ≤ L)
    (hLcut : L + 1 ≤ coupledCutoffBlocks N) {B : ℝ → ℝ} {C : ℝ} (hB : IsAdmissibleNoise B C)
    (hLC : 3 * airyDiscreteShift C ≤ (L : ℝ))
    (hNC : 8 * airyDiscreteShift C ≤ (N : ℝ) ^ ((2 : ℝ) / 3))
    (w : Fin N → ℝ) :
    let v := imsCutoffVec N L w
    airyDetForm N (by omega) v + airyWienerForm N (coupledCutoffIdx N) B v ≤
      airyDetForm N (by omega) w + airyWienerForm N (coupledCutoffIdx N) B w +
        (5 / (L : ℝ)) * airyDiscreteEnergy N (by omega) (coupledCutoffIdx N) w ∧
    (∑ j : Fin N, (w j) ^ 2) - (∑ j : Fin N, (v j) ^ 2) ≤
      (1 / (L : ℝ)) * airyDiscreteEnergy N (by omega) (coupledCutoffIdx N) w +
        (∑ j : Fin N with coupledCutoffIdx N ≤ j.val, (w j) ^ 2) ∧
    airyDiscreteEnergy N (by omega) (coupledCutoffIdx N) v ≤
      2 * airyDiscreteEnergy N (by omega) (coupledCutoffIdx N) w +
        20 * (∑ j : Fin N, (w j) ^ 2) := by
  intro v
  set z := imsTailVec N L w
  have hN1 : 1 ≤ N := by omega
  have hN8 : 8 ≤ N := by omega
  have hh := airyMesh_pos hN1
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_nn : 0 ≤ Real.pi := Real.pi_pos.le
  -- Pointwise Pythagorean identity `v_j² + z_j² = w_j²`.
  have hpyth : ∀ j : Fin N, (v j) ^ 2 + (z j) ^ 2 = (w j) ^ 2 := fun j ↦ by
    dsimp only [v, z]
    rw [imsCutoffVec_def, imsTailVec_def, imsCos_def, imsSin_def, mul_pow, mul_pow, ← add_mul,
      Real.cos_sq_add_sin_sq, one_mul]
  -- Step size bound `|θ_{i+1} - θ_i| ≤ π * h`.
  have hstep_le : ∀ i : ℕ, |imsPhase N L (i + 1) - imsPhase N L i| ≤ Real.pi * airyMesh N := by
    intro i
    rw [imsPhase_step_eq hN8 L i]
    split_ifs
    · have hlen := coupledBlockLen_ge hN8 L
      have hlen_pos : (0 : ℝ) < ((coupledBlockStart N (L + 1) - coupledBlockStart N L : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.sub_pos_of_lt (coupledBlockStart_lt_succ hN8 L))
      rw [abs_of_nonneg (by positivity), div_le_iff₀ hlen_pos]
      have hne : airyMesh N ≠ 0 := hh.ne'
      have h1 : (1 / 2 : ℝ) * (airyMesh N)⁻¹ * (Real.pi * airyMesh N) = Real.pi / 2 := by
        field_simp [hne]
      have h2 := mul_le_mul_of_nonneg_right hlen (mul_nonneg hpi_nn hh.le)
      linarith only [h1, h2]
    · rw [abs_zero]; positivity
  -- Part 1a: Exact Wiener identity `W(v) + W(z) = W(w)`.
  have hW_add : airyWienerForm N (coupledCutoffIdx N) B v +
      airyWienerForm N (coupledCutoffIdx N) B z =
      airyWienerForm N (coupledCutoffIdx N) B w := by
    rw [airyWienerForm_def, airyWienerForm_def, airyWienerForm_def, ← mul_add,
      ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← mul_add, hpyth ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩]
  -- Part 1b: IMS deterministic form bound `Q_det(v) + Q_det(z) ≤ Q_det(w) + (5/L) E(w)`.
  have hdet_ims : airyDetForm N hN1 v + airyDetForm N hN1 z ≤
      airyDetForm N hN1 w + (5 / (L : ℝ)) * airyDiscreteEnergy N hN1 (coupledCutoffIdx N) w := by
    rw [airyDetForm_def, airyDetForm_def, airyDetForm_def, ← mul_add]
    have hsum_add : ((v ⟨0, hN1⟩) ^ 2 + (v ⟨N - 1, Nat.sub_lt hN1 zero_lt_one⟩) ^ 2 +
          ∑ i : Fin (N - 1),
            (airySubdiagRatio N i * (v ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
                v ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
              (1 - airySubdiagRatio N i) * ((v ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
                (v ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2))) +
        ((z ⟨0, hN1⟩) ^ 2 + (z ⟨N - 1, Nat.sub_lt hN1 zero_lt_one⟩) ^ 2 +
          ∑ i : Fin (N - 1),
            (airySubdiagRatio N i * (z ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
                z ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
              (1 - airySubdiagRatio N i) * ((z ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
                (z ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2))) =
        (w ⟨0, hN1⟩) ^ 2 + (w ⟨N - 1, Nat.sub_lt hN1 zero_lt_one⟩) ^ 2 +
        ∑ i : Fin (N - 1),
          (airySubdiagRatio N i *
              ((v ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
                  v ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
                (z ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
                  z ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2) +
            (1 - airySubdiagRatio N i) *
              ((w ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
                (w ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2)) := by
      have h0 := hpyth ⟨0, hN1⟩
      have hlast := hpyth ⟨N - 1, Nat.sub_lt hN1 zero_lt_one⟩
      have hs : (∑ i : Fin (N - 1),
            (airySubdiagRatio N i * (v ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
                v ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
              (1 - airySubdiagRatio N i) * ((v ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
                (v ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2))) +
          (∑ i : Fin (N - 1),
            (airySubdiagRatio N i * (z ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
                z ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
              (1 - airySubdiagRatio N i) * ((z ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
                (z ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2))) =
          ∑ i : Fin (N - 1),
            (airySubdiagRatio N i *
                ((v ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
                    v ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
                  (z ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
                    z ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2) +
              (1 - airySubdiagRatio N i) *
                ((w ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
                  (w ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          have hi0 := hpyth ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩
          have hi1 := hpyth ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩
          linear_combination (1 - airySubdiagRatio N i) * (hi0 + hi1)
      linarith only [h0, hlast, hs]
    rw [hsum_add]
    have hcomm : (airyMesh N)⁻¹ ^ 2 * ∑ i : Fin (N - 1),
          airySubdiagRatio N i *
            (((v ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
                v ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
              (z ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
                z ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2) -
              (w ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
                w ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2) ≤
        (5 / (L : ℝ)) * ∑ i : Fin (N - 1) with i.val < coupledCutoffIdx N,
          (((i.val + 1 : ℕ) : ℝ) * airyMesh N) *
            ((w ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
              (w ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2) := by
      have hterm : ∀ i : Fin (N - 1),
          (airyMesh N)⁻¹ ^ 2 * (airySubdiagRatio N i *
            (((v ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
                v ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
              (z ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
                z ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2) -
              (w ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
                w ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2)) ≤
          if i.val < coupledCutoffIdx N then
            (5 / (L : ℝ)) * (((i.val + 1 : ℕ) : ℝ) * airyMesh N) *
              ((w ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
                (w ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2)
          else 0 := by
        intro i
        set a := w ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩
        set b := w ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩
        set α := imsPhase N L i.val
        set β := imsPhase N L (i.val + 1)
        have htrig : (Real.cos β * b - Real.cos α * a) ^ 2 +
              (Real.sin β * b - Real.sin α * a) ^ 2 - (b - a) ^ 2 =
            2 * a * b * (1 - Real.cos (β - α)) := by
          have hcos := Real.cos_sub β α
          have h1 := Real.cos_sq_add_sin_sq α
          have h2 := Real.cos_sq_add_sin_sq β
          linear_combination b ^ 2 * h2 + a ^ 2 * h1 + 2 * a * b * hcos
        have hval_eq : ((v ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
              v ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
            (z ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
              z ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2) -
            (w ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
              w ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 =
            2 * a * b * (1 - Real.cos (β - α)) := by
          dsimp only [v, z, a, b, α, β]
          simp only [imsCutoffVec_def, imsTailVec_def, imsCos_def, imsSin_def]
          exact htrig
        rw [hval_eq]
        by_cases hband : coupledBlockStart N L ≤ i.val ∧ i.val < coupledBlockStart N (L + 1)
        · have hi_cut : i.val < coupledCutoffIdx N := by
            rw [coupledCutoffIdx_def]
            exact lt_of_lt_of_le hband.2 (coupledBlockStart_mono N hLcut)
          rw [ite_eq_left hi_cut]
          have h1cos : 0 ≤ 1 - Real.cos (β - α) := by linarith only [Real.cos_le_one (β - α)]
          have h1cos_le : 1 - Real.cos (β - α) ≤ 5 * (airyMesh N) ^ 2 := by
            have hhalf : 1 - Real.cos (β - α) = 2 * (Real.sin ((β - α) / 2)) ^ 2 := by
              have hc2 := Real.cos_two_mul ((β - α) / 2)
              have hs2 := Real.sin_sq_add_cos_sq ((β - α) / 2)
              have h2m : 2 * ((β - α) / 2) = β - α := by ring
              rw [h2m] at hc2
              linarith only [hc2, hs2]
            have hsin : |Real.sin ((β - α) / 2)| ≤ |β - α| / 2 := by
              have h := Real.abs_sin_le_abs (x := (β - α) / 2)
              rwa [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] at h
            have hsin_sq : (Real.sin ((β - α) / 2)) ^ 2 ≤ (|β - α| / 2) ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
            have hba : |β - α| ≤ Real.pi * airyMesh N := hstep_le i.val
            have hba_sq : |β - α| ^ 2 ≤ (Real.pi * airyMesh N) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hba 2
            have hpi_sq : Real.pi ^ 2 ≤ 10 := by nlinarith only [hpi, hpi_nn]
            rw [hhalf]
            nlinarith only [hsin_sq, hba_sq, hpi_sq, sq_nonneg (airyMesh N)]
          have h2ab : 2 * a * b ≤ a ^ 2 + b ^ 2 := by nlinarith only [sq_nonneg (a - b)]
          have hrat := airySubdiagRatio_le_one hN1 i
          have hrat_nn := airySubdiagRatio_nonneg N i
          have hstep1 : airySubdiagRatio N i * (2 * a * b * (1 - Real.cos (β - α))) ≤
              (5 * (airyMesh N) ^ 2) * (a ^ 2 + b ^ 2) := by
            have hA : 2 * a * b * (1 - Real.cos (β - α)) ≤
                (a ^ 2 + b ^ 2) * (1 - Real.cos (β - α)) :=
              mul_le_mul_of_nonneg_right h2ab h1cos
            have hB : (a ^ 2 + b ^ 2) * (1 - Real.cos (β - α)) ≤
                (a ^ 2 + b ^ 2) * (5 * (airyMesh N) ^ 2) :=
              mul_le_mul_of_nonneg_left h1cos_le (by positivity)
            have hC : airySubdiagRatio N i * (2 * a * b * (1 - Real.cos (β - α))) ≤
                1 * ((a ^ 2 + b ^ 2) * (5 * (airyMesh N) ^ 2)) := by
              have hle : 2 * a * b * (1 - Real.cos (β - α)) ≤
                  (a ^ 2 + b ^ 2) * (5 * (airyMesh N) ^ 2) := hA.trans hB
              have hnn : 0 ≤ (a ^ 2 + b ^ 2) * (5 * (airyMesh N) ^ 2) := by positivity
              nlinarith only [hle, hrat, hrat_nn, hnn]
            linarith only [hC]
          have hmul_h2 := mul_le_mul_of_nonneg_left hstep1 (sq_nonneg (airyMesh N)⁻¹)
          have hcancel : (airyMesh N)⁻¹ ^ 2 * (5 * (airyMesh N) ^ 2 * (a ^ 2 + b ^ 2)) =
              5 * (a ^ 2 + b ^ 2) := by
            have hne : airyMesh N ≠ 0 := hh.ne'
            field_simp [hne]
          have hbds := block_elem_mesh_bounds hN1 hband.1 hband.2
          have hL_div : (5 : ℝ) ≤ (5 / (L : ℝ)) * (((i.val + 1 : ℕ) : ℝ) * airyMesh N) := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hLpos]
            nlinarith only [hbds.1]
          have hmul_ab := mul_le_mul_of_nonneg_right hL_div
            (add_nonneg (sq_nonneg a) (sq_nonneg b))
          linarith only [hmul_h2, hcancel, hmul_ab]
        · have hba0 : β - α = 0 := by
            dsimp only [α, β]; rw [imsPhase_step_eq hN8 L i.val, ite_eq_right hband]
          rw [hba0, Real.cos_zero, sub_self, mul_zero, mul_zero, mul_zero]
          split_ifs <;> positivity
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_
      rw [← Finset.sum_filter, Finset.mul_sum]
      refine le_of_eq (Finset.sum_congr rfl fun _ _ ↦ by ring)
    have hpot_le_E : ∑ i : Fin (N - 1) with i.val < coupledCutoffIdx N,
          (((i.val + 1 : ℕ) : ℝ) * airyMesh N) *
            ((w ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
              (w ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2) ≤
        airyDiscreteEnergy N hN1 (coupledCutoffIdx N) w := by
      rw [airyDiscreteEnergy_def]
      have h1 : 0 ≤ (airyMesh N)⁻¹ ^ 2 * (w ⟨0, hN1⟩) ^ 2 := by positivity
      have h2 : 0 ≤ (airyMesh N)⁻¹ ^ 2 * ∑ i : Fin (N - 1) with i.val < coupledCutoffIdx N,
          (w ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ - w ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 :=
        mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      linarith only [h1, h2]
    have hdiff_eq : (airyMesh N)⁻¹ ^ 2 *
          ((w ⟨0, hN1⟩) ^ 2 + (w ⟨N - 1, Nat.sub_lt hN1 zero_lt_one⟩) ^ 2 +
            ∑ i : Fin (N - 1),
              (airySubdiagRatio N i *
                  ((v ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
                      v ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
                    (z ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
                      z ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2) +
                (1 - airySubdiagRatio N i) *
                  ((w ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
                    (w ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2))) -
        (airyMesh N)⁻¹ ^ 2 *
          ((w ⟨0, hN1⟩) ^ 2 + (w ⟨N - 1, Nat.sub_lt hN1 zero_lt_one⟩) ^ 2 +
            ∑ i : Fin (N - 1),
              (airySubdiagRatio N i *
                  (w ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
                    w ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
                (1 - airySubdiagRatio N i) *
                  ((w ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
                    (w ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2))) =
        (airyMesh N)⁻¹ ^ 2 * ∑ i : Fin (N - 1),
          airySubdiagRatio N i *
            (((v ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
                v ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
              (z ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
                z ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2) -
              (w ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
                w ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2) := by
      rw [← mul_sub, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hmul_E := mul_le_mul_of_nonneg_left hpot_le_E (by positivity : 0 ≤ 5 / (L : ℝ))
    linarith only [hdiff_eq, hcomm, hmul_E]
  -- Part 1c: Tail mass bound `(L : ℝ) * ∑_{j < M} z_j² ≤ E(q)` for `q = z` and `q = w`.
  have hz_low_le (q : Fin N → ℝ) (hq : ∀ j : Fin N, (z j) ^ 2 ≤ (q j) ^ 2) :
      (L : ℝ) * (∑ j : Fin N with j.val < coupledCutoffIdx N, (z j) ^ 2) ≤
        airyDiscreteEnergy N hN1 (coupledCutoffIdx N) q := by
    have hM_pred : coupledCutoffIdx N ≤ N - 1 := coupledCutoffIdx_le_pred hN
    have hlow : (L : ℝ) * ∑ j : Fin N with j.val < coupledCutoffIdx N, (z j) ^ 2 ≤
        ∑ i : Fin (N - 1) with i.val < coupledCutoffIdx N,
          (((i.val + 1 : ℕ) : ℝ) * airyMesh N) *
            ((q ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
              (q ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2) := by
      have hcut0 : ∑ j : Fin N with j.val < coupledCutoffIdx N, (z j) ^ 2 =
          ∑ j : Fin N with coupledBlockStart N L < j.val ∧ j.val < coupledCutoffIdx N,
            (z j) ^ 2 := by
        symm
        refine Finset.sum_subset (fun j hj ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩) (fun j hj hnot ↦ ?_)
        have hlt := (Finset.mem_filter.mp hj).2
        have hle : j.val ≤ coupledBlockStart N L := by
          by_contra hgt; push Not at hgt
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hlt⟩)
        dsimp only [z]
        rw [imsTailVec_eq_zero_of_le N L w hle, zero_pow two_ne_zero]
      rw [hcut0, Finset.mul_sum]
      -- Map `j` (with `k_L < j < M`) to `i = j - 1` (`k_L ≤ i < M`).
      have hsum_eq : ∑ j : Fin N with coupledBlockStart N L < j.val ∧ j.val < coupledCutoffIdx N,
            (L : ℝ) * (z j) ^ 2 =
          ∑ i : Fin (N - 1) with coupledBlockStart N L ≤ i.val ∧ i.val + 1 < coupledCutoffIdx N,
            (L : ℝ) * (z ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2 := by
        refine Finset.sum_bij
          (fun j hj ↦ (⟨j.val - 1, by
            have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin (N - 1)))
          (fun j hj ↦ by
            have := (Finset.mem_filter.mp hj).2
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩)
          (fun a ha b hb hab ↦ by
            have ha' := (Finset.mem_filter.mp ha).2
            have hb' := (Finset.mem_filter.mp hb).2
            have hv := congrArg Fin.val hab; dsimp only at hv
            exact Fin.ext (by omega))
          (fun i hi ↦ by
            have hi' := (Finset.mem_filter.mp hi).2
            refine ⟨⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, hi'.2⟩,
              Fin.ext (by dsimp only; omega)⟩)
          (fun j hj ↦ by
            have hj' := (Finset.mem_filter.mp hj).2
            have hjeq : j = ⟨j.val - 1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            conv_lhs => rw [hjeq])
      rw [hsum_eq]
      refine (Finset.sum_le_sum fun i hi ↦ ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg
          (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by have := (Finset.mem_filter.mp hi).2; omega⟩)
          (fun _ _ _ ↦ by positivity))
      have hi' := (Finset.mem_filter.mp hi).2
      have hL_lt : (L : ℝ) < ((i.val + 1 : ℕ) : ℝ) * airyMesh N := by
        have h1 := lt_coupledBlockStart_add_one_mul_mesh hN1 L
        have h2 : ((coupledBlockStart N L + 1 : ℕ) : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : coupledBlockStart N L + 1 ≤ i.val + 1)
        exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_right h2 hh.le)
      calc (L : ℝ) * (z ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2
          ≤ (((i.val + 1 : ℕ) : ℝ) * airyMesh N) *
              (z ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2 :=
            mul_le_mul_of_nonneg_right hL_lt.le (sq_nonneg _)
        _ ≤ (((i.val + 1 : ℕ) : ℝ) * airyMesh N) *
              ((q ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
                (q ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2) :=
            mul_le_mul_of_nonneg_left
              ((hq _).trans (le_add_of_nonneg_left (sq_nonneg _))) (by positivity)
    rw [airyDiscreteEnergy_def]
    have h1 : 0 ≤ (airyMesh N)⁻¹ ^ 2 * (q ⟨0, hN1⟩) ^ 2 := by positivity
    have h2 : 0 ≤ (airyMesh N)⁻¹ ^ 2 * ∑ i : Fin (N - 1) with i.val < coupledCutoffIdx N,
        (q ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ - q ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 :=
      mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith only [hlow, h1, h2]
  -- Part 1d: Tail form `Q_det(z) + W(z) ≥ 0`.
  have htail_nonneg : 0 ≤ airyDetForm N hN1 z + airyWienerForm N (coupledCutoffIdx N) B z := by
    have hg : (3 / 8 : ℝ) * airyDiscreteEnergy N hN1 (coupledCutoffIdx N) z +
        (1 / 8 : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3) *
          (∑ j : Fin N with coupledCutoffIdx N ≤ j.val, (z j) ^ 2) -
        airyDiscreteShift C * (∑ j : Fin N, (z j) ^ 2) ≤
        airyDetForm N hN1 z + airyWienerForm N (coupledCutoffIdx N) B z :=
      airyDetForm_add_wienerForm_ge hN hB z
    have hlow_z := hz_low_le z (fun _ ↦ le_rfl)
    have hsplit_z : ∑ j : Fin N, (z j) ^ 2 =
        (∑ j : Fin N with j.val < coupledCutoffIdx N, (z j) ^ 2) +
        (∑ j : Fin N with coupledCutoffIdx N ≤ j.val, (z j) ^ 2) := by
      have := (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin N ↦ j.val < coupledCutoffIdx N) (fun j ↦ (z j) ^ 2)).symm
      simpa only [not_lt] using this
    have h1_nn : 0 ≤ ∑ j : Fin N with j.val < coupledCutoffIdx N, (z j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h2_nn : 0 ≤ ∑ j : Fin N with coupledCutoffIdx N ≤ j.val, (z j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hc1 : airyDiscreteShift C * (∑ j : Fin N with j.val < coupledCutoffIdx N, (z j) ^ 2) ≤
        (3 / 8 : ℝ) * ((L : ℝ) * (∑ j : Fin N with j.val < coupledCutoffIdx N, (z j) ^ 2)) := by
      have hcoef : airyDiscreteShift C ≤ (3 / 8 : ℝ) * (L : ℝ) := by
        linarith only [hLC, airyDiscreteShift_nonneg C]
      nlinarith only [hcoef, h1_nn]
    have hc2 : airyDiscreteShift C * (∑ j : Fin N with coupledCutoffIdx N ≤ j.val, (z j) ^ 2) ≤
        (1 / 8 : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3) *
          (∑ j : Fin N with coupledCutoffIdx N ≤ j.val, (z j) ^ 2) := by
      have hcoef : airyDiscreteShift C ≤ (1 / 8 : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3) := by
        linarith only [hNC]
      nlinarith only [hcoef, h2_nn]
    rw [hsplit_z, mul_add] at hg
    linarith only [hg, hlow_z, hc1, hc2]
  -- Part 2: Mass bound `∑ w² - ∑ v² ≤ (1/L) E(w) + tail(w)`.
  have hmass_bd : (∑ j : Fin N, (w j) ^ 2) - (∑ j : Fin N, (v j) ^ 2) ≤
      (1 / (L : ℝ)) * airyDiscreteEnergy N hN1 (coupledCutoffIdx N) w +
        (∑ j : Fin N with coupledCutoffIdx N ≤ j.val, (w j) ^ 2) := by
    have hdiff : (∑ j : Fin N, (w j) ^ 2) - (∑ j : Fin N, (v j) ^ 2) = ∑ j : Fin N, (z j) ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by linarith only [hpyth j]
    have hsplit_z : ∑ j : Fin N, (z j) ^ 2 =
        (∑ j : Fin N with j.val < coupledCutoffIdx N, (z j) ^ 2) +
        (∑ j : Fin N with coupledCutoffIdx N ≤ j.val, (z j) ^ 2) := by
      have := (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin N ↦ j.val < coupledCutoffIdx N) (fun j ↦ (z j) ^ 2)).symm
      simpa only [not_lt] using this
    have hz_le_w : ∀ j : Fin N, (z j) ^ 2 ≤ (w j) ^ 2 := fun j ↦ by
      linarith only [hpyth j, sq_nonneg (v j)]
    have hlow_w : ∑ j : Fin N with j.val < coupledCutoffIdx N, (z j) ^ 2 ≤
        (1 / (L : ℝ)) * airyDiscreteEnergy N hN1 (coupledCutoffIdx N) w := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hLpos, mul_comm]
      exact hz_low_le w hz_le_w
    have hhi_w : ∑ j : Fin N with coupledCutoffIdx N ≤ j.val, (z j) ^ 2 ≤
        ∑ j : Fin N with coupledCutoffIdx N ≤ j.val, (w j) ^ 2 :=
      Finset.sum_le_sum fun j _ ↦ hz_le_w j
    linarith only [hdiff, hsplit_z, hlow_w, hhi_w]
  -- Part 3: Energy bound `E(v) ≤ 2 E(w) + 20 ∑ w²`.
  have henergy_bd : airyDiscreteEnergy N hN1 (coupledCutoffIdx N) v ≤
      2 * airyDiscreteEnergy N hN1 (coupledCutoffIdx N) w + 20 * (∑ j : Fin N, (w j) ^ 2) := by
    rw [airyDiscreteEnergy_def, airyDiscreteEnergy_def]
    have hv_le_w : ∀ j : Fin N, (v j) ^ 2 ≤ (w j) ^ 2 := fun j ↦ by
      linarith only [hpyth j, sq_nonneg (z j)]
    have hv0 : (v ⟨0, hN1⟩) ^ 2 ≤ (w ⟨0, hN1⟩) ^ 2 := hv_le_w ⟨0, hN1⟩
    have hpot_le : ∑ i : Fin (N - 1) with i.val < coupledCutoffIdx N,
          (((i.val + 1 : ℕ) : ℝ) * airyMesh N) *
            ((v ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
              (v ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2) ≤
        ∑ i : Fin (N - 1) with i.val < coupledCutoffIdx N,
          (((i.val + 1 : ℕ) : ℝ) * airyMesh N) *
            ((w ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
              (w ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2) :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (add_le_add (hv_le_w _) (hv_le_w _)) (by positivity)
    have hgrad_le : (airyMesh N)⁻¹ ^ 2 * ∑ i : Fin (N - 1) with i.val < coupledCutoffIdx N,
          (v ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
            v ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 ≤
        2 * ((airyMesh N)⁻¹ ^ 2 * ∑ i : Fin (N - 1) with i.val < coupledCutoffIdx N,
          (w ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
            w ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2) +
        20 * (∑ j : Fin N, (w j) ^ 2) := by
      have hterm : ∀ i : Fin (N - 1),
          (airyMesh N)⁻¹ ^ 2 * (v ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
              v ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 ≤
          2 * ((airyMesh N)⁻¹ ^ 2 * (w ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
              w ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2) +
          20 * (w ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 := by
        intro i
        set a := w ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩
        set b := w ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩
        set α := imsPhase N L i.val
        set β := imsPhase N L (i.val + 1)
        have hsplit_v : v ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
            v ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ =
            Real.cos β * (b - a) + (Real.cos β - Real.cos α) * a := by
          dsimp only [v, a, b, α, β]; simp only [imsCutoffVec_def, imsCos_def]; ring
        have hsq2 : (Real.cos β * (b - a) + (Real.cos β - Real.cos α) * a) ^ 2 ≤
            2 * (Real.cos β) ^ 2 * (b - a) ^ 2 + 2 * (Real.cos β - Real.cos α) ^ 2 * a ^ 2 := by
          nlinarith only [sq_nonneg (Real.cos β * (b - a) - (Real.cos β - Real.cos α) * a)]
        have hcos1 : (Real.cos β) ^ 2 ≤ 1 := by
          have := Real.abs_cos_le_one β
          rw [← sq_abs]; nlinarith only [this, abs_nonneg (Real.cos β)]
        have hcos_lip : |Real.cos β - Real.cos α| ≤ |β - α| := by
          have h := Real.abs_cos_sub_cos_le β α
          exact h
        have hcos_sq : (Real.cos β - Real.cos α) ^ 2 ≤ 10 * (airyMesh N) ^ 2 := by
          have hba : |β - α| ≤ Real.pi * airyMesh N := hstep_le i.val
          have hpi_sq : Real.pi ^ 2 ≤ 10 := by nlinarith only [hpi, hpi_nn]
          rw [← sq_abs]
          calc |Real.cos β - Real.cos α| ^ 2 ≤ (Real.pi * airyMesh N) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) (hcos_lip.trans hba) 2
            _ = Real.pi ^ 2 * (airyMesh N) ^ 2 := by ring
            _ ≤ 10 * (airyMesh N) ^ 2 := mul_le_mul_of_nonneg_right hpi_sq (sq_nonneg _)
        have h1 : (v ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
            v ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 ≤
            2 * (b - a) ^ 2 + 20 * (airyMesh N) ^ 2 * a ^ 2 := by
          rw [hsplit_v]
          nlinarith only [hsq2, hcos1, hcos_sq, sq_nonneg (b - a), sq_nonneg a]
        have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg (airyMesh N)⁻¹)
        have hne : airyMesh N ≠ 0 := hh.ne'
        have hcancel : (airyMesh N)⁻¹ ^ 2 * (2 * (b - a) ^ 2 + 20 * (airyMesh N) ^ 2 * a ^ 2) =
            2 * ((airyMesh N)⁻¹ ^ 2 * (b - a) ^ 2) + 20 * a ^ 2 := by field_simp [hne]
        linarith only [hmul, hcancel]
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      have hsub_w : ∑ i : Fin (N - 1) with i.val < coupledCutoffIdx N,
            (w ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 ≤ ∑ j : Fin N, (w j) ^ 2 := by
        have hinj : Function.Injective (fun i : Fin (N - 1) ↦
            (⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ : Fin N)) :=
          fun a b hab ↦ Fin.ext (by simpa [Fin.ext_iff] using hab)
        rw [← Finset.sum_image (f := fun j : Fin N ↦ (w j) ^ 2) (fun a _ b _ h ↦ hinj h)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ sq_nonneg _)
      linarith only [hsub_w]
    have hw0_nn : 0 ≤ (airyMesh N)⁻¹ ^ 2 * (w ⟨0, hN1⟩) ^ 2 := by positivity
    have hpot_nn : 0 ≤ ∑ i : Fin (N - 1) with i.val < coupledCutoffIdx N,
        (((i.val + 1 : ℕ) : ℝ) * airyMesh N) *
          ((w ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
            (w ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hv0_mul := mul_le_mul_of_nonneg_left hv0 (sq_nonneg (airyMesh N)⁻¹)
    linarith only [hv0_mul, hgrad_le, hpot_le, hw0_nn, hpot_nn]
  exact ⟨by linarith only [hdet_ims, hW_add, htail_nonneg], hmass_bd, henergy_bd⟩

end ProbabilityTheory
