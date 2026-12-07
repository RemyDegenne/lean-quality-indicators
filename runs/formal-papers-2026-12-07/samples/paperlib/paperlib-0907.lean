public section

noncomputable section

namespace MeasureTheory

open Filter Metric Module Set TauCeti

open scoped ENNReal InnerProductSpace NNReal Topology

section DyadicEmbedding

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section CriticalEmbedding

variable [Nontrivial E]

theorem eLpNorm_critExp_le_gagliardoSeminorm {p s : ℝ} (hp : 1 ≤ p) (hs : 0 < s)
    (hsp : s * p < (Module.finrank ℝ E : ℝ)) {u : E → ℝ} (hu : MemWsp p s Set.univ u) :
    eLpNorm u (ENNReal.ofReal (fracSobolevCritExp (Module.finrank ℝ E) p s)) volume ≤
      ENNReal.ofReal (fracSobolevConst (Module.finrank ℝ E) p s) *
        ENNReal.ofReal (gagliardoSeminorm p s Set.univ u) := by
  set N : ℕ := Module.finrank ℝ E
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  set pStar : ℝ := fracSobolevCritExp N p s
  have hpStar_pos : 0 < pStar := fracSobolevCritExp_pos hp_pos hs hsp
  have hpStar0 : ENNReal.ofReal pStar ≠ 0 := (ENNReal.ofReal_pos.mpr hpStar_pos).ne'
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hu_lp : MemLp u (ENNReal.ofReal p) volume := by simpa using hu.memLp
  have hu_ae : u =ᵐ[volume] hu_lp.aestronglyMeasurable.aemeasurable.mk u :=
    hu_lp.aestronglyMeasurable.aemeasurable.ae_eq_mk
  have hu'_wsp : MemWsp p s Set.univ (hu_lp.aestronglyMeasurable.aemeasurable.mk u) :=
    hu.congr_ae (by simpa using hu_ae)
  rw [eLpNorm_congr_ae hu_ae, gagliardoSeminorm_congr_ae (by simpa using hu_ae)]
  generalize hu' : hu_lp.aestronglyMeasurable.aemeasurable.mk u = u' at hu'_wsp
  have hu'_m : Measurable u' :=
    hu' ▸ hu_lp.aestronglyMeasurable.aemeasurable.measurable_mk
  have hu'_lp : MemLp u' (ENNReal.ofReal p) volume := by simpa using hu'_wsp.memLp
  let w : ℕ → E → ℝ := fun k x ↦ min ((k : ℝ) + 1) (max (|u' x| - ((k : ℝ) + 1)⁻¹) 0)
  have hw_m : ∀ k : ℕ, Measurable (w k) := fun k ↦
    measurable_const.min (((continuous_abs.measurable.comp hu'_m).sub measurable_const).max
      measurable_const)
  have hw_nn : ∀ k : ℕ, ∀ x : E, 0 ≤ w k x := fun k x ↦ le_min (by positivity) (le_max_right _ _)
  have hw_le_abs : ∀ k : ℕ, ∀ x : E, w k x ≤ |u' x| := fun k x ↦
    (min_le_right _ _).trans (max_le (by linarith [(by positivity : 0 ≤ ((k : ℝ) + 1)⁻¹)])
      (abs_nonneg _))
  have hw_lip : ∀ k : ℕ, ∀ a b : ℝ,
      |min ((k : ℝ) + 1) (max (|a| - ((k : ℝ) + 1)⁻¹) 0) -
        min ((k : ℝ) + 1) (max (|b| - ((k : ℝ) + 1)⁻¹) 0)| ≤ 1 * |a - b| := fun k a b ↦ by
    rw [one_mul]
    have h1 :
        |min ((k : ℝ) + 1) (max (|a| - ((k : ℝ) + 1)⁻¹) 0) -
            min ((k : ℝ) + 1) (max (|b| - ((k : ℝ) + 1)⁻¹) 0)| ≤
          |max (|a| - ((k : ℝ) + 1)⁻¹) 0 - max (|b| - ((k : ℝ) + 1)⁻¹) 0| := by
      simpa using abs_min_sub_min_le_max ((k : ℝ) + 1) (max (|a| - ((k : ℝ) + 1)⁻¹) 0)
        ((k : ℝ) + 1) (max (|b| - ((k : ℝ) + 1)⁻¹) 0)
    have h2 :
        |max (|a| - ((k : ℝ) + 1)⁻¹) 0 - max (|b| - ((k : ℝ) + 1)⁻¹) 0| ≤
          |(|a| - ((k : ℝ) + 1)⁻¹) - (|b| - ((k : ℝ) + 1)⁻¹)| := by
      simpa using abs_max_sub_max_le_max (|a| - ((k : ℝ) + 1)⁻¹) 0 (|b| - ((k : ℝ) + 1)⁻¹) 0
    have h3 : |(|a| - ((k : ℝ) + 1)⁻¹) - (|b| - ((k : ℝ) + 1)⁻¹)| ≤ |a - b| := by
      rw [show (|a| - ((k : ℝ) + 1)⁻¹) - (|b| - ((k : ℝ) + 1)⁻¹) = |a| - |b| by ring]
      exact abs_abs_sub_abs_le a b
    exact h1.trans (h2.trans h3)
  have hw_wsp : ∀ k : ℕ, MemWsp p s Set.univ (w k) := fun k ↦ by
    rw [memWsp_iff, Measure.restrict_univ]
    refine ⟨?_, ?_⟩
    · refine hu'_lp.mono (hw_m k).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (hw_nn k x), Real.norm_eq_abs]; exact hw_le_abs k x
    · have hg := gagliardoEnergy_comp_le_of_lipschitz hp_pos.le s Set.univ zero_le_one
        (hw_lip k) u'
      simp only [ENNReal.ofReal_one, ENNReal.one_rpow, one_mul] at hg
      exact ne_top_of_le_ne_top hu'_wsp.gagliardoEnergy_ne_top hg
  have hw_sem_le :
      ∀ k : ℕ, gagliardoSeminorm p s Set.univ (w k) ≤ gagliardoSeminorm p s Set.univ u' :=
    fun k ↦ by
      have hg := gagliardoEnergy_comp_le_of_lipschitz hp_pos.le s Set.univ zero_le_one
        (hw_lip k) u'
      simp only [ENNReal.ofReal_one, ENNReal.one_rpow, one_mul] at hg
      rw [gagliardoSeminorm_def, gagliardoSeminorm_def]
      exact Real.rpow_le_rpow ENNReal.toReal_nonneg
        (ENNReal.toReal_mono hu'_wsp.gagliardoEnergy_ne_top hg) (one_div_pos.mpr hp_pos).le
  have hw_fin : ∀ k : ℕ, (volume : Measure E) {x : E | 0 < w k x} < ⊤ := fun k ↦ by
    set eps : ℝ≥0 := ⟨((k : ℝ) + 1)⁻¹, by positivity⟩
    have heps : eps ≠ 0 := fun h ↦ by
      have h1 : ((k : ℝ) + 1)⁻¹ = 0 := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) h
      have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      exact hpos.ne' h1
    have hsub : {x : E | 0 < w k x} ⊆ {x : E | eps ≤ ‖u' x‖₊} := fun x hx ↦ by
      have hpos : 0 < |u' x| - ((k : ℝ) + 1)⁻¹ :=
        (lt_max_iff.mp (lt_of_lt_of_le hx (min_le_right _ _))).resolve_right (lt_irrefl 0)
      change (eps : ℝ) ≤ ‖u' x‖
      rw [Real.norm_eq_abs]; exact (by linarith : ((k : ℝ) + 1)⁻¹ ≤ |u' x|)
    exact lt_of_le_of_lt (measure_mono hsub)
      (hu'_lp.meas_ge_lt_top hp0 ENNReal.ofReal_ne_top heps)
  have hw_mono : ∀ x : E, Monotone fun k : ℕ ↦ ‖w k x‖ₑ ^ pStar := fun x j k hjk ↦ by
    refine ENNReal.rpow_le_rpow ?_ hpStar_pos.le
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (hw_nn j x), abs_of_nonneg (hw_nn k x)]
    have hjk' : (j : ℝ) + 1 ≤ (k : ℝ) + 1 := by
      have : j + 1 ≤ k + 1 := Nat.add_le_add_right hjk 1
      exact_mod_cast this
    refine ENNReal.ofReal_le_ofReal (min_le_min hjk' (max_le_max ?_ le_rfl))
    linarith [inv_anti₀ (by positivity : (0 : ℝ) < (j : ℝ) + 1) hjk']
  have hw_iSup : ∀ x : E, (⨆ k : ℕ, ‖w k x‖ₑ ^ pStar) = ‖u' x‖ₑ ^ pStar := fun x ↦ by
    refine le_antisymm (iSup_le fun k ↦ ENNReal.rpow_le_rpow ?_ hpStar_pos.le) ?_
    · rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hw_nn k x)]
      exact ENNReal.ofReal_le_ofReal (hw_le_abs k x)
    · obtain ⟨k₀, hk₀⟩ := exists_nat_ge |u' x|
      have hevent : ∀ᶠ k in atTop, w k x = max (|u' x| - ((k : ℝ) + 1)⁻¹) 0 := by
        rw [eventually_atTop]
        refine ⟨k₀, fun k hk ↦ min_eq_right (max_le ?_ (by positivity))⟩
        have hle : |u' x| ≤ (k : ℝ) + 1 := hk₀.trans (by exact_mod_cast hk.trans (Nat.le_succ k))
        linarith [(by positivity : 0 ≤ ((k : ℝ) + 1)⁻¹)]
      have htend_w : Tendsto (fun k : ℕ ↦ w k x) atTop (𝓝 |u' x|) := by
        have hlim : Tendsto (fun k : ℕ ↦ max (|u' x| - ((k : ℝ) + 1)⁻¹) 0)
            atTop (𝓝 (max (|u' x| - 0) 0)) :=
          (tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))).max tendsto_const_nhds
        rw [sub_zero, max_eq_left (abs_nonneg (u' x))] at hlim
        exact hlim.congr' (hevent.mono fun _ h ↦ h.symm)
      have htend_en : Tendsto (fun k : ℕ ↦ ‖w k x‖ₑ ^ pStar) atTop (𝓝 (‖u' x‖ₑ ^ pStar)) := by
        have h1 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (w k x) ^ pStar) atTop
            (𝓝 (ENNReal.ofReal |u' x| ^ pStar)) :=
          ((ENNReal.continuous_rpow_const (y := pStar)).tendsto (ENNReal.ofReal |u' x|)).comp
            ((ENNReal.continuous_ofReal.tendsto |u' x|).comp htend_w)
        simpa only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hw_nn _ x)] using h1
      exact le_of_tendsto htend_en (Filter.Eventually.of_forall fun k ↦
        le_iSup (fun n : ℕ ↦ ‖w n x‖ₑ ^ pStar) k)
  have hint_sup : ∫⁻ x : E, ‖u' x‖ₑ ^ pStar ∂volume =
      ⨆ k : ℕ, ∫⁻ x : E, ‖w k x‖ₑ ^ pStar ∂volume := by
    rw [← lintegral_iSup (fun k ↦ ((hw_m k).eNorm).pow_const pStar) fun _ _ hjk x ↦ hw_mono x hjk]
    exact lintegral_congr fun x ↦ (hw_iSup x).symm
  have hbound_k : ∀ k : ℕ, ∫⁻ x : E, ‖w k x‖ₑ ^ pStar ∂volume ≤
      (ENNReal.ofReal (fracSobolevConst N p s) *
        ENNReal.ofReal (gagliardoSeminorm p s Set.univ u')) ^ pStar := fun k ↦ by
    have hle := (eLpNorm_critExp_le_of_bdd hp hs hsp (hw_m k) (hw_nn k) (fun x ↦ min_le_left _ _)
      (hw_fin k) (hw_wsp k)).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal (hw_sem_le k)) _)
    have hrpow := ENNReal.rpow_le_rpow hle hpStar_pos.le
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpStar0 ENNReal.ofReal_ne_top
      (hw_m k).aestronglyMeasurable, ENNReal.toReal_ofReal hpStar_pos.le,
      ← ENNReal.rpow_mul, one_div_mul_cancel hpStar_pos.ne', ENNReal.rpow_one] at hrpow
    exact hrpow
  have hu'_aem : AEStronglyMeasurable u' volume := hu'_m.aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpStar0 ENNReal.ofReal_ne_top hu'_aem,
    ENNReal.toReal_ofReal hpStar_pos.le]
  refine (ENNReal.rpow_le_rpow (hint_sup ▸ iSup_le hbound_k)
    (one_div_pos.mpr hpStar_pos).le).trans_eq ?_
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hpStar_pos.ne', ENNReal.rpow_one]

end CriticalEmbedding
end DyadicEmbedding
end MeasureTheory
end
end
