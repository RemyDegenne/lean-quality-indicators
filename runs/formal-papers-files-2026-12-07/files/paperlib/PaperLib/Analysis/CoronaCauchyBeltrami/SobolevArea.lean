module

public import PaperLib.Analysis.CoronaCauchyBeltrami.BeurlingNorm
public import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiPullback.Quasiconformal
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Sobolev.Local.Morrey

/-!
# Equicontinuous Subsequences, Lusin `(N)`, Area Formula, and ACL Limits

This module provides four general analytic tools on `ℂ` used to pass from smooth compactly
supported Beltrami diffeomorphisms to arbitrary `L^∞` Beltrami homeomorphisms:
- `Complex.sobolev_subseq_tendstoUnif_closedBall`: diagonal subsequence extraction on `ℂ`
  for uniformly displaced, uniformly Hölder sequences of planar maps.
- `Complex.measure_image_null_of_tendstoUniformlyOn_contDiff`: Lusin's `(N)` condition for
  locally uniform limits of `C¹` maps with uniform local `Lᵖ` (`p > 2`) derivative bounds.
- `Complex.area_formula_and_ae_jacobian_pos_of_lusinN`: the exact planar area formula and
  almost-everywhere positivity of the complex Jacobian for a homeomorphism `f : ℂ ≃ₜ ℂ`
  satisfying Lusin `(N)` together with its inverse.
- `Complex.absolutelyContinuousOnInterval_of_eq_add_intervalIntegral` and
  `Complex.isACLOn_of_tendstoUniformlyOn_contDiff`: planar `IsACLOn` permanence under locally
  uniform convergence of `C¹` maps with `L¹_loc` derivative convergence.
-/

open scoped ComplexConjugate ENNReal NNReal Topology
open Filter MeasureTheory Metric Set TopologicalSpace

namespace Complex

@[expose] public section

/-! ### Part 1: Diagonal subsequence extraction for uniformly Hölder planar maps -/

/-- **Diagonal Arzelà–Ascoli on `ℂ`**: given a sequence `u : ℕ → ℂ → ℂ` with uniform
displacement `‖u n z - z‖ ≤ M` and uniform Hölder modulus
`dist (u n x - x) (u n y - y) ≤ C * dist x y ^ α` (`α > 0`), there exist a strictly increasing
subsequence `φ : ℕ → ℕ` and a continuous limit `g : ℂ → ℂ` with `u (φ k) → g` uniformly
on every `closedBall 0 R`. -/
theorem sobolev_subseq_tendstoUnif_closedBall {u : ℕ → ℂ → ℂ} {M C α : ℝ}
    (hC : 0 ≤ C) (hα : 0 < α)
    (hdisp : ∀ n z, ‖u n z - z‖ ≤ M)
    (hhol : ∀ n x y, dist (u n x - x) (u n y - y) ≤ C * dist x y ^ α) :
    ∃ (φ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono φ ∧ Continuous g ∧
      ∀ R : ℝ, TendstoUniformlyOn (fun k ↦ u (φ k)) g atTop (closedBall 0 R) := by
  let v : ℕ → ℂ → ℂ := fun n z ↦ u n z - z
  have hv_mem : ∀ n z, v n z ∈ closedBall (0 : ℂ) M := fun n z ↦ by
    rw [mem_closedBall, dist_zero_right]
    exact hdisp n z
  obtain ⟨q, hq_dense⟩ := TopologicalSpace.exists_dense_seq ℂ
  -- Step 1: Inductively extract nested subsequences converging at `q 0, q 1, ...`.
  have hstep : ∀ (ψ : ℕ → ℕ) (m : ℕ), StrictMono ψ →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
        ∃ w : ℂ, Tendsto (fun k ↦ v (ψ (σ k)) (q m)) atTop (𝓝 w) := by
    intro ψ m _
    obtain ⟨w, -, σ, hσ_mono, hσ_tend⟩ := (isCompact_closedBall (0 : ℂ) M).tendsto_subseq
      (fun k ↦ hv_mem (ψ k) (q m))
    exact ⟨σ, hσ_mono, w, hσ_tend⟩
  -- Build the nested family `(ψ m, hψ_mono m)` by recursion on `m`.
  let recSeq : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} :=
    Nat.rec ⟨id, strictMono_id⟩ fun m prev ↦
      let σ := Classical.choose (hstep prev.1 m prev.2)
      let hσ := (Classical.choose_spec (hstep prev.1 m prev.2)).1
      ⟨prev.1 ∘ σ, prev.2.comp hσ⟩
  let ψ : ℕ → ℕ → ℕ := fun m ↦ (recSeq m).1
  have hψ_mono : ∀ m, StrictMono (ψ m) := fun m ↦ (recSeq m).2
  have hψ_conv : ∀ m, ∃ w : ℂ,
      Tendsto (fun k ↦ v (ψ (m + 1) k) (q m)) atTop (𝓝 w) := fun m ↦
    (Classical.choose_spec (hstep (recSeq m).1 m (recSeq m).2)).2
  have hψ_sub : ∀ m₁ m₂, m₁ ≤ m₂ →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ ψ m₂ = ψ m₁ ∘ τ := by
    intro m₁ m₂ hle
    induction hle with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step m hle ih =>
      obtain ⟨τ, hτ_mono, hτ_eq⟩ := ih
      let σ := Classical.choose (hstep (recSeq m).1 m (recSeq m).2)
      have hσ_mono : StrictMono σ :=
        (Classical.choose_spec (hstep (recSeq m).1 m (recSeq m).2)).1
      refine ⟨τ ∘ σ, hτ_mono.comp hσ_mono, ?_⟩
      change (recSeq m).1 ∘ σ = ψ m₁ ∘ (τ ∘ σ)
      change ψ m = ψ m₁ ∘ τ at hτ_eq
      change ψ m ∘ σ = ψ m₁ ∘ (τ ∘ σ)
      rw [hτ_eq]; rfl
  let φ : ℕ → ℕ := fun k ↦ ψ k k
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    let σ := Classical.choose (hstep (recSeq k).1 k (recSeq k).2)
    have hσ_mono : StrictMono σ := (Classical.choose_spec (hstep (recSeq k).1 k (recSeq k).2)).1
    have hge : k + 1 ≤ σ (k + 1) := hσ_mono.id_le (k + 1)
    have hlt : k < σ (k + 1) := lt_of_lt_of_le (Nat.lt_succ_self k) hge
    exact (hψ_mono k) hlt
  -- At each dense point `q m`, `k ↦ v (φ k) (q m)` converges.
  have hφ_conv_q : ∀ m : ℕ, ∃ w : ℂ,
      Tendsto (fun k ↦ v (φ k) (q m)) atTop (𝓝 w) := by
    intro m
    obtain ⟨w, hw⟩ := hψ_conv m
    refine ⟨w, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hw ε hε
    refine ⟨max N (m + 1), fun k hk ↦ ?_⟩
    have hm1 : m + 1 ≤ k := le_of_max_le_right hk
    obtain ⟨τ, hτ_mono, hτ_eq⟩ := hψ_sub (m + 1) k hm1
    have hfk : φ k = ψ (m + 1) (τ k) := congrFun hτ_eq k
    rw [hfk]
    exact hN (τ k) ((le_of_max_le_left hk).trans (hτ_mono.id_le k))
  -- Step 2: Uniform equicontinuity on `ℂ` from the uniform Hölder bound.
  have hequi : ∀ ε > 0, ∃ δ > 0, ∀ n x y, dist x y < δ → dist (v n x) (v n y) < ε := by
    intro ε hε
    by_cases hC0 : C = 0
    · refine ⟨1, one_pos, fun n x y _ ↦ ?_⟩
      calc dist (v n x) (v n y) ≤ C * dist x y ^ α := hhol n x y
        _ = 0 := by rw [hC0, zero_mul]
        _ < ε := hε
    · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
      set δ : ℝ := (ε / (2 * C)) ^ α⁻¹
      have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
      refine ⟨δ, hδ_pos, fun n x y hxy ↦ ?_⟩
      have hrp : dist x y ^ α ≤ δ ^ α :=
        Real.rpow_le_rpow dist_nonneg hxy.le hα.le
      have hδα : δ ^ α = ε / (2 * C) := by
        simp only [δ]
        rw [← Real.rpow_mul (by positivity : 0 ≤ ε / (2 * C)), inv_mul_cancel₀ hα.ne',
          Real.rpow_one]
      calc dist (v n x) (v n y) ≤ C * dist x y ^ α := hhol n x y
        _ ≤ C * δ ^ α := mul_le_mul_of_nonneg_left hrp hC
        _ = ε / 2 := by rw [hδα]; field_simp [hCpos.ne']
        _ < ε := half_lt_self hε
  -- Step 3: Pointwise Cauchy at every `z ∈ ℂ`, hence pointwise limit `vlim`.
  have hCauchy_pt : ∀ z : ℂ, CauchySeq (fun k ↦ v (φ k) z) := by
    intro z
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := hequi (ε / 3) (by positivity)
    obtain ⟨_, ⟨m, rfl⟩, hm⟩ := Metric.mem_closure_iff.1 (hq_dense z) δ hδ_pos
    obtain ⟨w, hw⟩ := hφ_conv_q m
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hw.cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun j hj k hk ↦ ?_⟩
    have h1 := hδ (φ j) z (q m) hm
    have h2 := hN j hj k hk
    have h3 := hδ (φ k) (q m) z (by rwa [dist_comm])
    have htri := dist_triangle4 (v (φ j) z) (v (φ j) (q m)) (v (φ k) (q m)) (v (φ k) z)
    linarith
  have hex_lim : ∀ z : ℂ, ∃ w : ℂ,
      Tendsto (fun k ↦ v (φ k) z) atTop (𝓝 w) := fun z ↦
    cauchySeq_tendsto_of_complete (hCauchy_pt z)
  choose vlim hvlim using hex_lim
  -- `vlim` inherits the same Hölder bound, hence is continuous.
  have hvlim_hol : ∀ x y : ℂ, dist (vlim x) (vlim y) ≤ C * dist x y ^ α := fun x y ↦
    le_of_tendsto ((hvlim x).dist (hvlim y)) (Eventually.of_forall fun k ↦ hhol (φ k) x y)
  have hvlim_cont : Continuous vlim := by
    rw [Metric.continuous_iff]
    intro x ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := hequi (ε / 2) (by positivity)
    refine ⟨δ, hδ_pos, fun y hy ↦ ?_⟩
    have hle : dist (vlim y) (vlim x) ≤ ε / 2 :=
      le_of_tendsto ((hvlim y).dist (hvlim x))
        (Eventually.of_forall fun k ↦ (hδ (φ k) y x hy).le)
    linarith
  -- Step 4: Uniform convergence on every compact `closedBall 0 R`.
  let g : ℂ → ℂ := fun z ↦ z + vlim z
  refine ⟨φ, g, hφ_mono, continuous_id.add hvlim_cont, fun R ↦ ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := hequi (ε / 4) (by positivity)
  obtain ⟨F, hF⟩ := (isCompact_closedBall (0 : ℂ) R).elim_finite_subcover
    (fun m : ℕ ↦ ball (q m) δ) (fun _ ↦ isOpen_ball) fun z _ ↦ by
      obtain ⟨_, ⟨m, rfl⟩, hm⟩ := Metric.mem_closure_iff.1 (hq_dense z) δ hδ_pos
      exact mem_iUnion.2 ⟨m, by rw [mem_ball]; exact hm⟩
  have hF_ev : ∀ᶠ k in atTop, ∀ m ∈ F, dist (vlim (q m)) (v (φ k) (q m)) < ε / 4 := by
    refine (Filter.eventually_all_finset F).2 fun m _ ↦ ?_
    exact (Metric.tendsto_nhds.1 (hvlim (q m)) (ε / 4) (by positivity)).mono fun k hk ↦ by
      rwa [dist_comm]
  filter_upwards [hF_ev] with k hk z hz
  obtain ⟨m, hmF, hzm⟩ := mem_iUnion₂.1 (hF hz)
  rw [mem_ball] at hzm
  have h1 : dist (vlim z) (vlim (q m)) ≤ ε / 4 :=
    le_of_tendsto ((hvlim z).dist (hvlim (q m)))
      (Eventually.of_forall fun j ↦ (hδ (φ j) z (q m) hzm).le)
  have h2 : dist (vlim (q m)) (v (φ k) (q m)) < ε / 4 := hk m hmF
  have h3 : dist (v (φ k) (q m)) (v (φ k) z) < ε / 4 := hδ (φ k) (q m) z (by rwa [dist_comm])
  have hdist_eq : dist (g z) (u (φ k) z) = dist (vlim z) (v (φ k) z) := by
    simp only [g, v, dist_eq_norm]
    congr 1; ring
  rw [hdist_eq]
  have htri := dist_triangle4 (vlim z) (vlim (q m)) (v (φ k) (q m)) (v (φ k) z)
  linarith

/-! ### Part 2: Lusin `(N)` condition for locally uniform `C¹` limits with uniform `Lᵖ` bounds -/

/-- Auxiliary: Lebesgue measure of an open axis-parallel square `(a*s, (a+1)*s) × (b*s, (b+1)*s)`
is `ENNReal.ofReal (s ^ 2)` for `0 ≤ s`. -/
private theorem volume_openGridSquare {s : ℝ} (hs : 0 ≤ s) (a b : ℤ) :
    volume {z : ℂ | z.re ∈ Ioo ((a : ℝ) * s) (((a : ℝ) + 1) * s) ∧
      z.im ∈ Ioo ((b : ℝ) * s) (((b : ℝ) + 1) * s)} = ENNReal.ofReal (s ^ 2) := by
  have hpre : {z : ℂ | z.re ∈ Ioo ((a : ℝ) * s) (((a : ℝ) + 1) * s) ∧
      z.im ∈ Ioo ((b : ℝ) * s) (((b : ℝ) + 1) * s)} =
      Complex.measurableEquivRealProd ⁻¹'
        (Ioo ((a : ℝ) * s) (((a : ℝ) + 1) * s) ×ˢ
          Ioo ((b : ℝ) * s) (((b : ℝ) + 1) * s)) := by
    ext z; rfl
  rw [hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
  have h1 : ((a : ℝ) + 1) * s - (a : ℝ) * s = s := by ring
  have h2 : ((b : ℝ) + 1) * s - (b : ℝ) * s = s := by ring
  rw [h1, h2, ← ENNReal.ofReal_mul hs, sq]

/-- Grid-covering step for Lusin `(N)`: given an open set `U ⊆ ball 0 (R₀ + 1)` of measure
`< δ`, bound the measure of `g '' (N₀ ∩ {z ∈ U | ball z (6 * 2^{-m}) ⊆ U})` using Morrey's
estimate on `C¹` approximants and weighted Young's inequality. -/
private theorem measure_image_grid_bound {p : ℝ≥0∞}
    (hp2 : 2 < p) (hptop : p ≠ ⊤) {u : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hu_cd : ∀ n, ContDiff ℝ 1 (u n))
    (hu_tend : ∀ R : ℝ, TendstoUniformlyOn u g atTop (closedBall 0 R))
    {C_mor R₀ M δ : ℝ} (hC_mor_pos : 0 < C_mor)
    (hM : ∀ n, (eLpNorm (fderiv ℝ (u n)) p
      (volume.restrict (closedBall 0 (R₀ + 2)))).toReal ≤ M)
    (hMor : ∀ {Ω : Opens ℂ} {v : ℂ → ℂ} {D : ℂ → ℂ →L[ℝ] ℂ},
      TauCeti.MemWkpLoc p Ω 1 v → TauCeti.HasWeakFDerivOn volume Ω v D →
      ∀ {x y : ℂ}, closedBall x (2 * dist x y) ⊆ Ω →
        dist (TauCeti.MeasureTheory.preciseRepresentative volume v x)
          (TauCeti.MeasureTheory.preciseRepresentative volume v y) ≤
          C_mor * (eLpNorm D p (volume.restrict (ball x (2 * dist x y)))).toReal *
            dist x y ^ (((1 : ℝ≥0∞) - 2 / p).toNNReal : ℝ))
    (hδ_pos : 0 < δ) {N₀ U : Set ℂ} (hU_sub : U ⊆ ball (0 : ℂ) (R₀ + 1))
    (hU_lt : volume U < ENNReal.ofReal δ) (m : ℕ) :
    volume (g '' (N₀ ∩ {z ∈ U | ball z (6 * ((2 : ℝ)⁻¹ ^ m)) ⊆ U})) ≤
      ENNReal.ofReal ((2 * Real.pi * C_mor ^ 2 *
        (121 * M ^ p.toReal + 1) ^ (2 / p.toReal)) * δ ^ (1 - 2 / p.toReal)) := by
  classical
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_two.trans hp2).ne' hptop
  have hp2_real : 2 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal (by norm_num) hptop).2 hp2
  have hθ_pos : 0 < 2 / p.toReal := by positivity
  have hθ_lt1 : 2 / p.toReal < 1 := (div_lt_one hp_pos).2 hp2_real
  have hα_pos : 0 < 1 - 2 / p.toReal := sub_pos.2 hθ_lt1
  have hexp_eq : (((1 : ℝ≥0∞) - 2 / p).toNNReal : ℝ) = 1 - 2 / p.toReal := by
    have hdiv_le : (2 : ℝ≥0∞) / p ≤ 1 := ENNReal.div_le_of_le_mul (by simpa using hp2.le)
    rw [ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_sub_of_le hdiv_le ENNReal.one_ne_top,
      ENNReal.toReal_one, ENNReal.toReal_div, ENNReal.toReal_ofNat]
  set R₁ : ℝ := R₀ + 2
  set A : ℝ := 121 * M ^ p.toReal + 1
  have hM_nn : 0 ≤ M := le_trans ENNReal.toReal_nonneg (hM 0)
  have hA_pos : 0 < A := by positivity
  set C_tot : ℝ := 2 * Real.pi * C_mor ^ 2 * A ^ (2 / p.toReal)
  have hC_tot_nn : 0 ≤ C_tot := by positivity
  let Um : Set ℂ := {z ∈ U | ball z (6 * ((2 : ℝ)⁻¹ ^ m)) ⊆ U}
  set s : ℝ := (2 : ℝ)⁻¹ ^ m
  have hs_pos : 0 < s := by positivity
  have hs_le1 : s ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  let Q : ℤ → ℤ → Set ℂ := fun a b ↦
    closedComplexRect ((a : ℝ) * s) (((a : ℝ) + 1) * s) ((b : ℝ) * s) (((b : ℝ) + 1) * s)
  let Qo : ℤ → ℤ → Set ℂ := fun a b ↦
    {z : ℂ | z.re ∈ Ioo ((a : ℝ) * s) (((a : ℝ) + 1) * s) ∧
      z.im ∈ Ioo ((b : ℝ) * s) (((b : ℝ) + 1) * s)}
  let c : ℤ → ℤ → ℂ := fun a b ↦
    ((((a : ℝ) + 1 / 2) * s : ℝ) : ℂ) + ((((b : ℝ) + 1 / 2) * s : ℝ) : ℂ) * I
  have hQ_ball : ∀ a b : ℤ, Q a b ⊆ closedBall (c a b) s := by
    intro a b z ⟨hre, him⟩
    rw [mem_closedBall, dist_eq_norm]
    have h1 : |z.re - (c a b).re| ≤ s / 2 := by
      simp only [c, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero]
      rw [abs_le]
      constructor <;> linarith [hre.1, hre.2]
    have h2 : |z.im - (c a b).im| ≤ s / 2 := by
      simp only [c, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add]
      rw [abs_le]
      constructor <;> linarith [him.1, him.2]
    have hsq : ‖z - c a b‖ ^ 2 ≤ s ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im]
      have ha1 : (z.re - (c a b).re) ^ 2 ≤ (s / 2) ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (z.re - (c a b).re)]) h1
      have ha2 : (z.im - (c a b).im) ^ 2 ≤ (s / 2) ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (z.im - (c a b).im)]) h2
      nlinarith
    nlinarith [norm_nonneg (z - c a b)]
  set K : ℤ := ⌈(R₀ + 1) / s⌉ + 1
  let grid : Finset (ℤ × ℤ) := Finset.Icc (-K) K ×ˢ Finset.Icc (-K) K
  let F : Finset (ℤ × ℤ) := grid.filter (fun ab ↦ (Q ab.1 ab.2 ∩ Um).Nonempty)
  have hUm_cov : Um ⊆ ⋃ ab ∈ F, Q ab.1 ab.2 := by
    intro z hz
    set a : ℤ := ⌊z.re / s⌋
    set b : ℤ := ⌊z.im / s⌋
    have hzQ : z ∈ Q a b := by
      have ha1 : (a : ℝ) ≤ z.re / s := Int.floor_le _
      have ha2 : z.re / s ≤ (a : ℝ) + 1 := (Int.lt_floor_add_one _).le
      have hb1 : (b : ℝ) ≤ z.im / s := Int.floor_le _
      have hb2 : z.im / s ≤ (b : ℝ) + 1 := (Int.lt_floor_add_one _).le
      exact ⟨⟨(le_div_iff₀ hs_pos).1 ha1, (div_le_iff₀ hs_pos).1 ha2⟩,
        ⟨(le_div_iff₀ hs_pos).1 hb1, (div_le_iff₀ hs_pos).1 hb2⟩⟩
    have hznorm : ‖z‖ < R₀ + 1 := by
      simpa [mem_ball, dist_zero_right] using hU_sub hz.1
    have ha_abs : |z.re / s| ≤ (R₀ + 1) / s := by
      rw [abs_div, abs_of_pos hs_pos]
      exact div_le_div_of_nonneg_right ((Complex.abs_re_le_norm z).trans hznorm.le) hs_pos.le
    have hb_abs : |z.im / s| ≤ (R₀ + 1) / s := by
      rw [abs_div, abs_of_pos hs_pos]
      exact div_le_div_of_nonneg_right ((Complex.abs_im_le_norm z).trans hznorm.le) hs_pos.le
    have hK_ge : (R₀ + 1) / s ≤ (⌈(R₀ + 1) / s⌉ : ℝ) := Int.le_ceil _
    have ha_mem : a ∈ Finset.Icc (-K) K := by
      rw [Finset.mem_Icc]
      have h1 : (-(K : ℝ)) < (a : ℝ) := by
        have := Int.lt_floor_add_one (z.re / s)
        have := (abs_le.1 ha_abs).1
        simp only [K, Int.cast_add, Int.cast_one]
        linarith
      have h2 : (a : ℝ) ≤ (K : ℝ) := by
        have := Int.floor_le (z.re / s)
        have := (abs_le.1 ha_abs).2
        simp only [K, Int.cast_add, Int.cast_one]
        linarith
      exact ⟨by exact_mod_cast h1.le, by exact_mod_cast h2⟩
    have hb_mem : b ∈ Finset.Icc (-K) K := by
      rw [Finset.mem_Icc]
      have h1 : (-(K : ℝ)) < (b : ℝ) := by
        have := Int.lt_floor_add_one (z.im / s)
        have := (abs_le.1 hb_abs).1
        simp only [K, Int.cast_add, Int.cast_one]
        linarith
      have h2 : (b : ℝ) ≤ (K : ℝ) := by
        have := Int.floor_le (z.im / s)
        have := (abs_le.1 hb_abs).2
        simp only [K, Int.cast_add, Int.cast_one]
        linarith
      exact ⟨by exact_mod_cast h1.le, by exact_mod_cast h2⟩
    have hab_F : (a, b) ∈ F :=
      Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha_mem, hb_mem⟩, ⟨z, hzQ, hz⟩⟩
    exact mem_iUnion₂.2 ⟨(a, b), hab_F, hzQ⟩
  have hF_ball_sub : ∀ ab ∈ F, ball (c ab.1 ab.2) (4 * s) ⊆ U := by
    intro ab hab
    obtain ⟨z₀, hz₀Q, hz₀Um⟩ := (Finset.mem_filter.1 hab).2
    have hdist_c : dist (c ab.1 ab.2) z₀ ≤ s := by
      rw [dist_comm]; exact mem_closedBall.1 (hQ_ball ab.1 ab.2 hz₀Q)
    have hsub : ball (c ab.1 ab.2) (4 * s) ⊆ ball z₀ (6 * s) := fun w hw ↦ by
      rw [mem_ball] at hw ⊢
      have := dist_triangle w (c ab.1 ab.2) z₀
      linarith
    exact hsub.trans hz₀Um.2
  have hF_ball_R₁ : ∀ ab ∈ F, ball (c ab.1 ab.2) (4 * s) ⊆ closedBall 0 R₁ :=
    fun ab hab ↦ (hF_ball_sub ab hab).trans (hU_sub.trans
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))))
  have hF_area : (F.card : ℝ) * s ^ 2 ≤ δ := by
    have hdisj : PairwiseDisjoint (F : Set (ℤ × ℤ)) (fun ab ↦ Qo ab.1 ab.2) := by
      intro ab₁ _ ab₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro z hz₁ hz₂
      apply hne
      have hre : ab₁.1 = ab₂.1 := by
        by_contra h
        rcases lt_or_gt_of_ne h with hlt | hgt
        · have hle : (ab₁.1 : ℝ) + 1 ≤ (ab₂.1 : ℝ) := by
            exact_mod_cast Int.add_one_le_iff.2 hlt
          have : ((ab₁.1 : ℝ) + 1) * s ≤ (ab₂.1 : ℝ) * s :=
            mul_le_mul_of_nonneg_right hle hs_pos.le
          linarith [hz₁.1.2, hz₂.1.1]
        · have hle : (ab₂.1 : ℝ) + 1 ≤ (ab₁.1 : ℝ) := by
            exact_mod_cast Int.add_one_le_iff.2 hgt
          have : ((ab₂.1 : ℝ) + 1) * s ≤ (ab₁.1 : ℝ) * s :=
            mul_le_mul_of_nonneg_right hle hs_pos.le
          linarith [hz₂.1.2, hz₁.1.1]
      have him : ab₁.2 = ab₂.2 := by
        by_contra h
        rcases lt_or_gt_of_ne h with hlt | hgt
        · have hle : (ab₁.2 : ℝ) + 1 ≤ (ab₂.2 : ℝ) := by
            exact_mod_cast Int.add_one_le_iff.2 hlt
          have : ((ab₁.2 : ℝ) + 1) * s ≤ (ab₂.2 : ℝ) * s :=
            mul_le_mul_of_nonneg_right hle hs_pos.le
          linarith [hz₁.2.2, hz₂.2.1]
        · have hle : (ab₂.2 : ℝ) + 1 ≤ (ab₁.2 : ℝ) := by
            exact_mod_cast Int.add_one_le_iff.2 hgt
          have : ((ab₂.2 : ℝ) + 1) * s ≤ (ab₁.2 : ℝ) * s :=
            mul_le_mul_of_nonneg_right hle hs_pos.le
          linarith [hz₂.2.2, hz₁.2.1]
      exact Prod.ext hre him
    have hmeas : ∀ ab ∈ F, MeasurableSet (Qo ab.1 ab.2) := fun ab _ ↦
      (continuous_re.measurable measurableSet_Ioo).inter
        (continuous_im.measurable measurableSet_Ioo)
    have hsubU : (⋃ ab ∈ F, Qo ab.1 ab.2) ⊆ U := by
      intro z hz
      obtain ⟨ab, hab, hzQo⟩ := mem_iUnion₂.1 hz
      have hzQ : z ∈ Q ab.1 ab.2 := ⟨Ioo_subset_Icc_self hzQo.1, Ioo_subset_Icc_self hzQo.2⟩
      have hzB : z ∈ ball (c ab.1 ab.2) (4 * s) :=
        (closedBall_subset_ball (by linarith)) (hQ_ball ab.1 ab.2 hzQ)
      exact hF_ball_sub ab hab hzB
    have hvol_eq :
        ∑ ab ∈ F, volume (Qo ab.1 ab.2) = ENNReal.ofReal ((F.card : ℝ) * s ^ 2) := by
      have hterm : ∀ ab ∈ F, volume (Qo ab.1 ab.2) = ENNReal.ofReal (s ^ 2) := fun ab _ ↦
        volume_openGridSquare hs_pos.le ab.1 ab.2
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have hvol_le : ENNReal.ofReal ((F.card : ℝ) * s ^ 2) ≤ ENNReal.ofReal δ := by
      rw [← hvol_eq, ← measure_biUnion_finset hdisj hmeas]
      exact (measure_mono hsubU).trans hU_lt.le
    exact (ENNReal.ofReal_le_ofReal_iff hδ_pos.le).1 hvol_le
  have hoverlap : ∀ w : ℂ,
      (F.filter (fun ab ↦ w ∈ ball (c ab.1 ab.2) (4 * s))).card ≤ 121 := by
    intro w
    set aw : ℤ := ⌊w.re / s⌋
    set bw : ℤ := ⌊w.im / s⌋
    let box : Finset (ℤ × ℤ) :=
      Finset.Icc (aw - 5) (aw + 5) ×ˢ Finset.Icc (bw - 5) (bw + 5)
    have hsub_box : F.filter (fun ab ↦ w ∈ ball (c ab.1 ab.2) (4 * s)) ⊆ box := by
      intro ab hab
      have hwB : dist w (c ab.1 ab.2) < 4 * s := mem_ball.1 (Finset.mem_filter.1 hab).2
      have hre_dist : |w.re - ((ab.1 : ℝ) + 1 / 2) * s| < 4 * s := by
        have h1 : |w.re - (c ab.1 ab.2).re| ≤ ‖w - c ab.1 ab.2‖ := by
          rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
        have h2 : (c ab.1 ab.2).re = ((ab.1 : ℝ) + 1 / 2) * s := by simp [c]
        rw [← h2]; exact h1.trans_lt (by rwa [← dist_eq_norm])
      have him_dist : |w.im - ((ab.2 : ℝ) + 1 / 2) * s| < 4 * s := by
        have h1 : |w.im - (c ab.1 ab.2).im| ≤ ‖w - c ab.1 ab.2‖ := by
          rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _
        have h2 : (c ab.1 ab.2).im = ((ab.2 : ℝ) + 1 / 2) * s := by simp [c]
        rw [← h2]; exact h1.trans_lt (by rwa [← dist_eq_norm])
      have ha_div : |w.re / s - ((ab.1 : ℝ) + 1 / 2)| < 4 := by
        have h1 : |w.re - ((ab.1 : ℝ) + 1 / 2) * s| / |s| < 4 := by
          rw [abs_of_pos hs_pos]; exact (div_lt_iff₀ hs_pos).2 hre_dist
        rwa [← abs_div, sub_div, mul_div_cancel_right₀ _ hs_pos.ne'] at h1
      have hb_div : |w.im / s - ((ab.2 : ℝ) + 1 / 2)| < 4 := by
        have h1 : |w.im - ((ab.2 : ℝ) + 1 / 2) * s| / |s| < 4 := by
          rw [abs_of_pos hs_pos]; exact (div_lt_iff₀ hs_pos).2 him_dist
        rwa [← abs_div, sub_div, mul_div_cancel_right₀ _ hs_pos.ne'] at h1
      have ha_low : ((aw - 5 : ℤ) : ℝ) < (ab.1 : ℝ) := by
        have := (abs_lt.1 ha_div).2
        have := Int.floor_le (w.re / s)
        push_cast; linarith
      have ha_high : (ab.1 : ℝ) < ((aw + 5 : ℤ) : ℝ) := by
        have := (abs_lt.1 ha_div).1
        have := Int.lt_floor_add_one (w.re / s)
        push_cast; linarith
      have hb_low : ((bw - 5 : ℤ) : ℝ) < (ab.2 : ℝ) := by
        have := (abs_lt.1 hb_div).2
        have := Int.floor_le (w.im / s)
        push_cast; linarith
      have hb_high : (ab.2 : ℝ) < ((bw + 5 : ℤ) : ℝ) := by
        have := (abs_lt.1 hb_div).1
        have := Int.lt_floor_add_one (w.im / s)
        push_cast; linarith
      exact Finset.mem_product.2
        ⟨Finset.mem_Icc.2 ⟨by exact_mod_cast ha_low.le, by exact_mod_cast ha_high.le⟩,
          Finset.mem_Icc.2 ⟨by exact_mod_cast hb_low.le, by exact_mod_cast hb_high.le⟩⟩
    have hcard_box : box.card = 121 := by
      simp only [box, Finset.card_product, Int.card_Icc]
      have h1 : aw + 5 + 1 - (aw - 5) = 11 := by omega
      have h2 : bw + 5 + 1 - (bw - 5) = 11 := by omega
      rw [h1, h2]
      rfl
    exact (Finset.card_le_card hsub_box).trans_eq hcard_box
  -- For every `η > 0`, pick `n` with `dist (u n) g ≤ η` on `closedBall 0 R₁` and sum.
  have hη_bound : ∀ η : ℝ, 0 < η →
      volume (g '' (N₀ ∩ Um)) ≤
        ENNReal.ofReal (8 * Real.pi * (F.card : ℝ) * η ^ 2 +
          C_tot * δ ^ (1 - 2 / p.toReal)) := by
    intro η hη_pos
    obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.1 (hu_tend R₁) η hη_pos).exists
    have hn_dist : ∀ z ∈ closedBall (0 : ℂ) R₁, dist (u n z) (g z) ≤ η := fun z hz ↦ by
      rw [dist_comm]; exact (hn z hz).le
    have hfd_cont : Continuous (fderiv ℝ (u n)) := (hu_cd n).continuous_fderiv one_ne_zero
    have hweak_n : TauCeti.HasWeakFDerivOn volume ⊤ (u n) (fderiv ℝ (u n)) :=
      TauCeti.hasWeakFDerivOn_of_differentiableOn
        (hfd_cont.continuousOn.locallyIntegrableOn MeasurableSet.univ)
        (fun z _ ↦ (hu_cd n).differentiable one_ne_zero z)
    have hW1p_n : TauCeti.MemWkpLoc p (⊤ : Opens ℂ) 1 (u n) := by
      rw [TauCeti.memWkpLoc_succ_iff_of_isOpen]
      exact ⟨(hu_cd n).continuous.continuousOn.memLpLoc, fderiv ℝ (u n), hweak_n,
        by rw [TauCeti.memWkpLoc_zero_iff]; exact hfd_cont.continuousOn.memLpLoc⟩
    have hpr_n : TauCeti.MeasureTheory.preciseRepresentative volume (u n) = u n :=
      TauCeti.MeasureTheory.preciseRepresentative_eq_self_of_continuous
        (hu_cd n).continuous.locallyIntegrable (hu_cd n).continuous
    let J : ℤ × ℤ → ℝ := fun ab ↦
      (∫⁻ w in ball (c ab.1 ab.2) (4 * s),
        ‖fderiv ℝ (u n) w‖ₑ ^ p.toReal ∂volume).toReal
    have hmem_R₁ : MemLp (fderiv ℝ (u n)) p (volume.restrict (closedBall 0 R₁)) :=
      (TauCeti.memLpLoc_iff.1 hfd_cont.continuousOn.memLpLoc)
        (closedBall 0 R₁) (subset_univ _) (isCompact_closedBall (0 : ℂ) R₁)
    have hI_fin : ∀ ab ∈ F,
        ∫⁻ w in ball (c ab.1 ab.2) (4 * s),
          ‖fderiv ℝ (u n) w‖ₑ ^ p.toReal ∂volume ≠ ⊤ := by
      intro ab hab
      have hmem_b : MemLp (fderiv ℝ (u n)) p (volume.restrict (ball (c ab.1 ab.2) (4 * s))) :=
        hmem_R₁.mono_measure (Measure.restrict_mono (hF_ball_R₁ ab hab) le_rfl)
      have hlt := hmem_b.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_two.trans hp2).ne' hptop
        hfd_cont.aestronglyMeasurable.restrict] at hlt
      exact ((ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.2 hp_pos)).1 hlt).ne
    have hJ_sum_le : ∑ ab ∈ F, J ab ≤ 121 * M ^ p.toReal := by
      have hR₁_lint_fin :
          ∫⁻ w in closedBall (0 : ℂ) R₁,
            ‖fderiv ℝ (u n) w‖ₑ ^ p.toReal ∂volume ≠ ⊤ := by
        have hlt := hmem_R₁.eLpNorm_lt_top
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_two.trans hp2).ne' hptop
          hfd_cont.aestronglyMeasurable.restrict] at hlt
        exact ((ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.2 hp_pos)).1 hlt).ne
      have hR₁_lint_le :
          (∫⁻ w in closedBall (0 : ℂ) R₁,
            ‖fderiv ℝ (u n) w‖ₑ ^ p.toReal ∂volume).toReal ≤ M ^ p.toReal := by
        have h1 := hM n
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_two.trans hp2).ne' hptop
          hfd_cont.aestronglyMeasurable.restrict, ← ENNReal.toReal_rpow] at h1
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg _) h1 hp_pos.le
        rwa [← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp_pos.ne',
          Real.rpow_one] at hpow
      have hsum_lint :
          ∑ ab ∈ F, ∫⁻ w in ball (c ab.1 ab.2) (4 * s),
              ‖fderiv ℝ (u n) w‖ₑ ^ p.toReal ∂volume ≤
            (121 : ℝ≥0∞) * ∫⁻ w in closedBall (0 : ℂ) R₁,
              ‖fderiv ℝ (u n) w‖ₑ ^ p.toReal ∂volume := by
        have hmeas_g : Measurable (fun w : ℂ ↦ ‖fderiv ℝ (u n) w‖ₑ ^ p.toReal) :=
          hfd_cont.measurable.eNorm.pow_const p.toReal
        have hrew : ∀ ab ∈ F,
            ∫⁻ w in ball (c ab.1 ab.2) (4 * s),
                ‖fderiv ℝ (u n) w‖ₑ ^ p.toReal ∂volume =
              ∫⁻ w, (ball (c ab.1 ab.2) (4 * s)).indicator
                (fun w ↦ ‖fderiv ℝ (u n) w‖ₑ ^ p.toReal) w ∂volume := fun ab _ ↦
          (lintegral_indicator isOpen_ball.measurableSet _).symm
        rw [Finset.sum_congr rfl hrew, ← lintegral_finsetSum F fun ab _ ↦
          hmeas_g.indicator isOpen_ball.measurableSet,
          ← lintegral_indicator measurableSet_closedBall, ← lintegral_const_mul _
            (hmeas_g.indicator measurableSet_closedBall)]
        refine lintegral_mono fun w ↦ ?_
        by_cases hw : w ∈ closedBall (0 : ℂ) R₁
        · rw [indicator_of_mem hw]
          have hsum_ind : ∑ ab ∈ F, (ball (c ab.1 ab.2) (4 * s)).indicator
              (fun w ↦ ‖fderiv ℝ (u n) w‖ₑ ^ p.toReal) w =
              ((F.filter (fun ab ↦ w ∈ ball (c ab.1 ab.2) (4 * s))).card : ℝ≥0∞) *
                ‖fderiv ℝ (u n) w‖ₑ ^ p.toReal := by
            rw [← Finset.sum_filter_add_sum_filter_not F
              (fun ab ↦ w ∈ ball (c ab.1 ab.2) (4 * s))]
            have h0 : ∑ ab ∈ F.filter (fun ab ↦ ¬ w ∈ ball (c ab.1 ab.2) (4 * s)),
                (ball (c ab.1 ab.2) (4 * s)).indicator
                  (fun w ↦ ‖fderiv ℝ (u n) w‖ₑ ^ p.toReal) w = 0 :=
              Finset.sum_eq_zero fun ab hab ↦
                indicator_of_notMem (Finset.mem_filter.1 hab).2 _
            rw [h0, add_zero]
            have h1 : ∀ ab ∈ F.filter (fun ab ↦ w ∈ ball (c ab.1 ab.2) (4 * s)),
                (ball (c ab.1 ab.2) (4 * s)).indicator
                  (fun w ↦ ‖fderiv ℝ (u n) w‖ₑ ^ p.toReal) w =
                ‖fderiv ℝ (u n) w‖ₑ ^ p.toReal := fun ab hab ↦
              indicator_of_mem (Finset.mem_filter.1 hab).2 _
            rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
          rw [hsum_ind]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hoverlap w) bot_le
        · rw [indicator_of_notMem hw, mul_zero]
          have h0 : ∑ ab ∈ F, (ball (c ab.1 ab.2) (4 * s)).indicator
              (fun w ↦ ‖fderiv ℝ (u n) w‖ₑ ^ p.toReal) w = 0 :=
            Finset.sum_eq_zero fun ab hab ↦
              indicator_of_notMem (fun hmem ↦ hw (hF_ball_R₁ ab hab hmem)) _
          rw [h0]
      calc ∑ ab ∈ F, J ab
          = (∑ ab ∈ F, ∫⁻ w in ball (c ab.1 ab.2) (4 * s),
              ‖fderiv ℝ (u n) w‖ₑ ^ p.toReal ∂volume).toReal :=
            (ENNReal.toReal_sum hI_fin).symm
        _ ≤ ((121 : ℝ≥0∞) * ∫⁻ w in closedBall (0 : ℂ) R₁,
              ‖fderiv ℝ (u n) w‖ₑ ^ p.toReal ∂volume).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hR₁_lint_fin) hsum_lint
        _ = 121 * (∫⁻ w in closedBall (0 : ℂ) R₁,
              ‖fderiv ℝ (u n) w‖ₑ ^ p.toReal ∂volume).toReal := by
            rw [ENNReal.toReal_mul]; norm_num
        _ ≤ 121 * M ^ p.toReal := mul_le_mul_of_nonneg_left hR₁_lint_le (by norm_num)
    have hvol_Q : ∀ ab ∈ F,
        volume (g '' Q ab.1 ab.2) ≤
          ENNReal.ofReal (8 * Real.pi * η ^ 2 +
            2 * Real.pi * C_mor ^ 2 * J ab ^ (2 / p.toReal) * (s ^ 2) ^ (1 - 2 / p.toReal)) := by
      intro ab hab
      set ρ : ℝ := C_mor * J ab ^ (1 / p.toReal) * s ^ (1 - 2 / p.toReal)
      have hρ_nn : 0 ≤ ρ := by
        have : 0 ≤ J ab := ENNReal.toReal_nonneg
        positivity
      have himg_sub : g '' Q ab.1 ab.2 ⊆ closedBall (g (c ab.1 ab.2)) (2 * η + ρ) := by
        rintro _ ⟨y, hyQ, rfl⟩
        rw [mem_closedBall]
        have hc_R₁ : c ab.1 ab.2 ∈ closedBall (0 : ℂ) R₁ :=
          hF_ball_R₁ ab hab (mem_ball_self (by positivity))
        have hy_R₁ : y ∈ closedBall (0 : ℂ) R₁ :=
          hF_ball_R₁ ab hab ((closedBall_subset_ball (by linarith)) (hQ_ball ab.1 ab.2 hyQ))
        have hdy : dist (c ab.1 ab.2) y ≤ s := by
          rw [dist_comm]; exact mem_closedBall.1 (hQ_ball ab.1 ab.2 hyQ)
        have hmor_y := hMor hW1p_n hweak_n (x := c ab.1 ab.2) (y := y) (subset_univ _)
        rw [hpr_n, hexp_eq] at hmor_y
        have heLp_le : (eLpNorm (fderiv ℝ (u n)) p
              (volume.restrict (ball (c ab.1 ab.2) (2 * dist (c ab.1 ab.2) y)))).toReal ≤
            J ab ^ (1 / p.toReal) := by
          have hsub_b : ball (c ab.1 ab.2) (2 * dist (c ab.1 ab.2) y) ⊆
              ball (c ab.1 ab.2) (4 * s) := ball_subset_ball (by linarith)
          have hmono := eLpNorm_mono_measure (p := p) (fderiv ℝ (u n))
            (Measure.restrict_mono (μ := (volume : Measure ℂ)) hsub_b le_rfl)
          have htop : eLpNorm (fderiv ℝ (u n)) p
              (volume.restrict (ball (c ab.1 ab.2) (4 * s))) ≠ ⊤ := by
            rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_two.trans hp2).ne' hptop
              hfd_cont.aestronglyMeasurable.restrict]
            exact ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.2 hp_pos.le) (hI_fin ab hab)
          calc (eLpNorm (fderiv ℝ (u n)) p
                  (volume.restrict (ball (c ab.1 ab.2) (2 * dist (c ab.1 ab.2) y)))).toReal
              ≤ (eLpNorm (fderiv ℝ (u n)) p
                  (volume.restrict (ball (c ab.1 ab.2) (4 * s)))).toReal :=
                ENNReal.toReal_mono htop hmono
            _ = J ab ^ (1 / p.toReal) := by
                rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_two.trans hp2).ne' hptop
                  hfd_cont.aestronglyMeasurable.restrict, ← ENNReal.toReal_rpow]
        have hun_dist : dist (u n (c ab.1 ab.2)) (u n y) ≤ ρ := by
          have h1 : dist (c ab.1 ab.2) y ^ (1 - 2 / p.toReal) ≤ s ^ (1 - 2 / p.toReal) :=
            Real.rpow_le_rpow dist_nonneg hdy hα_pos.le
          calc dist (u n (c ab.1 ab.2)) (u n y)
              ≤ C_mor * (eLpNorm (fderiv ℝ (u n)) p
                  (volume.restrict (ball (c ab.1 ab.2) (2 * dist (c ab.1 ab.2) y)))).toReal *
                  dist (c ab.1 ab.2) y ^ (1 - 2 / p.toReal) := hmor_y
            _ ≤ C_mor * J ab ^ (1 / p.toReal) * s ^ (1 - 2 / p.toReal) := by gcongr
        have htri := dist_triangle4 (g y) (u n y) (u n (c ab.1 ab.2)) (g (c ab.1 ab.2))
        rw [dist_comm (g y) (u n y), dist_comm (u n y) (u n (c ab.1 ab.2))] at htri
        linarith [hn_dist y hy_R₁, hn_dist (c ab.1 ab.2) hc_R₁]
      have hρ_sq :
          ρ ^ 2 = C_mor ^ 2 * J ab ^ (2 / p.toReal) * (s ^ 2) ^ (1 - 2 / p.toReal) := by
        have hJ_nn : 0 ≤ J ab := ENNReal.toReal_nonneg
        have h1 : (J ab ^ (1 / p.toReal)) ^ 2 = J ab ^ (2 / p.toReal) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hJ_nn]
          congr 1; push_cast; ring
        have h2 : (s ^ (1 - 2 / p.toReal)) ^ 2 = (s ^ 2) ^ (1 - 2 / p.toReal) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_natCast s 2,
            ← Real.rpow_mul hs_pos.le, ← Real.rpow_mul hs_pos.le, mul_comm]
        simp only [ρ, mul_pow, h1, h2]
      have hsq_le : Real.pi * (2 * η + ρ) ^ 2 ≤
          8 * Real.pi * η ^ 2 +
            2 * Real.pi * C_mor ^ 2 * J ab ^ (2 / p.toReal) * (s ^ 2) ^ (1 - 2 / p.toReal) := by
        have : (2 * η + ρ) ^ 2 ≤ 2 * ((2 * η) ^ 2 + ρ ^ 2) := by
          nlinarith [sq_nonneg (2 * η - ρ)]
        have hpi : 0 ≤ Real.pi := Real.pi_pos.le
        nlinarith [hρ_sq]
      calc volume (g '' Q ab.1 ab.2)
          ≤ volume (closedBall (g (c ab.1 ab.2)) (2 * η + ρ)) := measure_mono himg_sub
        _ = ENNReal.ofReal (2 * η + ρ) ^ 2 * ↑NNReal.pi :=
            Complex.volume_closedBall _ _
        _ = ENNReal.ofReal (Real.pi * (2 * η + ρ) ^ 2) := by
            rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
              ← ENNReal.ofReal_pow (by positivity),
              ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
        _ ≤ ENNReal.ofReal (8 * Real.pi * η ^ 2 +
              2 * Real.pi * C_mor ^ 2 * J ab ^ (2 / p.toReal) * (s ^ 2) ^ (1 - 2 / p.toReal)) :=
            ENNReal.ofReal_le_ofReal hsq_le
    have hYoung_sum : ∑ ab ∈ F, J ab ^ (2 / p.toReal) * (s ^ 2) ^ (1 - 2 / p.toReal) ≤
        A ^ (2 / p.toReal) * δ ^ (1 - 2 / p.toReal) := by
      have hterm : ∀ ab ∈ F,
          (J ab / A) ^ (2 / p.toReal) * (s ^ 2 / δ) ^ (1 - 2 / p.toReal) ≤
            (2 / p.toReal) * (J ab / A) + (1 - 2 / p.toReal) * (s ^ 2 / δ) := fun ab _ ↦
        Real.geom_mean_le_arith_mean2_weighted hθ_pos.le hα_pos.le
          (div_nonneg ENNReal.toReal_nonneg hA_pos.le) (div_nonneg (sq_nonneg _) hδ_pos.le)
          (by ring)
      have hsum1 : ∑ ab ∈ F,
            (J ab / A) ^ (2 / p.toReal) * (s ^ 2 / δ) ^ (1 - 2 / p.toReal) ≤ 1 := by
        calc ∑ ab ∈ F, (J ab / A) ^ (2 / p.toReal) * (s ^ 2 / δ) ^ (1 - 2 / p.toReal)
            ≤ ∑ ab ∈ F, ((2 / p.toReal) * (J ab / A) + (1 - 2 / p.toReal) * (s ^ 2 / δ)) :=
              Finset.sum_le_sum hterm
          _ = (2 / p.toReal) * ((∑ ab ∈ F, J ab) / A) +
                (1 - 2 / p.toReal) * (((F.card : ℝ) * s ^ 2) / δ) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
                ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
          _ ≤ (2 / p.toReal) * 1 + (1 - 2 / p.toReal) * 1 := by
              have h1 : (∑ ab ∈ F, J ab) / A ≤ 1 :=
                (div_le_one hA_pos).2 (by linarith [hJ_sum_le])
              have h2 : ((F.card : ℝ) * s ^ 2) / δ ≤ 1 := (div_le_one hδ_pos).2 hF_area
              gcongr
          _ = 1 := by ring
      have hfac_aux : ∀ x : ℝ, 0 ≤ x →
          x ^ (2 / p.toReal) * (s ^ 2) ^ (1 - 2 / p.toReal) =
            (A ^ (2 / p.toReal) * δ ^ (1 - 2 / p.toReal)) *
              ((x / A) ^ (2 / p.toReal) * (s ^ 2 / δ) ^ (1 - 2 / p.toReal)) := by
        intro x hx
        rw [Real.div_rpow hx hA_pos.le, Real.div_rpow (sq_nonneg _) hδ_pos.le]
        have hAp : A ^ (2 / p.toReal) ≠ 0 := (Real.rpow_pos_of_pos hA_pos _).ne'
        have hδp : δ ^ (1 - 2 / p.toReal) ≠ 0 := (Real.rpow_pos_of_pos hδ_pos _).ne'
        field_simp [hAp, hδp]
      rw [Finset.sum_congr rfl fun ab _ ↦ hfac_aux (J ab) ENNReal.toReal_nonneg,
        ← Finset.mul_sum]
      calc (A ^ (2 / p.toReal) * δ ^ (1 - 2 / p.toReal)) *
            ∑ ab ∈ F, (J ab / A) ^ (2 / p.toReal) * (s ^ 2 / δ) ^ (1 - 2 / p.toReal)
          ≤ (A ^ (2 / p.toReal) * δ ^ (1 - 2 / p.toReal)) * 1 :=
            mul_le_mul_of_nonneg_left hsum1 (by positivity)
        _ = A ^ (2 / p.toReal) * δ ^ (1 - 2 / p.toReal) := mul_one _
    have hcov_img : g '' (N₀ ∩ Um) ⊆ ⋃ ab ∈ F, g '' Q ab.1 ab.2 := by
      rw [← Set.image_iUnion₂]
      exact image_mono (inter_subset_right.trans hUm_cov)
    calc volume (g '' (N₀ ∩ Um))
        ≤ volume (⋃ ab ∈ F, g '' Q ab.1 ab.2) := measure_mono hcov_img
      _ ≤ ∑ ab ∈ F, volume (g '' Q ab.1 ab.2) := measure_biUnion_finset_le F _
      _ ≤ ∑ ab ∈ F, ENNReal.ofReal (8 * Real.pi * η ^ 2 +
            2 * Real.pi * C_mor ^ 2 * J ab ^ (2 / p.toReal) * (s ^ 2) ^ (1 - 2 / p.toReal)) :=
          Finset.sum_le_sum hvol_Q
      _ = ENNReal.ofReal (∑ ab ∈ F, (8 * Real.pi * η ^ 2 +
            2 * Real.pi * C_mor ^ 2 * J ab ^ (2 / p.toReal) * (s ^ 2) ^ (1 - 2 / p.toReal))) :=
          (ENNReal.ofReal_sum_of_nonneg fun ab _ ↦ by
            have : 0 ≤ J ab := ENNReal.toReal_nonneg
            positivity).symm
      _ ≤ ENNReal.ofReal (8 * Real.pi * (F.card : ℝ) * η ^ 2 +
            C_tot * δ ^ (1 - 2 / p.toReal)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          have h2 : ∑ ab ∈ F, 2 * Real.pi * C_mor ^ 2 *
              J ab ^ (2 / p.toReal) * (s ^ 2) ^ (1 - 2 / p.toReal) =
              (2 * Real.pi * C_mor ^ 2) *
                ∑ ab ∈ F, J ab ^ (2 / p.toReal) * (s ^ 2) ^ (1 - 2 / p.toReal) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun ab _ ↦ by ring
          rw [h2]
          have h3 : (2 * Real.pi * C_mor ^ 2) *
              ∑ ab ∈ F, J ab ^ (2 / p.toReal) * (s ^ 2) ^ (1 - 2 / p.toReal) ≤
              C_tot * δ ^ (1 - 2 / p.toReal) := by
            calc (2 * Real.pi * C_mor ^ 2) *
                  ∑ ab ∈ F, J ab ^ (2 / p.toReal) * (s ^ 2) ^ (1 - 2 / p.toReal)
                ≤ (2 * Real.pi * C_mor ^ 2) * (A ^ (2 / p.toReal) * δ ^ (1 - 2 / p.toReal)) :=
                  mul_le_mul_of_nonneg_left hYoung_sum (by positivity)
              _ = C_tot * δ ^ (1 - 2 / p.toReal) := by simp only [C_tot]; ring
          linarith
  have hlt_all : ∀ ε : ℝ, 0 < ε →
      volume (g '' (N₀ ∩ Um)) ≤
        ENNReal.ofReal (C_tot * δ ^ (1 - 2 / p.toReal) + ε) := by
    intro ε hε
    set η : ℝ := Real.sqrt (ε / (8 * Real.pi * ((F.card : ℝ) + 1)))
    have hη_pos : 0 < η := Real.sqrt_pos.2 (by positivity)
    refine (hη_bound η hη_pos).trans (ENNReal.ofReal_le_ofReal ?_)
    have hη_sq : η ^ 2 = ε / (8 * Real.pi * ((F.card : ℝ) + 1)) :=
      Real.sq_sqrt (by positivity)
    have hle_ε : 8 * Real.pi * (F.card : ℝ) * η ^ 2 ≤ ε := by
      rw [hη_sq]
      have hden : 0 < 8 * Real.pi * ((F.card : ℝ) + 1) := by positivity
      have hnum : 8 * Real.pi * (F.card : ℝ) ≤ 8 * Real.pi * ((F.card : ℝ) + 1) := by
        have : 0 ≤ Real.pi := Real.pi_pos.le
        linarith
      calc 8 * Real.pi * (F.card : ℝ) * (ε / (8 * Real.pi * ((F.card : ℝ) + 1)))
          ≤ 8 * Real.pi * ((F.card : ℝ) + 1) * (ε / (8 * Real.pi * ((F.card : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_right hnum (by positivity)
        _ = ε := mul_div_cancel₀ ε hden.ne'
    linarith
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have h1 := hlt_all (ε : ℝ) (NNReal.coe_pos.2 hε)
  rw [ENNReal.ofReal_add (by positivity) (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal] at h1
  exact h1

/-- **Lusin `(N)` condition**: if `g : ℂ → ℂ` is the locally uniform limit of `C¹` maps `u n`
whose derivatives are uniformly bounded in `Lᵖ` (`2 < p < ∞`) on every closed ball, then `g`
maps Lebesgue null sets to Lebesgue null sets. -/
theorem measure_image_null_of_tendstoUniformlyOn_contDiff {p : ℝ≥0∞}
    (hp2 : 2 < p) (hptop : p ≠ ⊤) {u : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hu_cd : ∀ n, ContDiff ℝ 1 (u n))
    (hu_tend : ∀ R : ℝ, TendstoUniformlyOn u g atTop (closedBall 0 R))
    (hu_bound : ∀ R : ℝ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ n, (eLpNorm (fderiv ℝ (u n)) p (volume.restrict (closedBall 0 R))).toReal ≤ M)
    {N : Set ℂ} (hN : volume N = 0) :
    volume (g '' N) = 0 := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_two.trans hp2).ne' hptop
  have hp2_real : 2 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal (by norm_num) hptop).2 hp2
  have hα_pos : 0 < 1 - 2 / p.toReal := sub_pos.2 ((div_lt_one hp_pos).2 hp2_real)
  obtain ⟨C_mor, hC_mor_pos, hMor⟩ :=
    TauCeti.MemWkpLoc.exists_dist_preciseRepresentative_le (F := ℂ) hp2
  have hN_union : N = ⋃ R : ℕ, N ∩ closedBall 0 (R : ℝ) := by
    ext z
    simp only [mem_iUnion, mem_inter_iff, mem_closedBall, dist_zero_right]
    refine ⟨fun hz ↦ ?_, fun ⟨_, hz, _⟩ ↦ hz⟩
    obtain ⟨R, hR⟩ := exists_nat_ge ‖z‖
    exact ⟨R, hz, hR⟩
  rw [hN_union, image_iUnion]
  refine measure_iUnion_null fun R ↦ ?_
  set R₀ : ℝ := (R : ℝ)
  set N₀ : Set ℂ := N ∩ closedBall 0 R₀
  have hN₀ : volume N₀ = 0 := measure_mono_null inter_subset_left hN
  obtain ⟨M, hM_nn, hM⟩ := hu_bound (R₀ + 2)
  set C_tot : ℝ := 2 * Real.pi * C_mor ^ 2 * (121 * M ^ p.toReal + 1) ^ (2 / p.toReal)
  have hC_tot_nn : 0 ≤ C_tot := by positivity
  -- Show `volume (g '' N₀) ≤ ENNReal.ofReal (C_tot * δ ^ (1 - 2 / p))` for every `δ > 0`.
  have hbound_delta : ∀ δ : ℝ, 0 < δ →
      volume (g '' N₀) ≤ ENNReal.ofReal (C_tot * δ ^ (1 - 2 / p.toReal)) := by
    intro δ hδ_pos
    obtain ⟨U₀, hN₀U₀, hU₀_open, hU₀_lt⟩ :=
      N₀.exists_isOpen_lt_of_lt (ENNReal.ofReal δ)
        (by rw [hN₀]; exact ENNReal.ofReal_pos.2 hδ_pos)
    let U : Set ℂ := U₀ ∩ ball 0 (R₀ + 1)
    have hU_open : IsOpen U := hU₀_open.inter isOpen_ball
    have hN₀U : N₀ ⊆ U := fun z hz ↦ ⟨hN₀U₀ hz, by
      rw [mem_ball, dist_zero_right]
      have hz' : ‖z‖ ≤ R₀ := by simpa [mem_closedBall, dist_zero_right] using hz.2
      linarith⟩
    have hU_lt : volume U < ENNReal.ofReal δ :=
      (measure_mono inter_subset_left).trans_lt hU₀_lt
    let Um : ℕ → Set ℂ := fun m ↦ {z ∈ U | ball z (6 * ((2 : ℝ)⁻¹ ^ m)) ⊆ U}
    have hUm_mono : Monotone (fun m ↦ g '' (N₀ ∩ Um m)) := by
      intro m₁ m₂ hle
      refine image_mono (inter_subset_inter_right N₀ fun z ⟨hzU, hzb⟩ ↦ ⟨hzU, ?_⟩)
      refine (ball_subset_ball ?_).trans hzb
      have : (2 : ℝ)⁻¹ ^ m₂ ≤ (2 : ℝ)⁻¹ ^ m₁ :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hle
      linarith
    have hN₀_eq : g '' N₀ = ⋃ m : ℕ, g '' (N₀ ∩ Um m) := by
      rw [← image_iUnion]
      congr 1
      ext z
      simp only [mem_iUnion, mem_inter_iff]
      refine ⟨fun hz ↦ ?_, fun ⟨_, hz, _⟩ ↦ hz⟩
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 hU_open z (hN₀U hz)
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < r / 6 by positivity)
        (show (2 : ℝ)⁻¹ < 1 by norm_num)
      refine ⟨m, hz, hN₀U hz, (ball_subset_ball ?_).trans hr_sub⟩
      linarith
    rw [hN₀_eq, hUm_mono.measure_iUnion]
    refine iSup_le fun m ↦
      measure_image_grid_bound hp2 hptop hu_cd hu_tend hC_mor_pos hM
        hMor hδ_pos inter_subset_right hU_lt m
  refine le_antisymm ?_ bot_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  rw [zero_add]
  set δ : ℝ := ((ε : ℝ) / (C_tot + 1)) ^ (1 - 2 / p.toReal)⁻¹
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (div_pos (NNReal.coe_pos.2 hε) (by positivity)) _
  refine (hbound_delta δ hδ_pos).trans ?_
  rw [← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  have hδα : δ ^ (1 - 2 / p.toReal) = (ε : ℝ) / (C_tot + 1) := by
    simp only [δ]
    rw [← Real.rpow_mul (div_nonneg (NNReal.coe_nonneg _) (by positivity)),
      inv_mul_cancel₀ hα_pos.ne', Real.rpow_one]
  rw [hδα]
  calc C_tot * ((ε : ℝ) / (C_tot + 1))
      ≤ (C_tot + 1) * ((ε : ℝ) / (C_tot + 1)) :=
        mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (NNReal.coe_nonneg _) (by positivity))
    _ = (ε : ℝ) := mul_div_cancel₀ _ (by positivity)

/-! ### Part 3: Exact planar area formula and a.e. positivity of `complexJacobian` -/

/-- **Exact planar area formula and a.e. positivity of the complex Jacobian**: if `f : ℂ ≃ₜ ℂ`
is a.e. `ℝ`-differentiable with `0 ≤ J_f` a.e. and both `f` and `f.symm` satisfy Lusin's `(N)`
condition, then:
1. `volume (f '' s) = ∫⁻ z in s, ENNReal.ofReal (complexJacobian f z) ∂volume` for every
   measurable set `s ⊆ ℂ`, and
2. `0 < complexJacobian f z` for Lebesgue-almost every `z ∈ ℂ`. -/
theorem area_formula_and_ae_jacobian_pos_of_lusinN {f : ℂ ≃ₜ ℂ}
    (hdiff : ∀ᵐ z ∂volume, DifferentiableAt ℝ f z)
    (hJ_nn : ∀ᵐ z ∂volume, 0 ≤ complexJacobian f z)
    (hN_f : ∀ N : Set ℂ, volume N = 0 → volume (f '' N) = 0)
    (hN_g : ∀ N : Set ℂ, volume N = 0 → volume (f.symm '' N) = 0) :
    (∀ s : Set ℂ, MeasurableSet s →
      volume (f '' s) = ∫⁻ z in s, ENNReal.ofReal (complexJacobian f z) ∂volume) ∧
    (∀ᵐ z ∂volume, 0 < complexJacobian f z) := by
  -- Extract a measurable full-measure set `E₀` on which `f` is differentiable with `J_f ≥ 0`.
  have hbad :
      volume {z : ℂ | ¬ (DifferentiableAt ℝ f z ∧ 0 ≤ complexJacobian f z)} = 0 := by
    rw [← ae_iff]
    exact hdiff.and hJ_nn
  obtain ⟨B, hB_sub, hB_meas, hB_null⟩ := exists_measurable_superset_of_null hbad
  let E₀ : Set ℂ := Bᶜ
  have hE₀_meas : MeasurableSet E₀ := hB_meas.compl
  have hE₀_compl : volume E₀ᶜ = 0 := by simpa [E₀] using hB_null
  have hE₀_prop : ∀ z ∈ E₀, DifferentiableAt ℝ f z ∧ 0 ≤ complexJacobian f z := by
    intro z hz
    by_contra hnot
    exact hz (hB_sub hnot)
  have harea : ∀ s : Set ℂ, MeasurableSet s →
      volume (f '' s) = ∫⁻ z in s, ENNReal.ofReal (complexJacobian f z) ∂volume := by
    intro s hs
    have hsplit_s : s = (s ∩ E₀) ∪ (s \ E₀) := (inter_union_sdiff s E₀).symm
    have hnull_sdiff : volume (f '' (s \ E₀)) = 0 :=
      hN_f (s \ E₀) (measure_mono_null (fun z hz ↦ hz.2) hE₀_compl)
    have himg_eq : volume (f '' s) = volume (f '' (s ∩ E₀)) := by
      refine le_antisymm ?_ (measure_mono (image_mono inter_subset_left))
      calc volume (f '' s) = volume (f '' (s ∩ E₀) ∪ f '' (s \ E₀)) := by
            rw [← image_union, ← hsplit_s]
        _ ≤ volume (f '' (s ∩ E₀)) + volume (f '' (s \ E₀)) := measure_union_le _ _
        _ = volume (f '' (s ∩ E₀)) := by rw [hnull_sdiff, add_zero]
    have hlint_eq : ∫⁻ z in s, ENNReal.ofReal (complexJacobian f z) ∂volume =
        ∫⁻ z in s ∩ E₀, ENNReal.ofReal (complexJacobian f z) ∂volume := by
      have hmeas_eq : volume.restrict s = volume.restrict (s ∩ E₀) := by
        refine Measure.restrict_congr_set ?_
        rw [ae_eq_set]
        have hsub1 : s \ (s ∩ E₀) ⊆ E₀ᶜ := fun z hz hE ↦ hz.2 ⟨hz.1, hE⟩
        have hsub2 : (s ∩ E₀) \ s ⊆ (∅ : Set ℂ) := fun z hz ↦ absurd hz.1.1 hz.2
        exact ⟨measure_mono_null hsub1 hE₀_compl, measure_mono_null hsub2 measure_empty⟩
      rw [hmeas_eq]
    rw [himg_eq, hlint_eq]
    have hJac := lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := (volume : Measure ℂ))
      (hs.inter hE₀_meas)
      (fun z hz ↦ (hE₀_prop z hz.2).1.hasFDerivAt.hasFDerivWithinAt)
      (f.injective.injOn) (fun _ ↦ (1 : ℝ≥0∞))
    simp only [lintegral_one, Measure.restrict_apply_univ, mul_one] at hJac
    rw [hJac]
    refine setLIntegral_congr_fun (hs.inter hE₀_meas) fun z hz ↦ ?_
    rw [mr_det_fderiv_eq_cJac, abs_of_nonneg (hE₀_prop z hz.2).2]
  refine ⟨harea, ?_⟩
  -- Measurability of `complexJacobian f` via `measurable_fderiv`.
  have hJ_meas : Measurable (complexJacobian f) := by
    have hfd : Measurable (fderiv ℝ f) := measurable_fderiv ℝ f
    have hdz : Measurable (planarWirtingerDeriv f) := by
      have heq : planarWirtingerDeriv f = fun z ↦ (2 : ℂ)⁻¹ *
          (fderiv ℝ f z 1 - Complex.I * fderiv ℝ f z Complex.I) :=
        funext fun z ↦ planarWirtingerDeriv_eq_fderiv f z
      rw [heq]
      exact measurable_const.mul
        (((ContinuousLinearMap.measurable_apply (1 : ℂ)).comp hfd).sub
          (measurable_const.mul ((ContinuousLinearMap.measurable_apply Complex.I).comp hfd)))
    have hdbar : Measurable (planarWirtingerDerivBar f) := by
      have heq : planarWirtingerDerivBar f = fun z ↦ (2 : ℂ)⁻¹ *
          (fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I) :=
        funext fun z ↦ planarWirtingerDerivBar_eq_fderiv f z
      rw [heq]
      exact measurable_const.mul
        (((ContinuousLinearMap.measurable_apply (1 : ℂ)).comp hfd).add
          (measurable_const.mul ((ContinuousLinearMap.measurable_apply Complex.I).comp hfd)))
    exact (hdz.norm.pow_const 2).sub (hdbar.norm.pow_const 2)
  let Z : Set ℂ := {z : ℂ | complexJacobian f z = 0}
  have hZ_meas : MeasurableSet Z := hJ_meas (measurableSet_singleton 0)
  have hfZ_null : volume (f '' Z) = 0 := by
    rw [harea Z hZ_meas]
    have h0 :
        ∫⁻ z in Z, ENNReal.ofReal (complexJacobian f z) ∂volume =
          ∫⁻ _ in Z, 0 ∂volume :=
      setLIntegral_congr_fun hZ_meas fun z hz ↦ by
        simp only [Z, mem_ofPred_eq] at hz
        rw [hz, ENNReal.ofReal_zero]
    rw [h0, lintegral_zero]
  have hZ_null : volume Z = 0 := by
    have hpre : f.symm '' (f '' Z) = Z := by
      ext z
      simp only [mem_image]
      exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; simpa using hx,
        fun hz ↦ ⟨f z, ⟨z, hz, rfl⟩, f.symm_apply_apply z⟩⟩
    rw [← hpre]
    exact hN_g (f '' Z) hfZ_null
  have hJ_ne : ∀ᵐ z ∂volume, complexJacobian f z ≠ 0 := by
    rw [ae_iff]
    simpa [Z] using hZ_null
  filter_upwards [hJ_nn, hJ_ne] with z hnn hne
  exact lt_of_le_of_ne hnn hne.symm

/-! ### Part 4: Complex-valued indefinite integrals and `IsACLOn` limits -/

/-- If `f : ℝ → ℂ` satisfies `f t = f a + ∫ x in a..t, g x` on `[a, b]` (`a ≤ b`) for an
interval-integrable `g : ℝ → ℂ`, then `f` is absolutely continuous on `[a, b]`. -/
theorem absolutelyContinuousOnInterval_of_eq_add_intervalIntegral {f g : ℝ → ℂ} {a b : ℝ}
    (hab : a ≤ b) (hg : IntervalIntegrable g volume a b)
    (heq : ∀ t ∈ Icc a b, f t = f a + ∫ x in a..t, g x) :
    AbsolutelyContinuousOnInterval f a b := by
  have hre_int : IntervalIntegrable (fun x ↦ (g x).re) volume a b :=
    ⟨Complex.reCLM.integrable_comp hg.1, Complex.reCLM.integrable_comp hg.2⟩
  have him_int : IntervalIntegrable (fun x ↦ (g x).im) volume a b :=
    ⟨Complex.imCLM.integrable_comp hg.1, Complex.imCLM.integrable_comp hg.2⟩
  have hre : AbsolutelyContinuousOnInterval (fun t ↦ ∫ x in a..t, (g x).re) a b :=
    hre_int.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have him : AbsolutelyContinuousOnInterval (fun t ↦ ∫ x in a..t, (g x).im) a b :=
    him_int.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hofReal_lip : LipschitzWith 1 (fun r : ℝ ↦ (r : ℂ)) :=
    Complex.isometry_ofReal.lipschitzWith
  have hre_c :
      AbsolutelyContinuousOnInterval (fun t ↦ ((∫ x in a..t, (g x).re : ℝ) : ℂ)) a b :=
    hofReal_lip.comp_absolutelyContinuousOnInterval hre
  have him_c :
      AbsolutelyContinuousOnInterval
        (fun t ↦ Complex.I * ((∫ x in a..t, (g x).im : ℝ) : ℂ)) a b :=
    (hofReal_lip.comp_absolutelyContinuousOnInterval him).const_smul Complex.I
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ f a) a b :=
    (LipschitzWith.const (f a)).lipschitzOnWith.absolutelyContinuousOnInterval
  refine (hconst.add (hre_c.add him_c)).congr fun t ht ↦ ?_
  rw [uIcc_of_le hab] at ht
  have hg_sub : IntervalIntegrable g volume a t := hg.mono_set (by
    rw [uIcc_of_le hab, uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2)
  have hre_eq : (∫ x in a..t, g x).re = ∫ x in a..t, (g x).re :=
    (Complex.reCLM.intervalIntegral_comp_comm hg_sub).symm
  have him_eq : (∫ x in a..t, g x).im = ∫ x in a..t, (g x).im :=
    (Complex.imCLM.intervalIntegral_comp_comm hg_sub).symm
  change f a + (((∫ x in a..t, (g x).re : ℝ) : ℂ) +
      Complex.I * ((∫ x in a..t, (g x).im : ℝ) : ℂ)) = f t
  rw [heq t ht, ← hre_eq, ← him_eq, mul_comm Complex.I, Complex.re_add_im]

/-- **`IsACLOn` permanence under `C¹` approximation**: if `u n` are `C¹` on `Ω`, converge
uniformly to `f` on every closed rectangle `R = closedComplexRect a₁ b₁ a₂ b₂ ⊆ Ω`, and
their derivatives `fderiv ℝ (u n)` converge in `L¹(R)` to an integrable function `D`, then
`IsACLOn Ω f`. -/
theorem isACLOn_of_tendstoUniformlyOn_contDiff
    {Ω : Set ℂ} {u : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    {D : ℂ → ℂ →L[ℝ] ℂ} (hΩ : IsOpen Ω)
    (hu_cd : ∀ n, ContDiffOn ℝ 1 (u n) Ω)
    (hu_unif : ∀ a₁ b₁ a₂ b₂ : ℝ, a₁ ≤ b₁ → a₂ ≤ b₂ →
      closedComplexRect a₁ b₁ a₂ b₂ ⊆ Ω →
      TendstoUniformlyOn u f atTop (closedComplexRect a₁ b₁ a₂ b₂))
    (hD_int : ∀ a₁ b₁ a₂ b₂ : ℝ, a₁ ≤ b₁ → a₂ ≤ b₂ →
      closedComplexRect a₁ b₁ a₂ b₂ ⊆ Ω →
      IntegrableOn D (closedComplexRect a₁ b₁ a₂ b₂) volume)
    (hu_deriv : ∀ a₁ b₁ a₂ b₂ : ℝ, a₁ ≤ b₁ → a₂ ≤ b₂ →
      closedComplexRect a₁ b₁ a₂ b₂ ⊆ Ω →
      Tendsto (fun n ↦ ∫⁻ z in closedComplexRect a₁ b₁ a₂ b₂,
        ‖fderiv ℝ (u n) z - D z‖ₑ ∂volume) atTop (𝓝 0)) :
    IsACLOn Ω f := by
  intro a₁ b₁ a₂ b₂ ha₁ ha₂ hrect
  set R : Set ℂ := closedComplexRect a₁ b₁ a₂ b₂
  have hD_R := hD_int a₁ b₁ a₂ b₂ ha₁ ha₂ hrect
  have hunif_R := hu_unif a₁ b₁ a₂ b₂ ha₁ ha₂ hrect
  have hder_R := hu_deriv a₁ b₁ a₂ b₂ ha₁ ha₂ hrect
  -- Extract a fast subsequence `n_k` with `∫⁻_R ‖Du_{n_k} - D‖ₑ < 2^{-k}`.
  have hex_fast : ∀ k : ℕ, ∃ n : ℕ, k ≤ n ∧
      ∫⁻ z in R, ‖fderiv ℝ (u n) z - D z‖ₑ ∂volume < ((2 : ℝ≥0∞)⁻¹) ^ k := by
    intro k
    have hpos : (0 : ℝ≥0∞) < ((2 : ℝ≥0∞)⁻¹) ^ k :=
      ENNReal.pow_pos (ENNReal.inv_pos.2 (by norm_num)) k
    have hev : ∀ᶠ n in atTop,
        ∫⁻ z in R, ‖fderiv ℝ (u n) z - D z‖ₑ ∂volume < ((2 : ℝ≥0∞)⁻¹) ^ k :=
      hder_R.eventually (gt_mem_nhds hpos)
    obtain ⟨n, hn1, hn2⟩ := (hev.and (eventually_ge_atTop k)).exists
    exact ⟨n, hn2, hn1⟩
  choose nk hnk_ge hnk_lt using hex_fast
  have hnk_top : Tendsto nk atTop atTop := tendsto_atTop_mono hnk_ge tendsto_id
  -- Identify `volume.restrict R` with the product measure on `Icc a₁ b₁ × Icc a₂ b₂`.
  have hmp_R : MeasurePreserving Complex.measurableEquivRealProd.symm
      ((volume.restrict (Icc a₁ b₁)).prod (volume.restrict (Icc a₂ b₂)))
      (volume.restrict R) := by
    have hpre :
        Complex.measurableEquivRealProd.symm ⁻¹' R = Icc a₁ b₁ ×ˢ Icc a₂ b₂ := by
      ext ⟨x, y⟩; rfl
    rw [Measure.prod_restrict, ← hpre]
    exact Complex.volume_preserving_equiv_real_prod.symm.restrict_preimage_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding R
  have hsymm_eq : ∀ x y : ℝ,
      Complex.measurableEquivRealProd.symm (x, y) = (x : ℂ) + (y : ℂ) * I :=
    fun x y ↦ Complex.ext (by simp) (by simp)
  have hD_prod : Integrable (fun p : ℝ × ℝ ↦ D ((p.1 : ℂ) + (p.2 : ℂ) * I))
      ((volume.restrict (Icc a₁ b₁)).prod (volume.restrict (Icc a₂ b₂))) := by
    have h1 := hmp_R.integrable_comp_emb Complex.measurableEquivRealProd.symm.measurableEmbedding
      |>.2 hD_R
    refine h1.congr (Eventually.of_forall fun ⟨x, y⟩ ↦ ?_)
    simp [hsymm_eq]
  -- The `tsum` of `‖Du_{n_k} - D‖ₑ` is finite on `R`, hence on a.e. horizontal/vertical line.
  have hsum_R_lt :
      ∫⁻ z in R, ∑' k : ℕ, ‖fderiv ℝ (u (nk k)) z - D z‖ₑ ∂volume < ⊤ := by
    have haemeas : ∀ k,
        AEMeasurable (fun z ↦ ‖fderiv ℝ (u (nk k)) z - D z‖ₑ) (volume.restrict R) :=
      fun k ↦ ((measurable_fderiv ℝ (u (nk k))).aestronglyMeasurable.sub
        hD_R.aestronglyMeasurable).eNorm
    rw [lintegral_tsum haemeas]
    calc ∑' k : ℕ, ∫⁻ z in R, ‖fderiv ℝ (u (nk k)) z - D z‖ₑ ∂volume
        ≤ ∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ k := tsum_le_tsum fun k ↦ (hnk_lt k).le
      _ < ⊤ := by
          rw [ENNReal.tsum_geometric]
          exact ENNReal.inv_lt_top.2 (by
            rw [tsub_pos_iff_lt]; exact ENNReal.inv_lt_one.2 (by norm_num))
  have haemeas_sum : AEMeasurable
      (fun p : ℝ × ℝ ↦ ∑' k : ℕ,
        ‖fderiv ℝ (u (nk k)) ((p.1 : ℂ) + (p.2 : ℂ) * I) -
          D ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ₑ)
      ((volume.restrict (Icc a₁ b₁)).prod (volume.restrict (Icc a₂ b₂))) := by
    refine AEMeasurable.tsum fun k ↦ ?_
    have hm1 :
        Measurable (fun p : ℝ × ℝ ↦ fderiv ℝ (u (nk k)) ((p.1 : ℂ) + (p.2 : ℂ) * I)) :=
      (measurable_fderiv ℝ (u (nk k))).comp
        ((continuous_ofReal.comp continuous_fst).add
          ((continuous_ofReal.comp continuous_snd).mul continuous_const)).measurable
    exact (hm1.aestronglyMeasurable.sub hD_prod.aestronglyMeasurable).eNorm
  have hsum_prod_lt :
      ∫⁻ p, ∑' k : ℕ, ‖fderiv ℝ (u (nk k)) ((p.1 : ℂ) + (p.2 : ℂ) * I) -
        D ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ₑ
        ∂((volume.restrict (Icc a₁ b₁)).prod (volume.restrict (Icc a₂ b₂))) < ⊤ := by
    have h1 := hmp_R.lintegral_comp_emb Complex.measurableEquivRealProd.symm.measurableEmbedding
      (fun z ↦ ∑' k : ℕ, ‖fderiv ℝ (u (nk k)) z - D z‖ₑ)
    have h2 :
        (fun p : ℝ × ℝ ↦ ∑' k : ℕ,
          ‖fderiv ℝ (u (nk k)) (Complex.measurableEquivRealProd.symm p) -
            D (Complex.measurableEquivRealProd.symm p)‖ₑ) =
        fun p : ℝ × ℝ ↦ ∑' k : ℕ,
          ‖fderiv ℝ (u (nk k)) ((p.1 : ℂ) + (p.2 : ℂ) * I) -
            D ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ₑ := by
      funext ⟨x, y⟩; simp [hsymm_eq]
    rwa [← h2, h1]
  -- Branch 1: horizontal slices `x ↦ f (x + y * I)` for a.e. `y ∈ Icc a₂ b₂`.
  constructor
  · have hD_y : ∀ᵐ y : ℝ ∂volume.restrict (Icc a₂ b₂),
        Integrable (fun x : ℝ ↦ D ((x : ℂ) + (y : ℂ) * I))
          (volume.restrict (Icc a₁ b₁)) :=
      hD_prod.prod_left_ae
    have hsum_y : ∀ᵐ y : ℝ ∂volume.restrict (Icc a₂ b₂),
        ∫⁻ x in Icc a₁ b₁, ∑' k : ℕ,
          ‖fderiv ℝ (u (nk k)) ((x : ℂ) + (y : ℂ) * I) -
            D ((x : ℂ) + (y : ℂ) * I)‖ₑ ∂volume ≠ ⊤ := by
      rw [lintegral_prod_symm _ haemeas_sum] at hsum_prod_lt
      exact ae_lt_top' (AEMeasurable.lintegral_prod_left' haemeas_sum) hsum_prod_lt.ne
        |>.mono fun y hy ↦ hy.ne
    have hmem_y : ∀ᵐ y : ℝ ∂volume.restrict (Icc a₂ b₂), y ∈ Icc a₂ b₂ :=
      ae_restrict_mem measurableSet_Icc
    filter_upwards [hD_y, hsum_y, hmem_y] with y hDy hsumy hyIcc
    have hg_int :
        IntervalIntegrable (fun x : ℝ ↦ D ((x : ℂ) + (y : ℂ) * I) 1) volume a₁ b₁ := by
      have h1 : Integrable (fun x : ℝ ↦ D ((x : ℂ) + (y : ℂ) * I) 1)
          (volume.restrict (Icc a₁ b₁)) :=
        (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).integrable_comp hDy
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ha₁]
      exact h1
    refine absolutelyContinuousOnInterval_of_eq_add_intervalIntegral ha₁ hg_int fun t ht ↦ ?_
    have hftc : ∀ k : ℕ, u (nk k) ((t : ℂ) + (y : ℂ) * I) -
        u (nk k) ((a₁ : ℂ) + (y : ℂ) * I) =
        ∫ x in a₁..t, fderiv ℝ (u (nk k)) ((x : ℂ) + (y : ℂ) * I) 1 := by
      intro k
      let γ : ℝ → ℂ := fun x ↦ (x : ℂ) + (y : ℂ) * I
      have hγ_mem : ∀ x ∈ uIcc a₁ t, γ x ∈ Ω := fun x hx ↦ by
        rw [uIcc_of_le ht.1] at hx
        exact hrect ⟨by simpa [γ] using ⟨hx.1, hx.2.trans ht.2⟩, by simpa [γ] using hyIcc⟩
      have hhas : ∀ x ∈ uIcc a₁ t,
          HasDerivAt (fun s : ℝ ↦ u (nk k) (γ s)) (fderiv ℝ (u (nk k)) (γ x) 1) x := by
        intro x hx
        have hfd : HasFDerivAt (u (nk k)) (fderiv ℝ (u (nk k)) (γ x)) (γ x) :=
          ((hu_cd (nk k)).differentiableOn one_ne_zero).differentiableAt
            (hΩ.mem_nhds (hγ_mem x hx)) |>.hasFDerivAt
        have hγd : HasDerivAt γ (1 : ℂ) x :=
          (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * I)
        exact hfd.comp_hasDerivAt x hγd
      have hcont_d :
          ContinuousOn (fun x : ℝ ↦ fderiv ℝ (u (nk k)) (γ x) 1) (uIcc a₁ t) := by
        have h1 : ContinuousOn (fderiv ℝ (u (nk k))) Ω :=
          (hu_cd (nk k)).continuousOn_fderiv_of_isOpen hΩ le_rfl
        have hγ_cont : Continuous γ := Complex.continuous_ofReal.add continuous_const
        exact (h1.comp hγ_cont.continuousOn hγ_mem).clm_apply continuousOn_const
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hhas
        hcont_d.intervalIntegrable).symm
    have hsum_swap : ∑' k : ℕ, ∫⁻ x in Icc a₁ b₁,
        ‖fderiv ℝ (u (nk k)) ((x : ℂ) + (y : ℂ) * I) -
          D ((x : ℂ) + (y : ℂ) * I)‖ₑ ∂volume ≠ ⊤ := by
      have haemeas_k : ∀ k : ℕ, AEMeasurable
          (fun x : ℝ ↦ ‖fderiv ℝ (u (nk k)) ((x : ℂ) + (y : ℂ) * I) -
            D ((x : ℂ) + (y : ℂ) * I)‖ₑ) (volume.restrict (Icc a₁ b₁)) := fun k ↦ by
        have hm1 : Measurable (fun x : ℝ ↦ fderiv ℝ (u (nk k)) ((x : ℂ) + (y : ℂ) * I)) :=
          (measurable_fderiv ℝ (u (nk k))).comp
            (Complex.continuous_ofReal.add continuous_const).measurable
        exact (hm1.aestronglyMeasurable.sub hDy.aestronglyMeasurable).eNorm
      rwa [← lintegral_tsum haemeas_k]
    have htail_zero : Tendsto (fun k : ℕ ↦ ∫⁻ x in Icc a₁ b₁,
        ‖fderiv ℝ (u (nk k)) ((x : ℂ) + (y : ℂ) * I) -
          D ((x : ℂ) + (y : ℂ) * I)‖ₑ ∂volume) atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top hsum_swap
    have hrhs_tend : Tendsto (fun k : ℕ ↦ ∫ x in a₁..t,
        fderiv ℝ (u (nk k)) ((x : ℂ) + (y : ℂ) * I) 1) atTop
        (𝓝 (∫ x in a₁..t, D ((x : ℂ) + (y : ℂ) * I) 1)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        ((ENNReal.tendsto_toReal (by simp)).comp htail_zero)
      have hcont_k :
          ContinuousOn (fun x : ℝ ↦ fderiv ℝ (u (nk k)) ((x : ℂ) + (y : ℂ) * I) 1)
            (uIcc a₁ t) := by
        have h1 : ContinuousOn (fderiv ℝ (u (nk k))) Ω :=
          (hu_cd (nk k)).continuousOn_fderiv_of_isOpen hΩ le_rfl
        have hγ_cont : Continuous (fun x : ℝ ↦ (x : ℂ) + (y : ℂ) * I) :=
          Complex.continuous_ofReal.add continuous_const
        have hmaps : MapsTo (fun x : ℝ ↦ (x : ℂ) + (y : ℂ) * I) (uIcc a₁ t) Ω :=
          fun x hx ↦ by
            rw [uIcc_of_le ht.1] at hx
            exact hrect ⟨by simpa using ⟨hx.1, hx.2.trans ht.2⟩, by simpa using hyIcc⟩
        exact (h1.comp hγ_cont.continuousOn hmaps).clm_apply continuousOn_const
      have hg_sub :
          IntervalIntegrable (fun x : ℝ ↦ D ((x : ℂ) + (y : ℂ) * I) 1) volume a₁ t :=
        hg_int.mono_set
          (by rw [uIcc_of_le ha₁, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)
      rw [← intervalIntegral.integral_sub hcont_k.intervalIntegrable hg_sub]
      calc ‖∫ x in a₁..t, (fderiv ℝ (u (nk k)) ((x : ℂ) + (y : ℂ) * I) 1 -
              D ((x : ℂ) + (y : ℂ) * I) 1)‖
          ≤ ∫ x in a₁..t, ‖fderiv ℝ (u (nk k)) ((x : ℂ) + (y : ℂ) * I) 1 -
              D ((x : ℂ) + (y : ℂ) * I) 1‖ :=
            intervalIntegral.norm_integral_le_integral_norm ht.1
        _ = ∫ x in Ioc a₁ t, ‖fderiv ℝ (u (nk k)) ((x : ℂ) + (y : ℂ) * I) 1 -
              D ((x : ℂ) + (y : ℂ) * I) 1‖ :=
            intervalIntegral.integral_of_le ht.1
        _ ≤ (∫⁻ x in Icc a₁ b₁,
              ‖fderiv ℝ (u (nk k)) ((x : ℂ) + (y : ℂ) * I) -
                D ((x : ℂ) + (y : ℂ) * I)‖ₑ ∂volume).toReal := by
            have hmeas_diff : AEStronglyMeasurable
                (fun x : ℝ ↦ fderiv ℝ (u (nk k)) ((x : ℂ) + (y : ℂ) * I) 1 -
                  D ((x : ℂ) + (y : ℂ) * I) 1) (volume.restrict (Ioc a₁ t)) :=
              (hcont_k.intervalIntegrable.sub hg_sub).aestronglyMeasurable_restrict_uIoc
                |> fun h ↦ by rwa [uIoc_of_le ht.1] at h
            rw [integral_norm_eq_lintegral_eNorm hmeas_diff]
            refine ENNReal.toReal_mono (ne_top_of_le_ne_top hsum_swap (le_tsum
              (fun j ↦ ∫⁻ x in Icc a₁ b₁,
                ‖fderiv ℝ (u (nk j)) ((x : ℂ) + (y : ℂ) * I) -
                  D ((x : ℂ) + (y : ℂ) * I)‖ₑ ∂volume) k)) ?_
            refine (lintegral_mono fun x ↦ ?_).trans
              (lintegral_mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)))
            rw [eNorm_le_iff_norm_le]
            have hsub : fderiv ℝ (u (nk k)) ((x : ℂ) + (y : ℂ) * I) 1 -
                D ((x : ℂ) + (y : ℂ) * I) 1 =
                (fderiv ℝ (u (nk k)) ((x : ℂ) + (y : ℂ) * I) -
                  D ((x : ℂ) + (y : ℂ) * I)) 1 := rfl
            rw [hsub]
            simpa using (fderiv ℝ (u (nk k)) ((x : ℂ) + (y : ℂ) * I) -
              D ((x : ℂ) + (y : ℂ) * I)).le_opNorm 1
    have hlhs_tend : Tendsto (fun k : ℕ ↦
        u (nk k) ((t : ℂ) + (y : ℂ) * I) - u (nk k) ((a₁ : ℂ) + (y : ℂ) * I)) atTop
        (𝓝 (f ((t : ℂ) + (y : ℂ) * I) - f ((a₁ : ℂ) + (y : ℂ) * I))) := by
      have ht_mem : (t : ℂ) + (y : ℂ) * I ∈ R := ⟨by simpa using ht, by simpa using hyIcc⟩
      have ha_mem : (a₁ : ℂ) + (y : ℂ) * I ∈ R :=
        ⟨by simpa using left_mem_Icc.2 ha₁, by simpa using hyIcc⟩
      exact ((hunif_R.tendsto_at ht_mem).comp hnk_top).sub
        ((hunif_R.tendsto_at ha_mem).comp hnk_top)
    have hdiff_eq : f ((t : ℂ) + (y : ℂ) * I) - f ((a₁ : ℂ) + (y : ℂ) * I) =
        ∫ x in a₁..t, D ((x : ℂ) + (y : ℂ) * I) 1 :=
      tendsto_nhds_unique hlhs_tend (hrhs_tend.congr fun k ↦ (hftc k).symm)
    linear_combination hdiff_eq
  -- Branch 2: vertical slices `y ↦ f (x + y * I)` for a.e. `x ∈ Icc a₁ b₁`.
  · have hD_x : ∀ᵐ x : ℝ ∂volume.restrict (Icc a₁ b₁),
        Integrable (fun y : ℝ ↦ D ((x : ℂ) + (y : ℂ) * I))
          (volume.restrict (Icc a₂ b₂)) :=
      hD_prod.prod_right_ae
    have hsum_x : ∀ᵐ x : ℝ ∂volume.restrict (Icc a₁ b₁),
        ∫⁻ y in Icc a₂ b₂, ∑' k : ℕ,
          ‖fderiv ℝ (u (nk k)) ((x : ℂ) + (y : ℂ) * I) -
            D ((x : ℂ) + (y : ℂ) * I)‖ₑ ∂volume ≠ ⊤ := by
      rw [lintegral_prod _ haemeas_sum] at hsum_prod_lt
      exact ae_lt_top' (AEMeasurable.lintegral_prod_right' haemeas_sum) hsum_prod_lt.ne
        |>.mono fun x hx ↦ hx.ne
    have hmem_x : ∀ᵐ x : ℝ ∂volume.restrict (Icc a₁ b₁), x ∈ Icc a₁ b₁ :=
      ae_restrict_mem measurableSet_Icc
    filter_upwards [hD_x, hsum_x, hmem_x] with x hDx hsumx hxIcc
    have hg_int : IntervalIntegrable (fun y : ℝ ↦ D ((x : ℂ) + (y : ℂ) * I) Complex.I)
        volume a₂ b₂ := by
      have h1 : Integrable (fun y : ℝ ↦ D ((x : ℂ) + (y : ℂ) * I) Complex.I)
          (volume.restrict (Icc a₂ b₂)) :=
        (ContinuousLinearMap.apply ℝ ℂ Complex.I).integrable_comp hDx
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ha₂]
      exact h1
    refine absolutelyContinuousOnInterval_of_eq_add_intervalIntegral ha₂ hg_int fun t ht ↦ ?_
    have hftc : ∀ k : ℕ, u (nk k) ((x : ℂ) + (t : ℂ) * I) -
        u (nk k) ((x : ℂ) + (a₂ : ℂ) * I) =
        ∫ y in a₂..t, fderiv ℝ (u (nk k)) ((x : ℂ) + (y : ℂ) * I) Complex.I := by
      intro k
      let γ : ℝ → ℂ := fun y ↦ (x : ℂ) + (y : ℂ) * I
      have hγ_mem : ∀ y ∈ uIcc a₂ t, γ y ∈ Ω := fun y hy ↦ by
        rw [uIcc_of_le ht.1] at hy
        exact hrect ⟨by simpa [γ] using hxIcc, by simpa [γ] using ⟨hy.1, hy.2.trans ht.2⟩⟩
      have hhas : ∀ y ∈ uIcc a₂ t,
          HasDerivAt (fun s : ℝ ↦ u (nk k) (γ s))
            (fderiv ℝ (u (nk k)) (γ y) Complex.I) y := by
        intro y hy
        have hfd : HasFDerivAt (u (nk k)) (fderiv ℝ (u (nk k)) (γ y)) (γ y) :=
          ((hu_cd (nk k)).differentiableOn one_ne_zero).differentiableAt
            (hΩ.mem_nhds (hγ_mem y hy)) |>.hasFDerivAt
        have hγd : HasDerivAt γ Complex.I y := by
          have h1 := ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add
            (x : ℂ)
          simpa [γ] using h1
        exact hfd.comp_hasDerivAt y hγd
      have hcont_d :
          ContinuousOn (fun y : ℝ ↦ fderiv ℝ (u (nk k)) (γ y) Complex.I) (uIcc a₂ t) := by
        have h1 : ContinuousOn (fderiv ℝ (u (nk k))) Ω :=
          (hu_cd (nk k)).continuousOn_fderiv_of_isOpen hΩ le_rfl
        have hγ_cont : Continuous γ :=
          continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
        exact (h1.comp hγ_cont.continuousOn hγ_mem).clm_apply continuousOn_const
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hhas
        hcont_d.intervalIntegrable).symm
    have hsum_swap : ∑' k : ℕ, ∫⁻ y in Icc a₂ b₂,
        ‖fderiv ℝ (u (nk k)) ((x : ℂ) + (y : ℂ) * I) -
          D ((x : ℂ) + (y : ℂ) * I)‖ₑ ∂volume ≠ ⊤ := by
      have haemeas_k : ∀ k : ℕ, AEMeasurable
          (fun y : ℝ ↦ ‖fderiv ℝ (u (nk k)) ((x : ℂ) + (y : ℂ) * I) -
            D ((x : ℂ) + (y : ℂ) * I)‖ₑ) (volume.restrict (Icc a₂ b₂)) := fun k ↦ by
        have hm1 : Measurable (fun y : ℝ ↦ fderiv ℝ (u (nk k)) ((x : ℂ) + (y : ℂ) * I)) :=
          (measurable_fderiv ℝ (u (nk k))).comp
            (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).measurable
        exact (hm1.aestronglyMeasurable.sub hDx.aestronglyMeasurable).eNorm
      rwa [← lintegral_tsum haemeas_k]
    have htail_zero : Tendsto (fun k : ℕ ↦ ∫⁻ y in Icc a₂ b₂,
        ‖fderiv ℝ (u (nk k)) ((x : ℂ) + (y : ℂ) * I) -
          D ((x : ℂ) + (y : ℂ) * I)‖ₑ ∂volume) atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top hsum_swap
    have hrhs_tend : Tendsto (fun k : ℕ ↦ ∫ y in a₂..t,
        fderiv ℝ (u (nk k)) ((x : ℂ) + (y : ℂ) * I) Complex.I) atTop
        (𝓝 (∫ y in a₂..t, D ((x : ℂ) + (y : ℂ) * I) Complex.I)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        ((ENNReal.tendsto_toReal (by simp)).comp htail_zero)
      have hcont_k :
          ContinuousOn (fun y : ℝ ↦ fderiv ℝ (u (nk k)) ((x : ℂ) + (y : ℂ) * I) Complex.I)
            (uIcc a₂ t) := by
        have h1 : ContinuousOn (fderiv ℝ (u (nk k))) Ω :=
          (hu_cd (nk k)).continuousOn_fderiv_of_isOpen hΩ le_rfl
        have hγ_cont : Continuous (fun y : ℝ ↦ (x : ℂ) + (y : ℂ) * I) :=
          continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
        have hmaps : MapsTo (fun y : ℝ ↦ (x : ℂ) + (y : ℂ) * I) (uIcc a₂ t) Ω :=
          fun y hy ↦ by
            rw [uIcc_of_le ht.1] at hy
            exact hrect ⟨by simpa using hxIcc, by simpa using ⟨hy.1, hy.2.trans ht.2⟩⟩
        exact (h1.comp hγ_cont.continuousOn hmaps).clm_apply continuousOn_const
      have hg_sub : IntervalIntegrable (fun y : ℝ ↦ D ((x : ℂ) + (y : ℂ) * I) Complex.I)
          volume a₂ t :=
        hg_int.mono_set
          (by rw [uIcc_of_le ha₂, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)
      rw [← intervalIntegral.integral_sub hcont_k.intervalIntegrable hg_sub]
      calc ‖∫ y in a₂..t, (fderiv ℝ (u (nk k)) ((x : ℂ) + (y : ℂ) * I) Complex.I -
              D ((x : ℂ) + (y : ℂ) * I) Complex.I)‖
          ≤ ∫ y in a₂..t, ‖fderiv ℝ (u (nk k)) ((x : ℂ) + (y : ℂ) * I) Complex.I -
              D ((x : ℂ) + (y : ℂ) * I) Complex.I‖ :=
            intervalIntegral.norm_integral_le_integral_norm ht.1
        _ = ∫ y in Ioc a₂ t, ‖fderiv ℝ (u (nk k)) ((x : ℂ) + (y : ℂ) * I) Complex.I -
              D ((x : ℂ) + (y : ℂ) * I) Complex.I‖ :=
            intervalIntegral.integral_of_le ht.1
        _ ≤ (∫⁻ y in Icc a₂ b₂,
              ‖fderiv ℝ (u (nk k)) ((x : ℂ) + (y : ℂ) * I) -
                D ((x : ℂ) + (y : ℂ) * I)‖ₑ ∂volume).toReal := by
            have hmeas_diff : AEStronglyMeasurable
                (fun y : ℝ ↦ fderiv ℝ (u (nk k)) ((x : ℂ) + (y : ℂ) * I) Complex.I -
                  D ((x : ℂ) + (y : ℂ) * I) Complex.I) (volume.restrict (Ioc a₂ t)) :=
              (hcont_k.intervalIntegrable.sub hg_sub).aestronglyMeasurable_restrict_uIoc
                |> fun h ↦ by rwa [uIoc_of_le ht.1] at h
            rw [integral_norm_eq_lintegral_eNorm hmeas_diff]
            refine ENNReal.toReal_mono (ne_top_of_le_ne_top hsum_swap (le_tsum
              (fun j ↦ ∫⁻ y in Icc a₂ b₂,
                ‖fderiv ℝ (u (nk j)) ((x : ℂ) + (y : ℂ) * I) -
                  D ((x : ℂ) + (y : ℂ) * I)‖ₑ ∂volume) k)) ?_
            refine (lintegral_mono fun y ↦ ?_).trans
              (lintegral_mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)))
            rw [eNorm_le_iff_norm_le]
            have hsub : fderiv ℝ (u (nk k)) ((x : ℂ) + (y : ℂ) * I) Complex.I -
                D ((x : ℂ) + (y : ℂ) * I) Complex.I =
                (fderiv ℝ (u (nk k)) ((x : ℂ) + (y : ℂ) * I) -
                  D ((x : ℂ) + (y : ℂ) * I)) Complex.I := rfl
            rw [hsub]
            simpa using (fderiv ℝ (u (nk k)) ((x : ℂ) + (y : ℂ) * I) -
              D ((x : ℂ) + (y : ℂ) * I)).le_opNorm Complex.I
    have hlhs_tend : Tendsto (fun k : ℕ ↦
        u (nk k) ((x : ℂ) + (t : ℂ) * I) - u (nk k) ((x : ℂ) + (a₂ : ℂ) * I)) atTop
        (𝓝 (f ((x : ℂ) + (t : ℂ) * I) - f ((x : ℂ) + (a₂ : ℂ) * I))) := by
      have ht_mem : (x : ℂ) + (t : ℂ) * I ∈ R := ⟨by simpa using hxIcc, by simpa using ht⟩
      have ha_mem : (x : ℂ) + (a₂ : ℂ) * I ∈ R :=
        ⟨by simpa using hxIcc, by simpa using left_mem_Icc.2 ha₂⟩
      exact ((hunif_R.tendsto_at ht_mem).comp hnk_top).sub
        ((hunif_R.tendsto_at ha_mem).comp hnk_top)
    have hdiff_eq : f ((x : ℂ) + (t : ℂ) * I) - f ((x : ℂ) + (a₂ : ℂ) * I) =
        ∫ y in a₂..t, D ((x : ℂ) + (y : ℂ) * I) Complex.I :=
      tendsto_nhds_unique hlhs_tend (hrhs_tend.congr fun k ↦ (hftc k).symm)
    linear_combination hdiff_eq

end

end Complex
