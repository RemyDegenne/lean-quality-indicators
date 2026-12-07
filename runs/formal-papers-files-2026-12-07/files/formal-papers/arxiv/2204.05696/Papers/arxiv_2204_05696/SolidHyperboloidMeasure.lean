module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Buhmann, Yuan Xu, "Positive definite
   functions on a regular domain", arXiv:2204.05696v1, https://arxiv.org/abs/2204.05696, DOI:
   https://doi.org/10.1093/imanum/drae074. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_05696.SolidHyperboloidPDF

import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Solid Hyperboloid Chebyshev Measure and Lebesgue Density Correspondence

Formalizes the Chebyshev weight and pushforward measure on ${}_\varrho\mathbb{X}^{d+1}$ for
Section 4.3 of Buhmann and Xu, *Positive definite functions on a regular domain*
(`arXiv:2204.05696v1`, `main.tex`, lines 866--874), under standard
Lean axioms: the normalized symmetric Chebyshev probability measure
`solidHyperboloidChebyshevMeasure`, the restricted Lebesgue `withDensity` correspondence
`map_coe_solidHyperboloidChebyshevMeasure`, and the counterexample
`paperSolidHyperboloidWeight_zero_not_withDensity` disproving the paper's weight formula
`|t| / (√(1 - t²) √(1 - ‖x‖²))` even at $\varrho = 0$.

## Main declarations

All declarations reside in `namespace Papers.«arxiv-2204.05696»`:

* `solidHyperboloidChebyshevMeasure`, `solidHyperboloidChebyshevMeasure_def`.
* `measurable_solidHyperboloidChebyshevWeight`, `measurableSet_solidHyperboloid`.
* `map_coe_solidHyperboloidChebyshevMeasure`,
  `instIsProbabilityMeasureSolidHyperboloidChebyshevMeasure`,
  `integral_solidHyperboloidChebyshevMeasure`.
* `paperSolidHyperboloidWeight_zero_not_withDensity`.

## Source correspondence

* `main.tex` (`arXiv:2204.05696v1`), Section 4.3
  (lines 866--874).

## Formalization notes

* **Chebyshev weight radicands (`arXiv:2204.05696v1`, `main.tex`, line 869)**: writes
  $|t| / (\sqrt{1 - t^2}\sqrt{1 - \|x\|^2})$, which has $1 - t^2 < 0$ when $\varrho > 1$
  (`paperChebyshevWeight_neg_radicand_witness`) and fails to equal the true Chebyshev pushforward
  density even at $\varrho = 0$ (`paperSolidHyperboloidWeight_zero_not_withDensity`); repaired with
  $1 + \varrho^2 - t^2$ and $t^2 - \varrho^2 - \|x\|^2$.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Matrix MvPolynomial Nat Polynomial RealInnerProductSpace Topology

namespace Papers.arxiv_2204_05696

open InnerProductSpace Matrix MeasureTheory

/-! ### Section 4.3(c): Chebyshev Weight and Measure Correspondence -/

section SolidHyperboloidMeasureSection

/-- Normalized symmetric Chebyshev probability measure on ${}_\varrho\mathbb{X}^{d+1}$. -/
def solidHyperboloidChebyshevMeasure (d : ℕ) {ϱ : ℝ} (hϱ : 0 ≤ ϱ) :
    Measure (solidHyperboloid d ϱ) :=
  (1 / 2 : ℝ≥0∞) •
    ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 2)))).map
        (sphereToSolidHyperboloid d hϱ 1 (by norm_num)) +
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 2)))).map
        (sphereToSolidHyperboloid d hϱ (-1) (by norm_num)))

theorem solidHyperboloidChebyshevMeasure_def (d : ℕ) {ϱ : ℝ} (hϱ : 0 ≤ ϱ) :
    solidHyperboloidChebyshevMeasure d hϱ =
      (1 / 2 : ℝ≥0∞) •
        ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 2)))).map
            (sphereToSolidHyperboloid d hϱ 1 (by norm_num)) +
          (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 2)))).map
            (sphereToSolidHyperboloid d hϱ (-1) (by norm_num))) := by rfl

theorem measurable_solidHyperboloidChebyshevWeight {d : ℕ} (ϱ : ℝ) :
    Measurable (solidHyperboloidChebyshevWeight d ϱ) := by
  have hfun : solidHyperboloidChebyshevWeight d ϱ = fun p ↦
      |p.2| / (Real.sqrt (1 + ϱ ^ 2 - p.2 ^ 2) *
        Real.sqrt (p.2 ^ 2 - ϱ ^ 2 - ‖p.1‖ ^ 2)) :=
    funext (solidHyperboloidChebyshevWeight_def d ϱ)
  rw [hfun]
  exact continuous_snd.abs.measurable.div
    ((Real.continuous_sqrt.measurable.comp (measurable_const.sub
      (continuous_snd.pow 2).measurable)).mul (Real.continuous_sqrt.measurable.comp
        (((continuous_snd.pow 2).measurable.sub measurable_const).sub
          (continuous_fst.norm.pow 2).measurable)))

theorem measurableSet_solidHyperboloid {d : ℕ} (ϱ : ℝ) :
    MeasurableSet (solidHyperboloid d ϱ) :=
  (isCompact_iff_compactSpace.mpr (instCompactSpaceSolidHyperboloid d ϱ)).isClosed.measurableSet

/-- Under the sphere-to-solid-hyperboloid maps, the symmetric Chebyshev probability measure on
${}_\varrho\mathbb{X}^{d+1}$ equals restricted Lebesgue measure weighted by
$(2 / \omega_{d+1}) W_{0,0}^\varrho(x, t)$. -/
theorem map_coe_solidHyperboloidChebyshevMeasure {d : ℕ} (hd : 1 ≤ d) {ϱ : ℝ} (hϱ : 0 ≤ ϱ) :
    (solidHyperboloidChebyshevMeasure d hϱ).map Subtype.val =
      (volume.restrict (solidHyperboloid d ϱ)).withDensity (fun p ↦
        ENNReal.ofReal ((2 / TauCeti.roundSphereVolume (d + 1)) *
          solidHyperboloidChebyshevWeight d ϱ p)) := by
  classical
  let E := EuclideanSpace ℝ (Fin d); let Z := EuclideanSpace ℝ (Fin (d + 1)); let P := E × ℝ
  let c : ℝ := 2 / TauCeti.roundSphereVolume (d + 1)
  let splitEquiv : Z ≃ᵐ P :=
    (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)).symm.trans
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) (Fin.last d)).trans
        (MeasurableEquiv.prodComm.trans (MeasurableEquiv.prodCongr
          (MeasurableEquiv.toLp 2 (Fin d → ℝ)) (MeasurableEquiv.refl ℝ))))
  have hsplit_apply (z : Z) :
      splitEquiv z = (WithLp.toLp 2 (fun i : Fin d ↦ z (Fin.castSucc i)), z (Fin.last d)) := by
    refine Prod.ext (by ext i; simp [splitEquiv, MeasurableEquiv.prodComm,
      MeasurableEquiv.prodCongr, Fin.insertNthEquiv]; rfl) (by
      simp [splitEquiv, MeasurableEquiv.prodComm, MeasurableEquiv.prodCongr,
        Fin.insertNthEquiv]; rfl)
  have hsplit_norm_sq (z : Z) : ‖(splitEquiv z).1‖ ^ 2 + (splitEquiv z).2 ^ 2 = ‖z‖ ^ 2 := by
    rw [hsplit_apply, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    simp only [Real.norm_eq_abs, sq_abs]
  have hsplit_mp : MeasurePreserving splitEquiv volume volume := by
    have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)).symm volume volume :=
      EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (d + 1))
    have h2 : MeasurePreserving
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) (Fin.last d)) volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) (Fin.last d)
    have h3 : MeasurePreserving (MeasurableEquiv.prodComm : ℝ × (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) × ℝ)
        volume volume := by
      rw [Measure.volume_eq_prod ℝ (Fin d → ℝ), Measure.volume_eq_prod (Fin d → ℝ) ℝ]
      exact Measure.measurePreserving_swap
    have h4 : MeasurePreserving
        (MeasurableEquiv.prodCongr (MeasurableEquiv.toLp 2 (Fin d → ℝ)) (MeasurableEquiv.refl ℝ))
        volume volume := by
      rw [Measure.volume_eq_prod (Fin d → ℝ) ℝ, Measure.volume_eq_prod E ℝ]
      exact (PiLp.volume_preserving_toLp (Fin d)).prod (MeasurePreserving.id volume)
    exact ((h1.trans h2).trans h3).trans h4
  let ballP : Set P := {q : P | ‖q.1‖ ^ 2 + q.2 ^ 2 < 1}
  have hballP_open : IsOpen ballP :=
    isOpen_lt ((continuous_fst.norm.pow 2).add (continuous_snd.pow 2)) continuous_const
  let wP : P → ℝ≥0∞ := fun q ↦ ENNReal.ofReal (c * (1 / Real.sqrt (1 - (‖q.1‖ ^ 2 + q.2 ^ 2))))
  have hwP_meas : Measurable wP :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_const.div
      (Real.continuous_sqrt.measurable.comp (measurable_const.sub
        ((continuous_fst.norm.pow 2).add (continuous_snd.pow 2)).measurable))))
  let μP : Measure P := ((unitBallChebyshevMeasure (d + 1)).map Subtype.val).map splitEquiv
  have hμP_eq : μP = (volume.restrict ballP).withDensity wP := by
    have hcb : (volume : Measure Z).restrict (closedBall 0 1) =
        (volume : Measure Z).restrict (ball 0 1) := by
      rw [← ball_union_sphere, Measure.restrict_union
        (Set.disjoint_left.mpr fun z hz hsz ↦
          not_lt_of_ge (mem_sphere_zero_iff_norm.mp hsz).ge (mem_ball_zero_iff.mp hz))
        isClosed_sphere.measurableSet,
        Measure.restrict_eq_zero.mpr (Measure.addHaar_sphere volume 0 1), add_zero]
    have hpre : splitEquiv ⁻¹' ballP = ball (0 : Z) 1 := by
      ext z; simp only [mem_preimage, mem_ball_zero_iff, ballP, mem_ofPred_eq, hsplit_norm_sq]
      exact ⟨fun h ↦ by nlinarith [norm_nonneg z], fun h ↦ by nlinarith [norm_nonneg z]⟩
    have hmap_ball : ((volume : Measure Z).restrict (ball 0 1)).map splitEquiv =
        volume.restrict ballP := by
      ext A hA
      rw [Measure.map_apply splitEquiv.measurable hA, Measure.restrict_apply
        (splitEquiv.measurable hA), Measure.restrict_apply hA, ← hpre, ← preimage_inter,
        hsplit_mp.measure_preimage (hA.inter hballP_open.measurableSet).nullMeasurableSet]
    dsimp only [μP]; rw [map_coe_unitBallChebyshevMeasure (by omega), hcb,
      MeasurableEquiv.map_withDensity, hmap_ball]
    refine withDensity_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
    have hsq : ‖splitEquiv.symm q‖ ^ 2 = ‖q.1‖ ^ 2 + q.2 ^ 2 := by
      simpa only [splitEquiv.apply_symm_apply] using (hsplit_norm_sq (splitEquiv.symm q)).symm
    simp only [wP, unitBallChebyshevWeight_apply, hsq, c]
  let liftBranch (s : ℝ) (_hs : s ^ 2 = 1) (q : P) : P :=
    (q.1, s * Real.sqrt (ϱ ^ 2 + ‖q.1‖ ^ 2 + q.2 ^ 2))
  have hliftBranch_meas (s : ℝ) (hs : s ^ 2 = 1) : Measurable (liftBranch s hs) :=
    continuous_fst.measurable.prodMk (measurable_const.mul (Real.continuous_sqrt.measurable.comp
      ((measurable_const.add (continuous_fst.norm.pow 2).measurable).add
        (continuous_snd.pow 2).measurable)))
  have hfactor (s : ℝ) (hs : s ^ 2 = 1) :
      (Subtype.val ∘ sphereToSolidHyperboloid d hϱ s hs) =
        liftBranch s hs ∘ splitEquiv ∘ Subtype.val ∘ sphereToBall (d + 1) := by
    ext ξ
    · simp [sphereToSolidHyperboloid_fst_apply, hsplit_apply, coe_sphereToBall_apply]; rfl
    · simp only [Function.comp_apply, liftBranch, sphereToSolidHyperboloid_snd, hsplit_apply]
      congr 2
      have hball_sq := hsplit_norm_sq (sphereToBall (d + 1) ξ : Z)
      rw [hsplit_apply, norm_sphereToBall_sq (d + 1) ξ] at hball_sq
      have hnormS := EuclideanSpace.norm_sq_eq (ξ : EuclideanSpace ℝ (Fin (d + 2)))
      rw [mem_sphere_zero_iff_norm.mp ξ.2, one_pow, Fin.sum_univ_castSucc,
        Fin.sum_univ_castSucc] at hnormS
      simp only [Real.norm_eq_abs, sq_abs] at hnormS
      have hx_eq : ‖WithLp.toLp 2 (fun i : Fin d ↦
            (sphereToBall (d + 1) ξ : Z) (Fin.castSucc i))‖ ^ 2 =
          ∑ i : Fin d, ((ξ : EuclideanSpace ℝ (Fin (d + 2)))
            (Fin.castSucc (Fin.castSucc i))) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs, PiLp.toLp_apply, coe_sphereToBall_apply]
      have hlast : (sphereToBall (d + 1) ξ : Z) (Fin.last d) =
          (ξ : EuclideanSpace ℝ (Fin (d + 2))) (Fin.castSucc (Fin.last d)) := by
        rw [coe_sphereToBall_apply]
      linarith
  have hbranch_map (s : ℝ) (hs : s ^ 2 = 1) :
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 2)))).map
        (sphereToSolidHyperboloid d hϱ s hs)).map Subtype.val =
      μP.map (liftBranch s hs) := by
    rw [Measure.map_map measurable_subtype_coe
        (continuous_sphereToSolidHyperboloid d hϱ s hs).measurable,
      hfactor s hs, ← Measure.map_map (hliftBranch_meas s hs)
        (splitEquiv.measurable.comp (measurable_subtype_coe.comp
          (continuous_sphereToBall (d + 1)).measurable)),
      ← Measure.map_map splitEquiv.measurable
        (measurable_subtype_coe.comp (continuous_sphereToBall (d + 1)).measurable),
      ← Measure.map_map measurable_subtype_coe (continuous_sphereToBall (d + 1)).measurable,
      ← unitBallChebyshevMeasure_def]
  let wX : P → ℝ≥0∞ := fun p ↦
    if p ∈ solidHyperboloid d ϱ then ENNReal.ofReal (c * solidHyperboloidChebyshevWeight d ϱ p)
    else 0
  have hsMeas : MeasurableSet (solidHyperboloid d ϱ) := measurableSet_solidHyperboloid ϱ
  have hwX_meas : Measurable wX :=
    Measurable.ite hsMeas (ENNReal.measurable_ofReal.comp
      (measurable_const.mul (measurable_solidHyperboloidChebyshevWeight ϱ))) measurable_const
  have hRHS_eq : (volume.restrict (solidHyperboloid d ϱ)).withDensity (fun p ↦
      ENNReal.ofReal (c * solidHyperboloidChebyshevWeight d ϱ p)) =
      (volume : Measure P).withDensity wX := by rw [← withDensity_indicator hsMeas]; rfl
  have hfiber (s : ℝ) (hs : s ^ 2 = 1) (x : E) (hx : ‖x‖ < 1) (A : Set P) :
      ∫⁻ u : ℝ in {u : ℝ | (x, u) ∈ ballP}, wP (x, u) * A.indicator 1 (liftBranch s hs (x, u)) =
        (2 : ℝ≥0∞) * ∫⁻ t : ℝ in {t : ℝ | 0 < s * t}, wX (x, t) * A.indicator 1 (x, t) := by
    let r : ℝ := Real.sqrt (1 - ‖x‖ ^ 2)
    have hr_sq : r ^ 2 = 1 - ‖x‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg x])
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by nlinarith [norm_nonneg x])
    let fPos : ℝ → ℝ≥0∞ := fun t ↦ if 0 < s * t then wX (x, t) * A.indicator 1 (x, t) else 0
    have heq_on (u : ℝ) (hu0 : u ≠ 0) (hu2 : u ^ 2 < r ^ 2) :
        wP (x, u) * A.indicator 1 (liftBranch s hs (x, u)) =
          ENNReal.ofReal |s * u / Real.sqrt (ϱ ^ 2 + ‖x‖ ^ 2 + u ^ 2)| *
            fPos (s * Real.sqrt (ϱ ^ 2 + ‖x‖ ^ 2 + u ^ 2)) := by
      let t := s * Real.sqrt (ϱ ^ 2 + ‖x‖ ^ 2 + u ^ 2)
      have hst_pos : 0 < s * t := by
        dsimp only [t]; rw [← mul_assoc, ← sq, hs, one_mul]; exact Real.sqrt_pos.mpr (by positivity)
      have ht_sq : t ^ 2 = ϱ ^ 2 + ‖x‖ ^ 2 + u ^ 2 := by
        dsimp only [t]; rw [mul_pow, hs, one_mul, Real.sq_sqrt (by positivity)]
      have ht_mem : (x, t) ∈ solidHyperboloid d ϱ := by
        rw [mem_solidHyperboloid]; refine ⟨?_, ?_, ?_⟩
        · rw [ht_sq, show ϱ ^ 2 + ‖x‖ ^ 2 + u ^ 2 - ϱ ^ 2 = ‖x‖ ^ 2 + u ^ 2 by ring]
          exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg u])
        · rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hϱ]
          exact Real.sqrt_le_sqrt (by rw [ht_sq]; linarith [sq_nonneg ‖x‖, sq_nonneg u])
        · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by rw [ht_sq]; linarith [hr_sq])
      have hfpos_eq : fPos t =
          ENNReal.ofReal (c * solidHyperboloidChebyshevWeight d ϱ (x, t)) *
            A.indicator 1 (x, t) := by
        dsimp only [fPos, wX]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hst_pos h,
          ite_eq_left_iff.mpr fun h ↦ absurd ht_mem h]
      change wP (x, u) * A.indicator 1 (x, t) = _; rw [hfpos_eq, ← mul_assoc]; congr 1
      have hrad_rad : 0 < ϱ ^ 2 + ‖x‖ ^ 2 + u ^ 2 := by positivity
      have h1 : 0 < 1 - (‖x‖ ^ 2 + u ^ 2) := by linarith [hr_sq]
      have hsabs : |s| = 1 := by nlinarith [sq_abs s, abs_nonneg s]
      have hW_eq : solidHyperboloidChebyshevWeight d ϱ (x, t) =
          Real.sqrt (ϱ ^ 2 + ‖x‖ ^ 2 + u ^ 2) / (Real.sqrt (1 - (‖x‖ ^ 2 + u ^ 2)) * |u|) := by
        rw [solidHyperboloidChebyshevWeight_apply, show |t| = Real.sqrt (ϱ ^ 2 + ‖x‖ ^ 2 + u ^ 2) by
            dsimp only [t]; rw [abs_mul, hsabs, one_mul, abs_of_nonneg (Real.sqrt_nonneg _)],
          ht_sq, show 1 + ϱ ^ 2 - (ϱ ^ 2 + ‖x‖ ^ 2 + u ^ 2) = 1 - (‖x‖ ^ 2 + u ^ 2) by ring,
          show ϱ ^ 2 + ‖x‖ ^ 2 + u ^ 2 - ϱ ^ 2 - ‖x‖ ^ 2 = u ^ 2 by ring, Real.sqrt_sq_eq_abs]
      have hprod_eq : |s * u / Real.sqrt (ϱ ^ 2 + ‖x‖ ^ 2 + u ^ 2)| *
            (c * solidHyperboloidChebyshevWeight d ϱ (x, t)) =
          c * (1 / Real.sqrt (1 - (‖x‖ ^ 2 + u ^ 2))) := by
        rw [abs_div, abs_mul, hsabs, one_mul, abs_of_pos (Real.sqrt_pos.mpr hrad_rad), hW_eq]
        field_simp [abs_ne_zero.mpr hu0, (Real.sqrt_pos.mpr hrad_rad).ne',
          (Real.sqrt_pos.mpr h1).ne']
      dsimp only [wP]; rw [← ENNReal.ofReal_mul (abs_nonneg _), hprod_eq]
    have hsplit_u : ({u : ℝ | (x, u) ∈ ballP} : Set ℝ) =ᵐ[volume] Ioo (-r) 0 ∪ Ioo 0 r := by
      have hball_fiber : {u : ℝ | (x, u) ∈ ballP} = Ioo (-r) r := by
        ext u; change (‖x‖ ^ 2 + u ^ 2 < 1) ↔ (-r < u ∧ u < r)
        exact ⟨fun hu ↦ abs_lt.mp (by
          rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hr_pos.le]
          exact Real.sqrt_lt_sqrt (sq_nonneg u) (by linarith [hr_sq, hu])),
          fun hu ↦ by have hu2 : u ^ 2 < r ^ 2 := sq_lt_sq' hu.1 hu.2; linarith [hr_sq]⟩
      rw [hball_fiber, ae_eq_set]
      have hsub0 : (Ioo (-r) r \ (Ioo (-r) 0 ∪ Ioo 0 r)) ⊆ {(0 : ℝ)} := fun u hu ↦ by
        rw [Set.mem_sdiff, mem_Ioo, mem_union, mem_Ioo, mem_Ioo] at hu
        rw [mem_singleton_iff]; by_contra hu0
        rcases lt_or_gt_of_ne hu0 with h | h <;>
          [exact hu.2 (Or.inl ⟨hu.1.1, h⟩); exact hu.2 (Or.inr ⟨h, hu.1.2⟩)]
      refine ⟨measure_mono_null hsub0 Real.volume_singleton, ?_⟩
      rw [show (Ioo (-r) 0 ∪ Ioo 0 r) \ Ioo (-r) r = ∅ by
        ext u; simp only [Set.mem_sdiff, mem_empty_iff_false, iff_false]
        rintro ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, hnot⟩ <;> exact hnot ⟨by linarith, by linarith⟩, measure_empty]
    let Timg : Set ℝ :=
      {t : ℝ | 0 < s * t ∧ ϱ ^ 2 + ‖x‖ ^ 2 < t ^ 2 ∧ t ^ 2 < ϱ ^ 2 + ‖x‖ ^ 2 + r ^ 2}
    have hset_u : ∫⁻ u : ℝ in {u : ℝ | (x, u) ∈ ballP},
          wP (x, u) * A.indicator 1 (liftBranch s hs (x, u)) =
        (2 : ℝ≥0∞) * ∫⁻ t in Timg, fPos t := by
      rw [setLIntegral_congr hsplit_u, Measure.restrict_union
        (Set.disjoint_left.mpr fun u h1 h2 ↦ by linarith [h1.2, h2.1]) measurableSet_Ioo,
        lintegral_add_measure,
        setLIntegral_congr_fun measurableSet_Ioo (fun u hu ↦
          heq_on u hu.2.ne (sq_lt_sq' hu.1 (by linarith [hu.2, hr_pos]))),
        setLIntegral_congr_fun measurableSet_Ioo (fun u hu ↦
          heq_on u hu.1.ne' (sq_lt_sq' (by linarith [hu.1, hr_pos]) hu.2))]
      exact lintegral_sqrt_fiber_double (by positivity) hr_pos hs fPos
    have hTimg_eq : (Timg : Set ℝ) =ᵐ[volume] {t : ℝ | 0 < s * t} ∩
        {t : ℝ | ϱ ^ 2 + ‖x‖ ^ 2 ≤ t ^ 2 ∧ t ^ 2 ≤ 1 + ϱ ^ 2} := by
      rw [ae_eq_set]
      have hr2_eq : ϱ ^ 2 + ‖x‖ ^ 2 + r ^ 2 = 1 + ϱ ^ 2 := by linarith [hr_sq]
      let B : Set ℝ :=
        {Real.sqrt (ϱ ^ 2 + ‖x‖ ^ 2), -Real.sqrt (ϱ ^ 2 + ‖x‖ ^ 2),
          Real.sqrt (1 + ϱ ^ 2), -Real.sqrt (1 + ϱ ^ 2)}
      refine ⟨by rw [show Timg \ ({t : ℝ | 0 < s * t} ∩
          {t : ℝ | ϱ ^ 2 + ‖x‖ ^ 2 ≤ t ^ 2 ∧ t ^ 2 ≤ 1 + ϱ ^ 2}) = ∅ by
          ext t; simp only [Set.mem_sdiff, mem_empty_iff_false, iff_false]
          rintro ⟨⟨hst, hlo, hhi⟩, hc⟩; exact hc ⟨hst, hlo.le, by linarith [hhi, hr2_eq]⟩,
          measure_empty],
        by
          have hB_null : (volume : Measure ℝ) B = 0 :=
            ((Set.Finite.insert _ (Set.Finite.insert _ (Set.Finite.insert _
              (Set.finite_singleton _)))).measure_zero volume)
          exact measure_mono_null (fun t ht ↦ by
            rw [Set.mem_sdiff, mem_inter_iff, mem_ofPred_eq, mem_ofPred_eq] at ht
            by_contra hnot; apply ht.2
            have hB1 : Real.sqrt (ϱ ^ 2 + ‖x‖ ^ 2) ∈ B := by simp [B]
            have hB2 : -Real.sqrt (ϱ ^ 2 + ‖x‖ ^ 2) ∈ B := by simp [B]
            have hB3 : Real.sqrt (1 + ϱ ^ 2) ∈ B := by simp [B]
            have hB4 : -Real.sqrt (1 + ϱ ^ 2) ∈ B := by simp [B]
            have hne1 : t ^ 2 ≠ ϱ ^ 2 + ‖x‖ ^ 2 := fun hsq ↦ by
              rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq.trans (Real.sq_sqrt (by positivity)).symm)
                with rfl | rfl
              · exact absurd hB1 hnot
              · exact absurd hB2 hnot
            have hne2 : t ^ 2 ≠ 1 + ϱ ^ 2 := fun hsq ↦ by
              rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq.trans (Real.sq_sqrt (by positivity)).symm)
                with rfl | rfl
              · exact absurd hB3 hnot
              · exact absurd hB4 hnot
            exact ⟨ht.1.1, lt_of_le_of_ne ht.1.2.1 hne1.symm,
              by linarith [lt_of_le_of_ne ht.1.2.2 hne2, hr2_eq]⟩) hB_null⟩
    have hlint_t : ∫⁻ t in Timg, fPos t =
        ∫⁻ t in {t : ℝ | 0 < s * t}, wX (x, t) * A.indicator 1 (x, t) := by
      rw [setLIntegral_congr hTimg_eq]
      have hmS : MeasurableSet {t : ℝ | 0 < s * t} :=
        measurableSet_lt measurable_const (measurable_const.mul measurable_id)
      have hmR : MeasurableSet {t : ℝ | ϱ ^ 2 + ‖x‖ ^ 2 ≤ t ^ 2 ∧ t ^ 2 ≤ 1 + ϱ ^ 2} :=
        (measurableSet_le measurable_const (measurable_id.pow_const 2)).inter
          (measurableSet_le (measurable_id.pow_const 2) measurable_const)
      rw [← lintegral_indicator (hmS.inter hmR), ← lintegral_indicator hmS]
      refine lintegral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      by_cases ht1 : 0 < s * t
      · by_cases ht2 : ϱ ^ 2 + ‖x‖ ^ 2 ≤ t ^ 2 ∧ t ^ 2 ≤ 1 + ϱ ^ 2
        · have hm : t ∈ {t : ℝ | 0 < s * t} ∩
              {t : ℝ | ϱ ^ 2 + ‖x‖ ^ 2 ≤ t ^ 2 ∧ t ^ 2 ≤ 1 + ϱ ^ 2} := ⟨ht1, ht2⟩
          rw [indicator_of_mem hm, indicator_of_mem (show t ∈ {t : ℝ | 0 < s * t} from ht1)]
          dsimp only [fPos]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ht1 h]
        · have hnm : t ∉ {t : ℝ | 0 < s * t} ∩
              {t : ℝ | ϱ ^ 2 + ‖x‖ ^ 2 ≤ t ^ 2 ∧ t ^ 2 ≤ 1 + ϱ ^ 2} := fun h ↦ ht2 h.2
          rw [indicator_of_notMem hnm, indicator_of_mem (show t ∈ {t : ℝ | 0 < s * t} from ht1)]
          have hnot_X : (x, t) ∉ solidHyperboloid d ϱ := fun hm ↦ ht2
            ⟨by have := solidHyperboloid_rad1_nonneg hϱ ⟨(x, t), hm⟩; linarith,
             by have := solidHyperboloid_rad2_nonneg ⟨(x, t), hm⟩; linarith⟩
          dsimp only [wX]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_X, zero_mul]
      · have hnm : t ∉ {t : ℝ | 0 < s * t} ∩
            {t : ℝ | ϱ ^ 2 + ‖x‖ ^ 2 ≤ t ^ 2 ∧ t ^ 2 ≤ 1 + ϱ ^ 2} := fun h ↦ ht1 h.1
        rw [indicator_of_notMem hnm, indicator_of_notMem (show t ∉ {t : ℝ | 0 < s * t} from ht1)]
    rw [hset_u, hlint_t]
  have hbranch_eval (s : ℝ) (hs : s ^ 2 = 1) (A : Set P) (hA : MeasurableSet A) :
      μP.map (liftBranch s hs) A =
        (2 : ℝ≥0∞) * ∫⁻ x : E,
          ∫⁻ t : ℝ in {t : ℝ | 0 < s * t}, wX (x, t) * A.indicator 1 (x, t) := by
    let F : P → ℝ≥0∞ := ballP.indicator (fun q ↦ wP q * A.indicator 1 (liftBranch s hs q))
    have hF_meas : Measurable F :=
      (hwP_meas.mul ((measurable_one.indicator hA).comp (hliftBranch_meas s hs))).indicator
        hballP_open.measurableSet
    have hLHS : μP.map (liftBranch s hs) A = ∫⁻ x : E, ∫⁻ u : ℝ, F (x, u) := by
      rw [Measure.map_apply (hliftBranch_meas s hs) hA, hμP_eq,
        withDensity_apply wP ((hliftBranch_meas s hs) hA),
        Measure.restrict_restrict ((hliftBranch_meas s hs) hA),
        ← lintegral_indicator (((hliftBranch_meas s hs) hA).inter hballP_open.measurableSet)]
      have hF_eq : ((liftBranch s hs ⁻¹' A ∩ ballP).indicator wP) = F := by
        ext q
        by_cases hqB : q ∈ ballP <;> by_cases hqA : liftBranch s hs q ∈ A <;> simp [F, hqB, hqA]
      rw [hF_eq]; exact lintegral_prod F hF_meas.aemeasurable
    let G : P → ℝ≥0∞ := {p : P | 0 < s * p.2}.indicator (fun p ↦ wX p * A.indicator 1 p)
    have hG_meas : Measurable G :=
      (hwX_meas.mul (measurable_one.indicator hA)).indicator
        (measurableSet_lt measurable_const (measurable_const.mul continuous_snd.measurable))
    have hRHS_fun (x : E) :
        (∫⁻ t : ℝ in {t : ℝ | 0 < s * t}, wX (x, t) * A.indicator 1 (x, t)) =
          ∫⁻ t : ℝ, G (x, t) := by
      have hm_st : MeasurableSet {t : ℝ | 0 < s * t} :=
        measurableSet_lt measurable_const (measurable_const.mul measurable_id)
      rw [← lintegral_indicator hm_st]
      exact lintegral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
        by_cases ht : 0 < s * t <;> simp [G, ht])
    have hae : (fun x : E ↦ ∫⁻ u : ℝ, F (x, u)) =ᵐ[volume]
        fun x : E ↦ (2 : ℝ≥0∞) * ∫⁻ t : ℝ, G (x, t) := by
      have hsp0 : (volume : Measure E) (sphere (0 : E) 1) = 0 := by
        let _instN : NeZero d := ⟨by omega⟩; exact Measure.addHaar_sphere volume 0 1
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun x hx ↦ ?_) hsp0
      rw [mem_ofPred_eq] at hx; rw [mem_sphere_zero_iff_norm]; by_contra hne; apply hx
      rcases lt_or_gt_of_ne hne with hxlt | hxgt
      · have hFu : (∫⁻ u : ℝ, F (x, u)) = ∫⁻ u : ℝ in {u : ℝ | (x, u) ∈ ballP},
            wP (x, u) * A.indicator 1 (liftBranch s hs (x, u)) := by
          have hm_xu : MeasurableSet {u : ℝ | (x, u) ∈ ballP} :=
            hballP_open.measurableSet.preimage (measurable_const.prodMk measurable_id)
          rw [← lintegral_indicator hm_xu]
          exact lintegral_congr_ae (Filter.Eventually.of_forall fun u ↦ by
            by_cases hu : (x, u) ∈ ballP <;> simp [F, hu])
        rw [hFu, ← hRHS_fun x]; exact hfiber s hs x hxlt A
      · have hF0 : ∀ u : ℝ, F (x, u) = 0 := fun u ↦ indicator_of_notMem (fun hu ↦ by
          change ‖x‖ ^ 2 + u ^ 2 < 1 at hu; nlinarith [sq_nonneg u, norm_nonneg x]) _
        have hG0 : ∀ t : ℝ, G (x, t) = 0 := fun t ↦ by
          dsimp only [G]; by_cases ht : 0 < s * t
          · rw [indicator_of_mem ht]
            have hnot_X : (x, t) ∉ solidHyperboloid d ϱ := fun hm ↦ by
              have h1x : 1 < ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
              linarith [solidHyperboloid_rad1_nonneg hϱ ⟨(x, t), hm⟩,
                solidHyperboloid_rad2_nonneg ⟨(x, t), hm⟩]
            dsimp only [wX]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_X, zero_mul]
          · exact indicator_of_notMem ht _
        simp_rw [hF0, hG0]; simp
    rw [hLHS, lintegral_congr_ae hae, lintegral_const_mul _ hG_meas.lintegral_prod_right']
    simp_rw [hRHS_fun]
  ext A hA
  rw [solidHyperboloidChebyshevMeasure_def, Measure.map_smul _ measurable_subtype_coe.aemeasurable,
    Measure.map_add _ _ measurable_subtype_coe, hbranch_map 1 (by norm_num),
    hbranch_map (-1) (by norm_num), smul_apply, add_apply, smul_eq_mul,
    hbranch_eval 1 (by norm_num) A hA, hbranch_eval (-1) (by norm_num) A hA]
  let Gpos : P → ℝ≥0∞ := {p : P | 0 < (1 : ℝ) * p.2}.indicator (fun p ↦ wX p * A.indicator 1 p)
  let Gneg : P → ℝ≥0∞ := {p : P | 0 < (-1 : ℝ) * p.2}.indicator (fun p ↦ wX p * A.indicator 1 p)
  have hGpos_meas : Measurable Gpos := (hwX_meas.mul (measurable_one.indicator hA)).indicator
    (measurableSet_lt measurable_const (measurable_const.mul continuous_snd.measurable))
  have hsplit_s (s : ℝ) (x : E) :
      ∫⁻ t : ℝ in {t : ℝ | 0 < s * t}, wX (x, t) * A.indicator 1 (x, t) =
        ∫⁻ t : ℝ, {p : P | 0 < s * p.2}.indicator (fun p ↦ wX p * A.indicator 1 p) (x, t) := by
    have hm_st : MeasurableSet {t : ℝ | 0 < s * t} :=
      measurableSet_lt measurable_const (measurable_const.mul measurable_id)
    rw [← lintegral_indicator hm_st]
    exact lintegral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
      by_cases ht : 0 < s * t <;> simp [ht])
  have h12 : (1 / 2 : ℝ≥0∞) * (2 : ℝ≥0∞) = 1 := by
    rw [one_div]; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  rw [← mul_add, ← mul_assoc, h12, one_mul]
  simp_rw [hsplit_s 1, hsplit_s (-1)]
  change (∫⁻ x : E, ∫⁻ t : ℝ, Gpos (x, t)) + (∫⁻ x : E, ∫⁻ t : ℝ, Gneg (x, t)) = _
  rw [← lintegral_add_left hGpos_meas.lintegral_prod_right']
  have hcomb (x : E) : (∫⁻ t : ℝ, Gpos (x, t)) + (∫⁻ t : ℝ, Gneg (x, t)) =
      ∫⁻ t : ℝ, wX (x, t) * A.indicator 1 (x, t) := by
    have hadd := lintegral_add_left (μ := volume)
      (hGpos_meas.comp ((measurable_const (a := x)).prodMk measurable_id)) (fun t ↦ Gneg (x, t))
    simp only [Function.comp_apply, id_eq] at hadd; rw [← hadd]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_iff.mpr (show (volume : Measure ℝ) {t : ℝ | ¬ t ≠ 0} = 0 by simp)] with t ht0
    rcases lt_or_gt_of_ne ht0 with ht | ht
    · have h1 : ¬ ((x, t) ∈ {p : P | 0 < (1 : ℝ) * p.2}) := by
        change ¬ (0 < (1 : ℝ) * t); linarith
      have h2 : (x, t) ∈ {p : P | 0 < (-1 : ℝ) * p.2} := by change 0 < (-1 : ℝ) * t; linarith
      dsimp only [Gpos, Gneg]; rw [indicator_of_notMem h1, indicator_of_mem h2, zero_add]
    · have h1 : (x, t) ∈ {p : P | 0 < (1 : ℝ) * p.2} := by change 0 < (1 : ℝ) * t; linarith
      have h2 : ¬ ((x, t) ∈ {p : P | 0 < (-1 : ℝ) * p.2}) := by
        change ¬ (0 < (-1 : ℝ) * t); linarith
      dsimp only [Gpos, Gneg]; rw [indicator_of_mem h1, indicator_of_notMem h2, add_zero]
  simp_rw [hcomb]
  change (∫⁻ x : E, ∫⁻ t : ℝ, (fun p : P ↦ wX p * A.indicator 1 p) (x, t)) = _
  rw [← lintegral_prod (fun p : P ↦ wX p * A.indicator 1 p)
    (hwX_meas.mul (measurable_one.indicator hA)).aemeasurable, hRHS_eq,
    withDensity_apply _ hA, ← lintegral_indicator hA]
  congr 1; ext p; simp only [Set.indicator_apply]; by_cases hp : p ∈ A <;> simp [hp]

instance instIsProbabilityMeasureSolidHyperboloidChebyshevMeasure (d : ℕ) {ϱ : ℝ} (hϱ : 0 ≤ ϱ) :
    IsProbabilityMeasure (solidHyperboloidChebyshevMeasure d hϱ) where
  measure_univ := by
    rw [solidHyperboloidChebyshevMeasure_def, smul_apply, add_apply,
      Measure.map_apply (continuous_sphereToSolidHyperboloid d hϱ 1 (by norm_num)).measurable
        MeasurableSet.univ,
      Measure.map_apply (continuous_sphereToSolidHyperboloid d hϱ (-1) (by norm_num)).measurable
        MeasurableSet.univ,
      preimage_univ, preimage_univ, measure_univ, smul_eq_mul, one_add_one_eq_two, one_div]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem integral_solidHyperboloidChebyshevMeasure {d : ℕ} {ϱ : ℝ} (hϱ : 0 ≤ ϱ)
    {g : solidHyperboloid d ϱ → ℝ} (hg : Continuous g) :
    ∫ p, g p ∂solidHyperboloidChebyshevMeasure d hϱ =
      (∫ ξ, g (sphereToSolidHyperboloid d hϱ 1 (by norm_num) ξ)
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 2))) +
        ∫ ξ, g (sphereToSolidHyperboloid d hϱ (-1) (by norm_num) ξ)
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 2)))) / 2 := by
  let μS := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 2)))
  let μ₁ := μS.map (sphereToSolidHyperboloid d hϱ 1 (by norm_num))
  let μ₂ := μS.map (sphereToSolidHyperboloid d hϱ (-1) (by norm_num))
  have _inst1 : IsFiniteMeasure μ₁ := by dsimp [μ₁]; infer_instance
  have _inst2 : IsFiniteMeasure μ₂ := by dsimp [μ₂]; infer_instance
  have hi₁ : Integrable g μ₁ :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi₂ : Integrable g μ₂ :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [solidHyperboloidChebyshevMeasure_def, integral_smul_measure, integral_add_measure hi₁ hi₂]
  change (1 / 2 : ℝ≥0∞).toReal * (∫ p, g p ∂μ₁ + ∫ p, g p ∂μ₂) = _
  rw [show (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) by norm_num,
    integral_map (continuous_sphereToSolidHyperboloid d hϱ 1 _).measurable.aemeasurable
      hg.aestronglyMeasurable,
    integral_map (continuous_sphereToSolidHyperboloid d hϱ (-1) _).measurable.aemeasurable
      hg.aestronglyMeasurable]
  ring

/-- Even at `ϱ = 0`, the paper's weight formula `|t| / (√(1 - t²) √(1 - ‖x‖²))` (`main.tex`,
line 869) fails to equal the Chebyshev pushforward density on ${}_0\mathbb{X}^2$ for any
normalizing constant `c : ℝ`. -/
theorem paperSolidHyperboloidWeight_zero_not_withDensity (c : ℝ) :
    (solidHyperboloidChebyshevMeasure 1 (le_refl 0)).map Subtype.val ≠
      (volume.restrict (solidHyperboloid 1 0)).withDensity (fun p ↦
        ENNReal.ofReal (c * (|p.2| / (Real.sqrt (1 - p.2 ^ 2) * Real.sqrt (1 - ‖p.1‖ ^ 2))))) := by
  intro heq
  let E := EuclideanSpace ℝ (Fin 1) × ℝ
  let wTrue : E → ℝ := fun p ↦
    (2 / TauCeti.roundSphereVolume 2) * solidHyperboloidChebyshevWeight 1 0 p
  let wPaper : E → ℝ := fun p ↦
    c * (|p.2| / (Real.sqrt (1 - p.2 ^ 2) * Real.sqrt (1 - ‖p.1‖ ^ 2)))
  have hwd :
      (volume.restrict (solidHyperboloid 1 0)).withDensity (fun p ↦ ENNReal.ofReal (wTrue p)) =
      (volume.restrict (solidHyperboloid 1 0)).withDensity (fun p ↦ ENNReal.ofReal (wPaper p)) :=
    (map_coe_solidHyperboloidChebyshevMeasure (d := 1) le_rfl le_rfl).symm.trans heq
  have hvol2 : TauCeti.roundSphereVolume 2 = 4 * Real.pi := by
    rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]; norm_num
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq, Real.rpow_add Real.pi_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
    field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr Real.pi_pos).ne']; ring
  have hpi : (2 : ℝ) / TauCeti.roundSphereVolume 2 = 1 / (2 * Real.pi) := by
    rw [hvol2]; field_simp; ring
  have hpt_eq {x₀ t₀ r : ℝ} (hr : 0 < r) (hx_hi : |x₀| + r ≤ 3 / 5)
      (ht_lo : 7 / 10 ≤ t₀ - r) (ht_hi : t₀ + r ≤ 4 / 5) :
      wTrue (EuclideanSpace.single 0 x₀, t₀) = wPaper (EuclideanSpace.single 0 x₀, t₀) := by
    let p₀ : E := (EuclideanSpace.single 0 x₀, t₀); let B : Set E := ball p₀ r
    have hq_bds {q : E} (hq : q ∈ B) : ‖q.1‖ ≤ 3 / 5 ∧ 7 / 10 ≤ q.2 ∧ q.2 ≤ 4 / 5 := by
      have hdist := mem_ball_iff_norm.mp hq
      have htri : ‖q.1‖ ≤ ‖q.1 - p₀.1‖ + ‖p₀.1‖ := by
        calc ‖q.1‖ = ‖(q.1 - p₀.1) + p₀.1‖ := by rw [sub_add_cancel]
          _ ≤ ‖q.1 - p₀.1‖ + ‖p₀.1‖ := norm_add_le _ _
      have hp1 : ‖p₀.1‖ = |x₀| := by change ‖EuclideanSpace.single (0 : Fin 1) x₀‖ = |x₀|; simp
      have h1 : ‖q.1 - p₀.1‖ < r := (norm_fst_le (q - p₀)).trans_lt hdist
      have h2 := abs_lt.mp ((norm_snd_le (q - p₀)).trans_lt hdist)
      change -r < q.2 - t₀ ∧ q.2 - t₀ < r at h2
      exact ⟨by linarith, by linarith, by linarith⟩
    have hB_sub : B ⊆ solidHyperboloid 1 0 := fun q hq ↦ by
      obtain ⟨hq1, hlo, hhi⟩ := hq_bds hq
      rw [mem_solidHyperboloid, zero_pow two_ne_zero, sub_zero, add_zero, Real.sqrt_one,
        Real.sqrt_sq_eq_abs, abs_of_nonneg (by linarith : 0 ≤ q.2)]
      exact ⟨by linarith, by linarith, by linarith⟩
    have hB_eq : (volume.restrict B).withDensity (fun p ↦ ENNReal.ofReal (wTrue p)) =
        (volume.restrict B).withDensity (fun p ↦ ENNReal.ofReal (wPaper p)) := by
      rw [← Measure.restrict_restrict_of_subset hB_sub,
        ← restrict_withDensity isOpen_ball.measurableSet, hwd,
        restrict_withDensity isOpen_ball.measurableSet, Measure.restrict_restrict_of_subset hB_sub]
    have hwT_meas : Measurable (fun p : E ↦ ENNReal.ofReal (wTrue p)) :=
      ENNReal.measurable_ofReal.comp
        (measurable_const.mul (measurable_solidHyperboloidChebyshevWeight 0))
    have hwP_meas : Measurable (fun p : E ↦ ENNReal.ofReal (wPaper p)) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul (continuous_snd.abs.measurable.div
        ((Real.continuous_sqrt.measurable.comp (measurable_const.sub
          (continuous_snd.pow 2).measurable)).mul (Real.continuous_sqrt.measurable.comp
            (measurable_const.sub (continuous_fst.norm.pow 2).measurable)))))
    have h_bdd (q : E) (hq : q ∈ B) : ENNReal.ofReal (wTrue q) ≤ ENNReal.ofReal 100 := by
      obtain ⟨hq1, hlo, hhi⟩ := hq_bds hq
      refine ENNReal.ofReal_le_ofReal ?_
      have hs1 : (1 / 2 : ℝ) ≤ Real.sqrt (1 + 0 ^ 2 - q.2 ^ 2) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; exact Real.sqrt_le_sqrt (by nlinarith)
      have hs2 : (1 / 4 : ℝ) ≤ Real.sqrt (q.2 ^ 2 - 0 ^ 2 - ‖q.1‖ ^ 2) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]
        exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg q.1])
      have hnum : (1 / (2 * Real.pi)) * |q.2| ≤ 1 := by
        rw [abs_of_nonneg (by linarith)]
        have hpi2 : (1 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
        have hdiv : 1 / (2 * Real.pi) ≤ 1 := div_le_one_of_le₀ hpi2.le (by positivity)
        nlinarith
      dsimp only [wTrue]; rw [solidHyperboloidChebyshevWeight_apply, hpi]
      calc (1 / (2 * Real.pi)) * (|q.2| / (Real.sqrt (1 + 0 ^ 2 - q.2 ^ 2) *
              Real.sqrt (q.2 ^ 2 - 0 ^ 2 - ‖q.1‖ ^ 2)))
          = ((1 / (2 * Real.pi)) * |q.2|) / (Real.sqrt (1 + 0 ^ 2 - q.2 ^ 2) *
              Real.sqrt (q.2 ^ 2 - 0 ^ 2 - ‖q.1‖ ^ 2)) := by ring
        _ ≤ 1 / ((1 / 2) * (1 / 4)) := div_le_div₀ (by norm_num) hnum (by norm_num)
            (mul_le_mul hs1 hs2 (by norm_num) (Real.sqrt_nonneg _))
        _ ≤ 100 := by norm_num
    have hfin : ∫⁻ q, ENNReal.ofReal (wTrue q) ∂(volume.restrict B) ≠ ⊤ := by
      refine ne_of_lt (lt_of_le_of_lt (lintegral_mono_ae (ae_restrict_of_forall_mem
        measurableSet_ball h_bdd)) ?_)
      rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top isBounded_ball.measure_lt_top
    have hae_B := (withDensity_eq_iff hwT_meas.aemeasurable hwP_meas.aemeasurable hfin).mp hB_eq
    obtain ⟨hp1, hp2_lo, hp2_hi⟩ := hq_bds (mem_ball_self hr)
    have hcontT : ContinuousAt (fun q : E ↦ ENNReal.ofReal (wTrue q)) p₀ := by
      have h1 : 0 < 1 + 0 ^ 2 - p₀.2 ^ 2 := by nlinarith
      have h2 : 0 < p₀.2 ^ 2 - 0 ^ 2 - ‖p₀.1‖ ^ 2 := by nlinarith [norm_nonneg p₀.1]
      simp_rw [wTrue, solidHyperboloidChebyshevWeight_def]
      exact ENNReal.continuous_ofReal.continuousAt.comp (ContinuousAt.mul continuousAt_const
        (ContinuousAt.div continuousAt_snd.abs ((ContinuousAt.sqrt (continuousAt_const.sub
          (continuousAt_snd.pow 2))).mul (ContinuousAt.sqrt (((continuousAt_snd.pow 2).sub
            continuousAt_const).sub (continuousAt_fst.norm.pow 2))))
          (mul_ne_zero (Real.sqrt_pos.mpr h1).ne' (Real.sqrt_pos.mpr h2).ne')))
    have hcontP : ContinuousAt (fun q : E ↦ ENNReal.ofReal (wPaper q)) p₀ := by
      have h1 : 0 < 1 - p₀.2 ^ 2 := by nlinarith
      have h2 : 0 < 1 - ‖p₀.1‖ ^ 2 := by nlinarith [norm_nonneg p₀.1]
      exact ENNReal.continuous_ofReal.continuousAt.comp (ContinuousAt.mul continuousAt_const
        (ContinuousAt.div continuousAt_snd.abs ((ContinuousAt.sqrt (continuousAt_const.sub
          (continuousAt_snd.pow 2))).mul (ContinuousAt.sqrt (continuousAt_const.sub
            (continuousAt_fst.norm.pow 2))))
          (mul_ne_zero (Real.sqrt_pos.mpr h1).ne' (Real.sqrt_pos.mpr h2).ne')))
    have hoff_eq : ENNReal.ofReal (wTrue p₀) = ENNReal.ofReal (wPaper p₀) := by
      by_contra hne
      obtain ⟨U, V, hUo, hVo, hpu, hpv, hUV⟩ := t2_separation hne
      have hsep : ∀ᶠ q in 𝓝 p₀, ENNReal.ofReal (wTrue q) ≠ ENNReal.ofReal (wPaper q) := by
        filter_upwards [hcontT.preimage_mem_nhds (hUo.mem_nhds hpu),
          hcontP.preimage_mem_nhds (hVo.mem_nhds hpv)] with q hq1 hq2 heq
        exact Set.disjoint_left.mp hUV hq1 (by dsimp only; rw [heq]; exact hq2)
      obtain ⟨W, hW_sub, hW_open, hp₀_W⟩ :=
        _root_.mem_nhds_iff.mp (Filter.inter_mem (isOpen_ball.mem_nhds (mem_ball_self hr)) hsep)
      have hW_pos : 0 < (volume : Measure E).restrict B W := by
        rw [Measure.restrict_apply hW_open.measurableSet,
          Set.inter_eq_left.mpr (fun q hq ↦ (hW_sub hq).1)]
        exact hW_open.measure_pos volume ⟨p₀, hp₀_W⟩
      have _instNe : (ae (((volume : Measure E).restrict B).restrict W)).NeBot :=
        ae_neBot.mpr (by rw [Ne, Measure.restrict_eq_zero]; exact hW_pos.ne')
      obtain ⟨q, hqW, hqeq⟩ := ((ae_restrict_mem hW_open.measurableSet).and
        (ae_restrict_of_ae hae_B)).exists
      exact (hW_sub hqW).2 hqeq
    have hwT_pos : 0 < wTrue p₀ := by
      have hvol := TauCeti.roundSphereVolume_pos 2
      have h1 : 0 < 1 + 0 ^ 2 - p₀.2 ^ 2 := by nlinarith
      have h2 : 0 < p₀.2 ^ 2 - 0 ^ 2 - ‖p₀.1‖ ^ 2 := by nlinarith [norm_nonneg p₀.1]
      dsimp only [wTrue]; rw [solidHyperboloidChebyshevWeight_apply]
      have hp2_pos : 0 < p₀.2 := by linarith
      positivity
    have hwP_nn : 0 ≤ wPaper p₀ := by
      by_contra hlt; push Not at hlt
      rw [ENNReal.ofReal_of_nonpos hlt.le] at hoff_eq
      exact (ENNReal.ofReal_pos.mpr hwT_pos).ne' hoff_eq
    exact (ENNReal.ofReal_eq_ofReal_iff hwT_pos.le hwP_nn).mp hoff_eq
  have h1 := hpt_eq (x₀ := 0) (t₀ := 3 / 4) (r := 1 / 20) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h2 := hpt_eq (x₀ := 1 / 2) (t₀ := 3 / 4) (r := 1 / 20) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h1s : wTrue (EuclideanSpace.single 0 0, 3 / 4) =
      (1 / (2 * Real.pi)) * (1 / Real.sqrt (1 - (3 / 4 : ℝ) ^ 2)) := by
    dsimp only [wTrue]; rw [solidHyperboloidChebyshevWeight_apply, hpi]
    have h0n : ‖(EuclideanSpace.single (0 : Fin 1) (0 : ℝ))‖ = 0 := by simp
    rw [h0n, zero_pow two_ne_zero, sub_zero, add_zero, sub_zero,
      Real.sqrt_sq (by norm_num), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    field_simp
  have h1p : wPaper (EuclideanSpace.single 0 0, 3 / 4) =
      c * ((3 / 4 : ℝ) / Real.sqrt (1 - (3 / 4 : ℝ) ^ 2)) := by
    dsimp only [wPaper]
    have h0n : ‖(EuclideanSpace.single (0 : Fin 1) (0 : ℝ))‖ = 0 := by simp
    rw [h0n, zero_pow two_ne_zero, sub_zero, Real.sqrt_one, mul_one,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)]
  have hc_val : c = (2 / 3 : ℝ) / Real.pi := by
    have hsr : Real.sqrt (1 - (3 / 4 : ℝ) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [h1s, h1p] at h1; field_simp [Real.pi_ne_zero, hsr] at h1 ⊢; linarith
  have h2s : wTrue (EuclideanSpace.single 0 (1 / 2), 3 / 4) =
      (1 / (2 * Real.pi)) * ((3 / 4 : ℝ) / (Real.sqrt (7 / 16) * Real.sqrt (5 / 16))) := by
    dsimp only [wTrue]; rw [solidHyperboloidChebyshevWeight_apply, hpi]
    have hn : ‖(EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ))‖ = 1 / 2 := by simp
    rw [hn, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)]; norm_num
  have h2p : wPaper (EuclideanSpace.single 0 (1 / 2), 3 / 4) =
      c * ((3 / 4 : ℝ) / (Real.sqrt (7 / 16) * Real.sqrt (3 / 4))) := by
    dsimp only [wPaper]
    have hn : ‖(EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ))‖ = 1 / 2 := by simp
    rw [hn, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)]; norm_num
  rw [h2s, h2p, hc_val] at h2
  have hsr7 : Real.sqrt (7 / 16 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsr5 : Real.sqrt (5 / 16 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsr3 : Real.sqrt (3 / 4 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsqeq : Real.sqrt (3 / 4 : ℝ) = (4 / 3 : ℝ) * Real.sqrt (5 / 16 : ℝ) := by
    field_simp [Real.pi_ne_zero, hsr7, hsr5, hsr3] at h2; linarith
  have hsq2 := congrArg (fun u : ℝ ↦ u ^ 2) hsqeq
  rw [Real.sq_sqrt (by norm_num), mul_pow, Real.sq_sqrt (by norm_num)] at hsq2
  norm_num at hsq2

end SolidHyperboloidMeasureSection

end Papers.arxiv_2204_05696

end
