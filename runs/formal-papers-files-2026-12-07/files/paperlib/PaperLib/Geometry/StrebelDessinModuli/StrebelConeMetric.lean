module

public import PaperLib.Geometry.StrebelDessinModuli.RingDomainMetric
public import PaperLib.Geometry.StrebelDessinModuli.ConeSphericalWitnesses

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Canonical Cone Spherical Metric of a Unit-Residue Strebel Differential

Given a unit-circumference four-simple-zero Jenkins--Strebel quadratic differential `q` on
`OnePoint ℂ`, constructs its canonical constant-curvature `+1` cone spherical metric
`strebelConeMetric q : FourThreePiConeMetric` with divisor `strebelConeDivisorOf q` (`3π` cone
angles at the four simple zeros of `q`, smooth at the four poles and along the critical graph) and
establishes strict `GL (Fin 2) ℂ` Möbius equivariance.

## Main declarations

* `TauCeti.RiemannSurface.strebelDensityOf`: canonical affine density built from a `RingAtlas`.
* `TauCeti.RiemannSurface.strebelDensityOf_eventuallyEq_roundSphere_pullback`: unified local
  spherical-pullback representation at every finite non-zero (both inside ring domains and on the
  smooth critical graph via the local primitive `cosh²` half-disk argument).
* `TauCeti.RiemannSurface.strebelConeMetric`: canonical `(3π, 3π, 3π, 3π)` cone spherical metric
  associated to `{q // IsUnitFourSimpleZeroStrebel q}`.
* `TauCeti.RiemannSurface.strebelConeMetric_divisor`,
  `TauCeti.RiemannSurface.strebelConeMetric_pullback`: divisor identification and strict
  `GL (Fin 2) ℂ` Möbius equivariance.
-/

public noncomputable section

open Complex Filter Function IsManifold Matrix Metric OnePoint Set Topology
open scoped Manifold MatrixGroups

namespace TauCeti.RiemannSurface

open PaperLib.Geometry.StrebelDessinModuli

private def mat2' (a b c d : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d

private def invGL : GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (mat2' 0 1 1 0) (by
    simp [mat2', Matrix.det_fin_two])

private def mobEval (A : GL (Fin 2) ℂ) (z : ℂ) : ℂ :=
  (A 0 0 * z + A 0 1) / (A 1 0 * z + A 1 1)

private def mobDeriv (A : GL (Fin 2) ℂ) (z : ℂ) : ℂ :=
  (A : Matrix (Fin 2) (Fin 2) ℂ).det / (A 1 0 * z + A 1 1) ^ 2

private lemma smul_coe_eq_mobEval (A : GL (Fin 2) ℂ) {z : ℂ} (hd : A 1 0 * z + A 1 1 ≠ 0) :
    A • (z : OnePoint ℂ) = ((mobEval A z : ℂ) : OnePoint ℂ) := by
  rw [OnePoint.smul_some_eq_ite]; simp [hd, mobEval]

private lemma hasDerivAt_mobEval (A : GL (Fin 2) ℂ) {z : ℂ} (hd : A 1 0 * z + A 1 1 ≠ 0) :
    HasDerivAt (mobEval A) (mobDeriv A z) z := by
  refine ((((hasDerivAt_id' z).const_mul (A 0 0)).add_const (A 0 1)).div
    (((hasDerivAt_id' z).const_mul (A 1 0)).add_const (A 1 1)) hd).congr_deriv ?_
  rw [mobDeriv, Matrix.det_fin_two]; ring

/-! ### 1. Strebel metric density, atlas independence, and Möbius pullback -/

/-- The canonical affine density associated to a unit-circumference ring-domain atlas `D` of `q`:
equals `roundSphereDensity (ψ_p z) * ‖(ψ_p ∘ coe)'(z)‖²` on each ring domain `U_p` and
`4π² ‖q_aff(z)‖` on the complement of `⋃ p, U_p`. -/
def strebelDensityOf {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)}
    (D : RingAtlas q P) (z : ℂ) : ℝ := by
  classical
  exact if h : ∃ p : P, (z : OnePoint ℂ) ∈ D.U p then
    let p := Classical.choose h
    roundSphereDensity (D.ψ p (z : OnePoint ℂ)) *
      ‖deriv (fun u : ℂ ↦ D.ψ p (u : OnePoint ℂ)) z‖ ^ 2
  else 4 * Real.pi ^ 2 * ‖q.coeff affineChart z‖

/-- On each ring domain `U p`, `strebelDensityOf D z` is the spherical pullback of `D.ψ p`. -/
lemma strebelDensityOf_of_mem {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)}
    (D : RingAtlas q P) {p : P} {z : ℂ} (hz : (z : OnePoint ℂ) ∈ D.U p) :
    strebelDensityOf D z =
      roundSphereDensity (D.ψ p (z : OnePoint ℂ)) *
        ‖deriv (fun u : ℂ ↦ D.ψ p (u : OnePoint ℂ)) z‖ ^ 2 := by
  classical
  have hex : ∃ p' : P, (z : OnePoint ℂ) ∈ D.U p' := ⟨p, hz⟩
  simp only [strebelDensityOf, hex, ↓reduceDIte]
  have hp : Classical.choose hex = p := by
    by_contra hne
    exact Set.disjoint_left.mp (D.pairwise_disjoint hne) (Classical.choose_spec hex) hz
  rw [hp]

/-- Away from `⋃ p, U p`, `strebelDensityOf D z` equals `4π² ‖q_aff(z)‖`. -/
lemma strebelDensityOf_of_notMem {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)}
    (D : RingAtlas q P) {z : ℂ} (hz : ∀ p : P, (z : OnePoint ℂ) ∉ D.U p) :
    strebelDensityOf D z = 4 * Real.pi ^ 2 * ‖q.coeff affineChart z‖ := by
  classical
  have hnot : ¬ ∃ p : P, (z : OnePoint ℂ) ∈ D.U p := fun ⟨p, hp⟩ ↦ hz p hp
  simp only [strebelDensityOf, hnot, ↓reduceDIte]

/-- For `3 ≤ P.card`, `strebelDensityOf D` is independent of the choice of ring-domain atlas `D`. -/
theorem strebelDensityOf_eq_of_ringAtlas {q : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} (hP : 3 ≤ P.card) (D₁ D₂ : RingAtlas q P) :
    strebelDensityOf D₁ = strebelDensityOf D₂ := by
  ext z
  by_cases h : ∃ p : P, (z : OnePoint ℂ) ∈ D₁.U p
  · obtain ⟨p, hz₁⟩ := h
    obtain ⟨hU, c, hc1, hψ⟩ := ringDomain_unique hP D₁ D₂ p
    have hz₂ : (z : OnePoint ℂ) ∈ D₂.U p := hU.symm ▸ hz₁
    rw [strebelDensityOf_of_mem D₁ hz₁, strebelDensityOf_of_mem D₂ hz₂, hψ _ hz₁]
    have hev : (fun u : ℂ ↦ D₂.ψ p (u : OnePoint ℂ)) =ᶠ[𝓝 z]
        fun u : ℂ ↦ c * D₁.ψ p (u : OnePoint ℂ) := by
      filter_upwards [((D₁.isOpen_mem p).1.preimage OnePoint.continuous_coe).mem_nhds hz₁] with u hu
      exact hψ _ hu
    rw [hev.deriv_eq, deriv_const_mul _ (D₁.differentiableAt_ψ_coe p hz₁),
      roundSphereDensity_def, roundSphereDensity_def, norm_mul, norm_mul, hc1, one_mul, one_mul]
  · push Not at h
    have h₂ : ∀ p : P, (z : OnePoint ℂ) ∉ D₂.U p := fun p hp ↦
      h p ((ringDomain_unique hP D₁ D₂ p).1 ▸ hp)
    rw [strebelDensityOf_of_notMem D₁ h, strebelDensityOf_of_notMem D₂ h₂]

/-- Away from poles, `strebelDensityOf D z ≤ 4π² ‖q_aff(z)‖`. -/
lemma strebelDensityOf_le_four_pi_sq {q : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} (D : RingAtlas q P) {z : ℂ} (hzP : (z : OnePoint ℂ) ∉ P) :
    strebelDensityOf D z ≤ 4 * Real.pi ^ 2 * ‖q.coeff affineChart z‖ := by
  by_cases h : ∃ p : P, (z : OnePoint ℂ) ∈ D.U p
  · obtain ⟨p, hzp⟩ := h
    rw [strebelDensityOf_of_mem D hzp,
      D.roundSphereDensity_pullback_eq p hzp (fun heq ↦ hzP (heq ▸ p.2))]
    have hle := RingAtlas.four_mul_sq_div_one_add_sq_le_one ‖D.ψ p (z : OnePoint ℂ)‖
    have hnn : 0 ≤ 4 * Real.pi ^ 2 * ‖q.coeff affineChart z‖ := by positivity
    nlinarith
  · push Not at h
    rw [strebelDensityOf_of_notMem D h]

/-- At any finite zero of `q`, `strebelDensityOf D z = 0`. -/
lemma strebelDensityOf_eq_zero_of_order_pos {q : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} (hq : q.IsStrebelOn P (fun _ ↦ 1)) (D : RingAtlas q P)
    {z : ℂ} (hz : (0 : WithTop ℤ) < q.order (z : OnePoint ℂ)) :
    strebelDensityOf D z = 0 := by
  have hnotU : ∀ p : P, (z : OnePoint ℂ) ∉ D.U p := fun p ↦ D.notMem_U_of_order_pos hq hz p
  rw [strebelDensityOf_of_notMem D hnotU]
  have hzP : (z : OnePoint ℂ) ∉ P := fun hp ↦ hnotU ⟨_, hp⟩ (D.isOpen_mem ⟨_, hp⟩).2
  have han : AnalyticAt ℂ (q.coeff affineChart) z := by
    simpa [QuadraticDifferential.holomorphicAt_def, OnePoint.chartAt_coe, OnePoint.affineChart_coe]
      using hq.holomorphicAt_of_notMem hzP
  have hord : (0 : WithTop ℤ) < _root_.meromorphicOrderAt (q.coeff affineChart) z := by
    simpa [QuadraticDifferential.order_def, OnePoint.chartAt_coe, OnePoint.affineChart_coe] using hz
  have hq0 : q.coeff affineChart z = 0 := by
    by_contra hne
    have h0 : analyticOrderAt (q.coeff affineChart) z = 0 :=
      analyticOrderAt_eq_zero.mpr (Or.inr hne)
    rw [han.meromorphicOrderAt_eq, h0] at hord
    exact lt_irrefl _ hord
  simp [hq0]

private lemma mobius_map_mem {P : Finset (OnePoint ℂ)} (A : GL (Fin 2) ℂ)
    {x : OnePoint ℂ} (hx : x ∈ P.map (mobiusDiffeomorph A).symm.toEquiv.toEmbedding) :
    mobiusDiffeomorph A x ∈ P := by
  rcases Finset.mem_map.mp hx with ⟨a, ha, hae⟩
  have hx' : (mobiusDiffeomorph A).symm a = x := hae
  rw [← hx', (mobiusDiffeomorph A).apply_symm_apply]
  exact ha

/-- Pullback of a `RingAtlas` along a Möbius diffeomorphism `mobiusDiffeomorph A`. -/
def RingAtlas.pullbackMobius {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)}
    (D : RingAtlas q P) (A : GL (Fin 2) ℂ) :
    RingAtlas (q.pullback (mobiusDiffeomorph A))
      (P.map (mobiusDiffeomorph A).symm.toEquiv.toEmbedding) where
  U p' := (mobiusDiffeomorph A) ⁻¹' D.U ⟨mobiusDiffeomorph A p'.1, mobius_map_mem A p'.2⟩
  φ p' := (mobiusDiffeomorph A).symm ∘ D.φ ⟨mobiusDiffeomorph A p'.1, mobius_map_mem A p'.2⟩
  ψ p' := D.ψ ⟨mobiusDiffeomorph A p'.1, mobius_map_mem A p'.2⟩ ∘ mobiusDiffeomorph A
  isOpen_mem p' := ⟨(D.isOpen_mem _).1.preimage (mobiusDiffeomorph A).continuous,
    (D.isOpen_mem _).2⟩
  pairwise_disjoint p₁ p₂ hne :=
    (D.pairwise_disjoint (fun h ↦ hne (Subtype.ext <|
      (mobiusDiffeomorph A).injective (congrArg Subtype.val h)))).preimage _
  dense_iUnion := by
    let e := mobiusDiffeomorph A
    have hunion : (⋃ p' : P.map e.symm.toEquiv.toEmbedding,
        e ⁻¹' D.U ⟨e p'.1, mobius_map_mem A p'.2⟩) = e ⁻¹' (⋃ p : P, D.U p) := by
      ext x
      simp only [mem_iUnion, mem_preimage]
      constructor
      · rintro ⟨p', hp'⟩; exact ⟨⟨e p'.1, mobius_map_mem A p'.2⟩, hp'⟩
      · rintro ⟨p, hp⟩
        refine ⟨⟨e.symm p.1, Finset.mem_map.mpr ⟨p.1, p.2, rfl⟩⟩, ?_⟩
        have hto : (⟨e (e.symm p.1), mobius_map_mem A
            (Finset.mem_map.mpr ⟨p.1, p.2, rfl⟩)⟩ : P) = p :=
          Subtype.ext (e.apply_symm_apply p.1)
        rwa [hto]
    rw [hunion]
    exact dense_iff_inter_open.mpr fun U hUo hUne ↦ by
      obtain ⟨y, hyU, hy⟩ := D.dense_iUnion.inter_open_nonempty (e '' U)
        (e.toHomeomorph.isOpenMap U hUo) (hUne.image e)
      obtain ⟨x, hxU, rfl⟩ := hyU
      exact ⟨x, hxU, hy⟩
  mapsTo_φ p' w hw := by
    simp only [mem_preimage, Function.comp_apply, (mobiusDiffeomorph A).apply_symm_apply]
    exact D.mapsTo_φ _ hw
  mapsTo_ψ p' x hx := D.mapsTo_ψ _ hx
  leftInvOn p' w hw := by
    simp only [Function.comp_apply, (mobiusDiffeomorph A).apply_symm_apply]
    exact D.leftInvOn _ hw
  rightInvOn p' x hx := by
    simp only [Function.comp_apply, D.rightInvOn _ hx, (mobiusDiffeomorph A).symm_apply_apply]
  φ_zero p' := by
    simp only [Function.comp_apply, D.φ_zero]
    exact (mobiusDiffeomorph A).symm_apply_apply p'.1
  mdiff_φ p' := fun w hw ↦
    (((mobiusDiffeomorph A).symm.contMDiff.mdifferentiable (by simp) _).comp w
      (D.mdiffAt_φ _ hw)).mdifferentiableWithinAt
  mdiff_ψ p' := (D.mdiff_ψ _).comp
    ((mobiusDiffeomorph A).contMDiff.mdifferentiable (by simp)).mdifferentiableOn (fun _ hx ↦ hx)
  pullback_coeff p' w hw := by
    let e := mobiusDiffeomorph A
    let p : P := ⟨e p'.1, mobius_map_mem A p'.2⟩
    have he_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (e : OnePoint ℂ → OnePoint ℂ) :=
      e.contMDiff.mdifferentiable (by simp)
    have hes_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (e.symm : OnePoint ℂ → OnePoint ℂ) :=
      e.symm.contMDiff.mdifferentiable (by simp)
    have hcomp : (q.pullback e).pullback (e.symm ∘ D.φ p) w = q.pullback (D.φ p) w := by
      have h2 := q.pullback_comp_apply
        ((hes_md (D.φ p w)).comp w (D.mdiffAt_φ p hw.1)) (he_md (e.symm (D.φ p w)))
      have heq : (e : OnePoint ℂ → OnePoint ℂ) ∘ (e.symm ∘ D.φ p) = D.φ p :=
        funext fun t ↦ e.apply_symm_apply _
      rw [← h2, heq]
    have hcoeff : ((q.pullback e).pullback (e.symm ∘ D.φ p)).coeff
        (OpenPartialHomeomorph.refl ℂ) w =
        (q.pullback (D.φ p)).coeff (OpenPartialHomeomorph.refl ℂ) w := by
      rw [QuadraticDifferential.coeff_def, QuadraticDifferential.coeff_def]
      have h' : (q.pullback e).pullback (e.symm ∘ D.φ p)
          ((OpenPartialHomeomorph.refl ℂ).symm w) =
          q.pullback (D.φ p) ((OpenPartialHomeomorph.refl ℂ).symm w) := hcomp
      rw [h']
    rw [hcoeff, D.pullback_coeff p w hw]

/-- Pointwise Möbius pullback law for `strebelDensityOf` away from `A 1 0 * z + A 1 1 = 0`. -/
theorem strebelDensityOf_pullbackMobius {q : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} (D : RingAtlas q P) (A : GL (Fin 2) ℂ) {z : ℂ}
    (hd : A 1 0 * z + A 1 1 ≠ 0) :
    strebelDensityOf (D.pullbackMobius A) z =
      strebelDensityOf D ((A 0 0 * z + A 0 1) / (A 1 0 * z + A 1 1)) *
        ‖(A : Matrix (Fin 2) (Fin 2) ℂ).det / (A 1 0 * z + A 1 1) ^ 2‖ ^ 2 := by
  change strebelDensityOf (D.pullbackMobius A) z =
    strebelDensityOf D (mobEval A z) * ‖mobDeriv A z‖ ^ 2
  let e := mobiusDiffeomorph A
  have hez : e (z : OnePoint ℂ) = ((mobEval A z : ℂ) : OnePoint ℂ) := by
    rw [mobiusDiffeomorph_apply, smul_coe_eq_mobEval A hd]
  have hden_ev : ∀ᶠ u : ℂ in 𝓝 z, A 1 0 * u + A 1 1 ≠ 0 :=
    ((by fun_prop : ContinuousAt (fun u : ℂ ↦ A 1 0 * u + A 1 1) z).eventually_ne hd)
  by_cases h : ∃ p : P, ((mobEval A z : ℂ) : OnePoint ℂ) ∈ D.U p
  · obtain ⟨p, hp⟩ := h
    let p' : (P.map e.symm.toEquiv.toEmbedding) :=
      ⟨e.symm p.1, Finset.mem_map.mpr ⟨p.1, p.2, rfl⟩⟩
    have hto : (⟨e p'.1, mobius_map_mem A p'.2⟩ : P) = p :=
      Subtype.ext (e.apply_symm_apply p.1)
    have hzp' : (z : OnePoint ℂ) ∈ (D.pullbackMobius A).U p' := by
      dsimp only [RingAtlas.pullbackMobius]
      rw [mem_preimage, show (⟨mobiusDiffeomorph A p'.1, mobius_map_mem A p'.2⟩ : P) = p from hto,
        show mobiusDiffeomorph A (z : OnePoint ℂ) = ((mobEval A z : ℂ) : OnePoint ℂ) from hez]
      exact hp
    rw [strebelDensityOf_of_mem (D.pullbackMobius A) hzp', strebelDensityOf_of_mem D hp]
    have hψ_eq : (fun u : ℂ ↦ (D.pullbackMobius A).ψ p' (u : OnePoint ℂ)) =ᶠ[𝓝 z]
        (fun u : ℂ ↦ D.ψ p (u : OnePoint ℂ)) ∘ mobEval A := by
      filter_upwards [hden_ev] with u hu
      dsimp only [RingAtlas.pullbackMobius, Function.comp_apply]
      rw [show (⟨mobiusDiffeomorph A p'.1, mobius_map_mem A p'.2⟩ : P) = p from hto,
        mobiusDiffeomorph_apply, smul_coe_eq_mobEval A hu]
    have hval : (D.pullbackMobius A).ψ p' (z : OnePoint ℂ) =
        D.ψ p ((mobEval A z : ℂ) : OnePoint ℂ) := hψ_eq.self_of_nhds
    have hder : deriv (fun u : ℂ ↦ (D.pullbackMobius A).ψ p' (u : OnePoint ℂ)) z =
        deriv (fun u : ℂ ↦ D.ψ p (u : OnePoint ℂ)) (mobEval A z) * mobDeriv A z := by
      rw [hψ_eq.deriv_eq]
      exact ((D.differentiableAt_ψ_coe p hp).hasDerivAt.comp z (hasDerivAt_mobEval A hd)).deriv
    rw [hval, hder, norm_mul, mul_pow, mul_assoc]
  · push Not at h
    have h' : ∀ p' : (P.map e.symm.toEquiv.toEmbedding),
        (z : OnePoint ℂ) ∉ (D.pullbackMobius A).U p' := fun p' hp' ↦ by
      dsimp only [RingAtlas.pullbackMobius] at hp'
      rw [mem_preimage,
        show mobiusDiffeomorph A (z : OnePoint ℂ) = ((mobEval A z : ℂ) : OnePoint ℂ) from hez]
        at hp'
      exact h _ hp'
    rw [strebelDensityOf_of_notMem (D.pullbackMobius A) h', strebelDensityOf_of_notMem D h]
    have hpb := q.coeff_pullback (φ := e) (x := (z : OnePoint ℂ))
      (e := affineChart) (d := affineChart)
      affineChart_mem_maxAtlas affineChart_mem_maxAtlas
      (by simp [OnePoint.affineChart_source]) (by rw [hez]; simp [OnePoint.affineChart_source])
      (e.contMDiff.mdifferentiable (by simp) _)
    rw [OnePoint.affineChart_coe, hez, OnePoint.affineChart_coe] at hpb
    have hev_chart : ((affineChart ∘ (e : OnePoint ℂ → OnePoint ℂ)) ∘ affineChart.symm) =ᶠ[𝓝 z]
        mobEval A := by
      filter_upwards [hden_ev] with u hu
      dsimp only [Function.comp_apply]
      rw [OnePoint.affineChart_symm_apply]
      change affineChart (mobiusDiffeomorph A (u : OnePoint ℂ)) = mobEval A u
      rw [mobiusDiffeomorph_apply, smul_coe_eq_mobEval A hu, OnePoint.affineChart_coe]
    rw [hpb, hev_chart.deriv_eq, (hasDerivAt_mobEval A hd).deriv, norm_mul, norm_pow]
    ring

/-! ### 2. Local spherical-pullback representation and constant curvature `+1` -/

/-- For every finite non-zero `z₀` of `q`, `strebelDensityOf D` agrees on a neighborhood of `z₀`
with the spherical pullback `roundSphereDensity (f z) * ‖f'(z)‖²` of a local biholomorphism `f`. -/
theorem strebelDensityOf_eventuallyEq_roundSphere_pullback {q : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} (hq : q.IsStrebelOn P (fun _ ↦ 1)) (D : RingAtlas q P)
    {z₀ : ℂ} (hz₀ : (z₀ : OnePoint ℂ) ∉ q.zeroFinset) :
    ∃ f : ℂ → ℂ, ContDiffAt ℂ ⊤ f z₀ ∧ deriv f z₀ ≠ 0 ∧
      strebelDensityOf D =ᶠ[𝓝 z₀] fun z ↦ roundSphereDensity (f z) * ‖deriv f z‖ ^ 2 := by
  by_cases hU : ∃ p : P, (z₀ : OnePoint ℂ) ∈ D.U p
  · obtain ⟨p, hzp⟩ := hU
    refine ⟨fun z ↦ D.ψ p (z : OnePoint ℂ), ?_, D.deriv_ψ_coe_ne_zero p hzp, ?_⟩
    · have hopen : IsOpen {z : ℂ | (z : OnePoint ℂ) ∈ D.U p} :=
        (D.isOpen_mem p).1.preimage OnePoint.continuous_coe
      exact ((D.differentiableOn_ψ_coe p).analyticOnNhd hopen z₀ hzp).contDiffAt
    · filter_upwards [((D.isOpen_mem p).1.preimage OnePoint.continuous_coe).mem_nhds hzp] with z hz
      exact strebelDensityOf_of_mem D hz
  · push Not at hU
    -- `z₀` lies on the critical graph and is neither a pole nor a zero of `q`.
    have hzP : (z₀ : OnePoint ℂ) ∉ P := fun hp ↦ hU ⟨_, hp⟩ (D.isOpen_mem ⟨_, hp⟩).2
    have hhol : q.HolomorphicAt (z₀ : OnePoint ℂ) := hq.holomorphicAt_of_notMem hzP
    have hne : q.coeff affineChart z₀ ≠ 0 := by
      intro h0
      have han : AnalyticAt ℂ (q.coeff affineChart) z₀ := by
        simpa [QuadraticDifferential.holomorphicAt_def, OnePoint.chartAt_coe,
          OnePoint.affineChart_coe] using hhol
      have hord_ne : q.order (z₀ : OnePoint ℂ) ≠ ⊤ := hq.order_ne_top _
      have hpos_an : 0 < analyticOrderAt (q.coeff affineChart) z₀ := by
        rw [pos_iff_ne_zero]
        intro ha0
        rcases analyticOrderAt_eq_zero.mp ha0 with hna | hne0
        · exact hna han
        · exact hne0 h0
      have hpos : (0 : WithTop ℤ) < q.order (z₀ : OnePoint ℂ) := by
        rw [QuadraticDifferential.order_def, OnePoint.chartAt_coe, OnePoint.affineChart_coe,
          han.meromorphicOrderAt_eq]
        cases ho : analyticOrderAt (q.coeff affineChart) z₀ with
        | top => simp
        | coe n =>
          rw [ho] at hpos_an
          exact WithTop.coe_lt_coe.mpr (Int.natCast_pos.mpr (Nat.cast_pos.mp hpos_an))
      exact hz₀
        ((QuadraticDifferential.mem_zeroFinset_iff hq.meromorphicAt hq.order_ne_top).mpr hpos)
    obtain ⟨V₀, δ₀, w, v, hV₀o, hz₀V₀, hδ₀, hmw₀, hmv₀, hli₀, hri₀, hw0, hv0,
      hw_diff₀, hv_diff₀, hw_sq₀⟩ := exists_local_primitive_chart hhol hne
    -- Shrink `δ` so that `v '' ball 0 δ` avoids the finite pole set `P`.
    have hnoP_nhds : (fun t : ℂ ↦ (v t : OnePoint ℂ)) ⁻¹' (P : Set (OnePoint ℂ))ᶜ ∈ 𝓝 (0 : ℂ) := by
      have hcont : ContinuousAt (fun t : ℂ ↦ (v t : OnePoint ℂ)) 0 :=
        OnePoint.continuous_coe.continuousAt.comp
          (hv_diff₀.differentiableAt (ball_mem_nhds 0 hδ₀)).continuousAt
      exact hcont.preimage_mem_nhds
        (P.finite_toSet.isClosed.isOpen_compl.mem_nhds (by simpa [hv0] using hzP))
    obtain ⟨δ₁, hδ₁, hδ₁sub⟩ := Metric.mem_nhds_iff.mp hnoP_nhds
    let δ : ℝ := min δ₀ δ₁
    have hδ : 0 < δ := lt_min hδ₀ hδ₁
    have hδ_le₀ : δ ≤ δ₀ := min_le_left _ _
    have hδ_le₁ : δ ≤ δ₁ := min_le_right _ _
    let B : Set ℂ := ball (0 : ℂ) δ
    let V : Set ℂ := V₀ ∩ w ⁻¹' B
    have hVo : IsOpen V := hw_diff₀.continuousOn.isOpen_inter_preimage hV₀o isOpen_ball
    have hz₀V : z₀ ∈ V := ⟨hz₀V₀, by simp [B, hw0, hδ]⟩
    have hv_notP : ∀ t ∈ B, (v t : OnePoint ℂ) ∉ P := fun t ht ↦
      hδ₁sub (ball_subset_ball hδ_le₁ ht)
    have hv_maps : MapsTo v B V := fun t ht ↦
      ⟨hmv₀ (ball_subset_ball hδ_le₀ ht), by
        simpa [mem_preimage, hri₀ (ball_subset_ball hδ_le₀ ht)] using ht⟩
    have hv_diff : DifferentiableOn ℂ v B := hv_diff₀.mono (ball_subset_ball hδ_le₀)
    have hopen_v : ∀ {s : Set ℂ}, IsOpen s → s ⊆ B → IsOpen (v '' s) := fun {s} hs hsub ↦ by
      have heq : v '' s = V ∩ w ⁻¹' s := by
        ext z; constructor
        · rintro ⟨t, ht, rfl⟩
          exact ⟨hv_maps (hsub ht), by simpa [hri₀ (ball_subset_ball hδ_le₀ (hsub ht))] using ht⟩
        · rintro ⟨⟨hzV₀, hzwB⟩, hzs⟩
          exact ⟨w z, hzs, hli₀ hzV₀⟩
      rw [heq]
      exact (hw_diff₀.mono inter_subset_left).continuousOn.isOpen_inter_preimage hVo hs
    -- Key half-disk lemma: any connected component `C` of `{t ∈ B | ↑(v t) ∈ D.U p}` is a half-disk
    -- `{t ∈ B | t.re > log ‖c‖}` or `{t ∈ B | t.re < -log ‖c‖}` with `‖c‖ ≥ 1`.
    have hhalf : ∀ (p : P) (u : ℂ), u ∈ B → (v u : OnePoint ℂ) ∈ D.U p →
        ∃ (c : ℂ), c ≠ 0 ∧ 1 ≤ ‖c‖ ∧
          ((∀ t ∈ B, 0 < t.re ∧ Real.log ‖c‖ < t.re →
              (v t : OnePoint ℂ) ∈ D.U p ∧ D.ψ p (v t : OnePoint ℂ) = c * Complex.exp (-t)) ∧
            (0 < u.re ∧ Real.log ‖c‖ < u.re) ∨
          (∀ t ∈ B, t.re < 0 ∧ t.re < -Real.log ‖c‖ →
              (v t : OnePoint ℂ) ∈ D.U p ∧ D.ψ p (v t : OnePoint ℂ) = c * Complex.exp t) ∧
            (u.re < 0 ∧ u.re < -Real.log ‖c‖)) := by
      intro p u huB huU
      let Wp : Set ℂ := B ∩ (fun t ↦ (v t : OnePoint ℂ)) ⁻¹' D.U p
      have hWpo : IsOpen Wp :=
        (OnePoint.continuous_coe.comp_continuousOn hv_diff.continuousOn).isOpen_inter_preimage
          isOpen_ball (D.isOpen_mem p).1
      let C : Set ℂ := connectedComponentIn Wp u
      have huWp : u ∈ Wp := ⟨huB, huU⟩
      have hCo : IsOpen C := hWpo.connectedComponentIn
      have hCc : IsPreconnected C := isPreconnected_connectedComponentIn
      have hCsub : C ⊆ Wp := connectedComponentIn_subset Wp u
      have huC : u ∈ C := mem_connectedComponentIn huWp
      let g : ℂ → ℂ := fun t ↦ D.ψ p (v t : OnePoint ℂ)
      have hg_diff : DifferentiableOn ℂ g C := fun t ht ↦
        ((D.differentiableAt_ψ_coe p (hCsub ht).2).comp t
          (hv_diff.differentiableAt (isOpen_ball.mem_nhds (hCsub ht).1))).differentiableWithinAt
      have hg0 : ∀ t ∈ C, g t ≠ 0 := fun t ht h0 ↦ by
        have hpeq : (v t : OnePoint ℂ) = p.1 := (D.ψ_eq_zero_iff p (hCsub ht).2).mp h0
        exact hv_notP t (hCsub ht).1 (hpeq ▸ p.2)
      have hode : ∀ t ∈ C, (deriv g t) ^ 2 = (deriv id t) ^ 2 * (g t) ^ 2 := fun t ht ↦ by
        have htB : t ∈ B := (hCsub ht).1
        have htU : (v t : OnePoint ℂ) ∈ D.U p := (hCsub ht).2
        have hdv : DifferentiableAt ℂ v t := hv_diff.differentiableAt (isOpen_ball.mem_nhds htB)
        have hdψ : DifferentiableAt ℂ (fun x : ℂ ↦ D.ψ p (x : OnePoint ℂ)) (v t) :=
          D.differentiableAt_ψ_coe p htU
        have hdg : deriv g t = deriv (fun x : ℂ ↦ D.ψ p (x : OnePoint ℂ)) (v t) * deriv v t :=
          (hdψ.hasDerivAt.comp t hdv.hasDerivAt).deriv
        have hdwv : deriv w (v t) * deriv v t = 1 := by
          have hev : w ∘ v =ᶠ[𝓝 t] id :=
            Filter.mem_of_superset (isOpen_ball.mem_nhds htB) fun s hs ↦
              hri₀ (ball_subset_ball hδ_le₀ hs)
          have hdw : DifferentiableAt ℂ w (v t) :=
            hw_diff₀.differentiableAt (hV₀o.mem_nhds (hmv₀ (ball_subset_ball hδ_le₀ htB)))
          have := (hdw.hasDerivAt.comp t hdv.hasDerivAt).deriv
          rw [hev.deriv_eq, deriv_id] at this
          exact this.symm
        have hsq_ψ := D.deriv_ψ_coe_sq p htU (fun hpeq ↦ hv_notP t htB (hpeq ▸ p.2))
        have hsq_w := (hw_sq₀ (v t) (hmv₀ (ball_subset_ball hδ_le₀ htB))).1
        rw [deriv_id, one_pow, one_mul, hdg, mul_pow, hsq_ψ]
        change -(4 * (Real.pi : ℂ) ^ 2) * q.coeff affineChart (v t) * (g t) ^ 2 * deriv v t ^ 2 =
          (g t) ^ 2
        calc -(4 * (Real.pi : ℂ) ^ 2) * q.coeff affineChart (v t) * (g t) ^ 2 * deriv v t ^ 2
            = (-(4 * (Real.pi : ℂ) ^ 2) * q.coeff affineChart (v t)) * deriv v t ^ 2 *
                (g t) ^ 2 := by ring
          _ = (deriv w (v t) * deriv v t) ^ 2 * (g t) ^ 2 := by rw [← hsq_w]; ring
          _ = (g t) ^ 2 := by rw [hdwv, one_pow, one_mul]
      obtain ⟨c, hc0, hplus | hminus⟩ := eq_mul_exp_or_exp_neg_of_deriv_sq_eq hCo hCc
        hg_diff differentiableOn_id hg0 hode
      · -- Case `g t = c * exp t` on `C`.
        have hplus' : ∀ t ∈ C, g t = c * Complex.exp t := fun t ht ↦ hplus t ht
        have hcu : ‖c * Complex.exp u‖ < 1 := by
          rw [← hplus' u huC]
          simpa [Metric.mem_ball, dist_zero_right] using D.mapsTo_ψ p huU
        have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
        let H : Set ℂ := B ∩ {t : ℂ | t.re < -Real.log ‖c‖}
        have hHo : IsOpen H :=
          isOpen_ball.inter (isOpen_lt Complex.continuous_re continuous_const)
        have hHcvx : Convex ℝ H := (convex_ball 0 δ).inter <| by
          intro x hx y hy a b ha hb hab
          change (a • x + b • y).re < -Real.log ‖c‖
          change x.re < -Real.log ‖c‖ at hx
          change y.re < -Real.log ‖c‖ at hy
          simp only [Complex.add_re, Complex.real_smul, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          have hpos : 0 < a * (-Real.log ‖c‖ - x.re) + b * (-Real.log ‖c‖ - y.re) := by
            rcases eq_or_lt_of_le ha with rfl | ha'
            · have hb1 : b = 1 := by linarith
              rw [hb1]; linarith
            · have : 0 < a * (-Real.log ‖c‖ - x.re) := mul_pos ha' (by linarith)
              have : 0 ≤ b * (-Real.log ‖c‖ - y.re) := mul_nonneg hb (by linarith)
              linarith
          have heq : a * (-Real.log ‖c‖ - x.re) + b * (-Real.log ‖c‖ - y.re) =
              -Real.log ‖c‖ - (a * x.re + b * y.re) := by linear_combination -Real.log ‖c‖ * hab
          linarith
        have hH_ball : ∀ t ∈ H, c * Complex.exp t ∈ ball (0 : ℂ) 1 := fun t ht ↦ by
          rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_exp]
          have hlt : Real.exp t.re < Real.exp (-Real.log ‖c‖) := Real.exp_lt_exp.mpr ht.2
          rw [Real.exp_neg, Real.exp_log hcpos] at hlt
          calc ‖c‖ * Real.exp t.re < ‖c‖ * ‖c‖⁻¹ := mul_lt_mul_of_pos_left hlt hcpos
            _ = 1 := mul_inv_cancel₀ hcpos.ne'
        have huH : u ∈ H := by
          refine ⟨huB, ?_⟩
          rw [norm_mul, Complex.norm_exp] at hcu
          have hlt : Real.exp u.re < ‖c‖⁻¹ := by
            rw [← one_div, lt_div_iff₀ hcpos]; linarith
          rw [← Real.exp_log hcpos, ← Real.exp_neg] at hlt
          exact Real.exp_lt_exp.mp hlt
        have heq_H : EqOn (fun t ↦ D.φ p (c * Complex.exp t)) (fun t ↦ (v t : OnePoint ℂ)) H := by
          refine mdifferentiableOn_eqOn_of_eventuallyEq hHo hHcvx.isPreconnected
            (fun t ht ↦ ((D.mdiffAt_φ p (hH_ball t ht)).comp t
              ((differentiableAt_const c |>.mul differentiableAt_id.cexp).mdifferentiableAt))
              |>.mdifferentiableWithinAt)
            (fun t ht ↦ ((OnePoint.contMDiff_coe (𝕜 := ℂ) (v t)).mdifferentiableAt (by simp)).comp t
              (hv_diff.differentiableAt (isOpen_ball.mem_nhds ht.1)).mdifferentiableAt
              |>.mdifferentiableWithinAt) huH ?_
          filter_upwards [hCo.mem_nhds huC] with t ht
          have hgt : D.ψ p (v t : OnePoint ℂ) = c * Complex.exp t := hplus' t ht
          rw [← hgt, D.rightInvOn p (hCsub ht).2]
        have h0notH : (0 : ℂ) ∉ H := fun h0H ↦ by
          have h0eq : D.φ p (c * Complex.exp 0) = (v 0 : OnePoint ℂ) := heq_H h0H
          have hmem : (v 0 : OnePoint ℂ) ∈ D.U p := by
            rw [← h0eq]; exact D.mapsTo_φ p (hH_ball 0 h0H)
          rw [hv0] at hmem
          exact hU p hmem
        have hc_ge : 1 ≤ ‖c‖ := by
          by_contra hlt
          push Not at hlt
          have hlog : Real.log ‖c‖ < 0 := Real.log_neg hcpos hlt
          exact h0notH ⟨mem_ball_self hδ, by simp; linarith⟩
        have hlog_nn : 0 ≤ Real.log ‖c‖ := Real.log_nonneg hc_ge
        have hu_lt : u.re < -Real.log ‖c‖ := huH.2
        refine ⟨c, hc0, hc_ge, Or.inr ⟨fun t htB htlt ↦ ?_, by linarith, hu_lt⟩⟩
        have htH : t ∈ H := ⟨htB, htlt.2⟩
        have hφt : D.φ p (c * Complex.exp t) = (v t : OnePoint ℂ) := heq_H htH
        refine ⟨by rw [← hφt]; exact D.mapsTo_φ p (hH_ball t htH), ?_⟩
        rw [← hφt, D.leftInvOn p (hH_ball t htH)]
      · -- Case `g t = c * exp (-t)` on `C`.
        have hminus' : ∀ t ∈ C, g t = c * Complex.exp (-t) := fun t ht ↦ hminus t ht
        have hcu : ‖c * Complex.exp (-u)‖ < 1 := by
          rw [← hminus' u huC]
          simpa [Metric.mem_ball, dist_zero_right] using D.mapsTo_ψ p huU
        have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
        let H : Set ℂ := B ∩ {t : ℂ | Real.log ‖c‖ < t.re}
        have hHo : IsOpen H :=
          isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
        have hHcvx : Convex ℝ H := (convex_ball 0 δ).inter <| by
          intro x hx y hy a b ha hb hab
          change Real.log ‖c‖ < (a • x + b • y).re
          change Real.log ‖c‖ < x.re at hx
          change Real.log ‖c‖ < y.re at hy
          simp only [Complex.add_re, Complex.real_smul, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          have hpos : 0 < a * (x.re - Real.log ‖c‖) + b * (y.re - Real.log ‖c‖) := by
            rcases eq_or_lt_of_le ha with rfl | ha'
            · have hb1 : b = 1 := by linarith
              rw [hb1]; linarith
            · have : 0 < a * (x.re - Real.log ‖c‖) := mul_pos ha' (by linarith)
              have : 0 ≤ b * (y.re - Real.log ‖c‖) := mul_nonneg hb (by linarith)
              linarith
          have heq : a * (x.re - Real.log ‖c‖) + b * (y.re - Real.log ‖c‖) =
              (a * x.re + b * y.re) - Real.log ‖c‖ := by linear_combination -Real.log ‖c‖ * hab
          linarith
        have hH_ball : ∀ t ∈ H, c * Complex.exp (-t) ∈ ball (0 : ℂ) 1 := fun t ht ↦ by
          rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_exp, Complex.neg_re]
          have hlt : Real.exp (-t.re) < Real.exp (-Real.log ‖c‖) :=
            Real.exp_lt_exp.mpr (neg_lt_neg ht.2)
          rw [Real.exp_neg (Real.log ‖c‖), Real.exp_log hcpos] at hlt
          calc ‖c‖ * Real.exp (-t.re) < ‖c‖ * ‖c‖⁻¹ := mul_lt_mul_of_pos_left hlt hcpos
            _ = 1 := mul_inv_cancel₀ hcpos.ne'
        have huH : u ∈ H := by
          refine ⟨huB, ?_⟩
          rw [norm_mul, Complex.norm_exp, Complex.neg_re] at hcu
          have hlt : Real.exp (-u.re) < ‖c‖⁻¹ := by
            rw [← one_div, lt_div_iff₀ hcpos]; linarith
          rw [← Real.exp_log hcpos, ← Real.exp_neg] at hlt
          have hre := Real.exp_lt_exp.mp hlt
          change Real.log ‖c‖ < u.re
          linarith
        have heq_H :
            EqOn (fun t ↦ D.φ p (c * Complex.exp (-t))) (fun t ↦ (v t : OnePoint ℂ)) H := by
          refine mdifferentiableOn_eqOn_of_eventuallyEq hHo hHcvx.isPreconnected
            (fun t ht ↦ ((D.mdiffAt_φ p (hH_ball t ht)).comp t
              ((differentiableAt_const c |>.mul differentiableAt_id.neg.cexp).mdifferentiableAt))
              |>.mdifferentiableWithinAt)
            (fun t ht ↦ ((OnePoint.contMDiff_coe (𝕜 := ℂ) (v t)).mdifferentiableAt (by simp)).comp t
              (hv_diff.differentiableAt (isOpen_ball.mem_nhds ht.1)).mdifferentiableAt
              |>.mdifferentiableWithinAt) huH ?_
          filter_upwards [hCo.mem_nhds huC] with t ht
          have hgt : D.ψ p (v t : OnePoint ℂ) = c * Complex.exp (-t) := hminus' t ht
          rw [← hgt, D.rightInvOn p (hCsub ht).2]
        have h0notH : (0 : ℂ) ∉ H := fun h0H ↦ by
          have h0eq : D.φ p (c * Complex.exp (-0)) = (v 0 : OnePoint ℂ) := heq_H h0H
          have hmem : (v 0 : OnePoint ℂ) ∈ D.U p := by
            rw [← h0eq]; exact D.mapsTo_φ p (hH_ball 0 h0H)
          rw [hv0] at hmem
          exact hU p hmem
        have hc_ge : 1 ≤ ‖c‖ := by
          by_contra hlt
          push Not at hlt
          have hlog : Real.log ‖c‖ < 0 := Real.log_neg hcpos hlt
          exact h0notH ⟨mem_ball_self hδ, by simp; linarith⟩
        have hlog_nn : 0 ≤ Real.log ‖c‖ := Real.log_nonneg hc_ge
        have hu_gt : Real.log ‖c‖ < u.re := huH.2
        refine ⟨c, hc0, hc_ge, Or.inl ⟨fun t htB htgt ↦ ?_, by linarith, hu_gt⟩⟩
        have htH : t ∈ H := ⟨htB, htgt.2⟩
        have hφt : D.φ p (c * Complex.exp (-t)) = (v t : OnePoint ℂ) := heq_H htH
        refine ⟨by rw [← hφt]; exact D.mapsTo_φ p (hH_ball t htH), ?_⟩
        rw [← hφt, D.leftInvOn p (hH_ball t htH)]
    -- Step 1: No point on the imaginary axis `{t ∈ B | t.re = 0}` belongs to any ring domain.
    have himag_notMem : ∀ t ∈ B, t.re = 0 → ∀ p : P, (v t : OnePoint ℂ) ∉ D.U p := by
      intro t htB hre p hp
      obtain ⟨_, _, _, ⟨_, hgt, _⟩ | ⟨_, hlt, _⟩⟩ := hhalf p t htB hp
      · linarith
      · linarith
    -- Step 2: Density in the right half-disk forces `‖cPos‖ = 1` on `{t ∈ B | 0 < t.re}`.
    have hright : ∃ pPos : P, ∀ t ∈ B, 0 < t.re →
        (v t : OnePoint ℂ) ∈ D.U pPos ∧ ‖D.ψ pPos (v t : OnePoint ℂ)‖ = Real.exp (-t.re) := by
      have hprobe : ∀ r : ℝ, 0 < r → r ≤ δ / 2 →
          ∃ (p : P) (c : ℂ), c ≠ 0 ∧ 1 ≤ ‖c‖ ∧ Real.log ‖c‖ < r ∧
            ∀ t ∈ B, 0 < t.re ∧ Real.log ‖c‖ < t.re →
              (v t : OnePoint ℂ) ∈ D.U p ∧ D.ψ p (v t : OnePoint ℂ) = c * Complex.exp (-t) := by
        intro r hr hrle
        let Sr : Set ℂ := ball (0 : ℂ) r ∩ {t : ℂ | 0 < t.re}
        have hSro : IsOpen Sr :=
          isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
        have hSrsub : Sr ⊆ B := inter_subset_left.trans (ball_subset_ball (by linarith))
        have hSrne : Sr.Nonempty := ⟨((r / 2 : ℝ) : ℂ), by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]; linarith,
          by change (0 : ℝ) < ((r / 2 : ℝ) : ℂ).re; simp; linarith⟩
        have hVoSr : IsOpen (((↑) : ℂ → OnePoint ℂ) '' (v '' Sr)) :=
          OnePoint.isOpenEmbedding_coe.isOpenMap _ (hopen_v hSro hSrsub)
        obtain ⟨_, ⟨_, ⟨u, huSr, rfl⟩, rfl⟩, huU⟩ := D.dense_iUnion.inter_open_nonempty
          (((↑) : ℂ → OnePoint ℂ) '' (v '' Sr)) hVoSr (hSrne.image v |>.image _)
        obtain ⟨p, hup⟩ := mem_iUnion.mp huU
        obtain ⟨c, hc0, hcge, ⟨hfor, _, hlog_lt⟩ | ⟨_, hlt, _⟩⟩ := hhalf p u (hSrsub huSr) hup
        · have hure_lt : u.re < r := lt_of_le_of_lt (Complex.re_le_norm u)
            (by simpa [Metric.mem_ball, dist_zero_right] using huSr.1)
          exact ⟨p, c, hc0, hcge, lt_trans hlog_lt hure_lt, hfor⟩
        · have hure : 0 < u.re := huSr.2; linarith
      obtain ⟨pPos, cPos, _, hcPosge, hlogPos, hforPos⟩ := hprobe (δ / 2) (by linarith) le_rfl
      let t₀ : ℂ := ((δ / 2 : ℝ) : ℂ)
      have ht₀B : t₀ ∈ B := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]; linarith
      have ht₀re : t₀.re = δ / 2 := by simp [t₀]
      -- Density for every `r ∈ (0, δ / 2]` forces `‖cPos‖ = 1`.
      have hcPos1 : ‖cPos‖ = 1 := by
        by_contra hne1
        have hlog_pos : 0 < Real.log ‖cPos‖ :=
          Real.log_pos (lt_of_le_of_ne hcPosge (Ne.symm hne1))
        let r₁ : ℝ := min (Real.log ‖cPos‖ / 2) (δ / 2)
        have hr₁_pos : 0 < r₁ := lt_min (by linarith) (by linarith)
        obtain ⟨p₁, c₁, _, _, hlog₁, hfor₁⟩ := hprobe r₁ hr₁_pos (min_le_right _ _)
        have h1 := hforPos t₀ ht₀B ⟨by linarith, by linarith⟩
        have h2 := hfor₁ t₀ ht₀B ⟨by linarith,
          lt_of_lt_of_le hlog₁ (by rw [ht₀re]; exact min_le_right _ _)⟩
        have hp₁ : p₁ = pPos := by
          by_contra hne
          exact Set.disjoint_left.mp (D.pairwise_disjoint hne) h2.1 h1.1
        subst hp₁
        have hc₁ : c₁ = cPos := mul_right_cancel₀ (Complex.exp_ne_zero _) (h2.2.symm.trans h1.2)
        rw [hc₁] at hlog₁
        linarith [min_le_left (Real.log ‖cPos‖ / 2) (δ / 2)]
      refine ⟨pPos, fun t htB htre ↦ ?_⟩
      have hres := hforPos t htB ⟨htre, by rw [hcPos1, Real.log_one]; exact htre⟩
      refine ⟨hres.1, ?_⟩
      rw [hres.2, norm_mul, hcPos1, one_mul, Complex.norm_exp, Complex.neg_re]
    -- Step 3: Symmetrically, density on the left half-disk forces `‖cNeg‖ = 1`.
    have hleft : ∃ pNeg : P, ∀ t ∈ B, t.re < 0 →
        (v t : OnePoint ℂ) ∈ D.U pNeg ∧ ‖D.ψ pNeg (v t : OnePoint ℂ)‖ = Real.exp t.re := by
      have hprobe : ∀ r : ℝ, 0 < r → r ≤ δ / 2 →
          ∃ (p : P) (c : ℂ), c ≠ 0 ∧ 1 ≤ ‖c‖ ∧ Real.log ‖c‖ < r ∧
            ∀ t ∈ B, t.re < 0 ∧ t.re < -Real.log ‖c‖ →
              (v t : OnePoint ℂ) ∈ D.U p ∧ D.ψ p (v t : OnePoint ℂ) = c * Complex.exp t := by
        intro r hr hrle
        let Sr : Set ℂ := ball (0 : ℂ) r ∩ {t : ℂ | t.re < 0}
        have hSro : IsOpen Sr :=
          isOpen_ball.inter (isOpen_lt Complex.continuous_re continuous_const)
        have hSrsub : Sr ⊆ B := inter_subset_left.trans (ball_subset_ball (by linarith))
        have hSrne : Sr.Nonempty := ⟨-((r / 2 : ℝ) : ℂ), by
          rw [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]; linarith,
          by change (-((r / 2 : ℝ) : ℂ)).re < 0; simp; linarith⟩
        have hVoSr : IsOpen (((↑) : ℂ → OnePoint ℂ) '' (v '' Sr)) :=
          OnePoint.isOpenEmbedding_coe.isOpenMap _ (hopen_v hSro hSrsub)
        obtain ⟨_, ⟨_, ⟨u, huSr, rfl⟩, rfl⟩, huU⟩ := D.dense_iUnion.inter_open_nonempty
          (((↑) : ℂ → OnePoint ℂ) '' (v '' Sr)) hVoSr (hSrne.image v |>.image _)
        obtain ⟨p, hup⟩ := mem_iUnion.mp huU
        obtain ⟨c, hc0, hcge, ⟨_, hgt, _⟩ | ⟨hfor, _, hlog_lt⟩⟩ := hhalf p u (hSrsub huSr) hup
        · have hure : u.re < 0 := huSr.2; linarith
        · have hure_gt : -r < u.re := by
            have h1 := (Complex.abs_re_le_norm u).trans_lt
              (by simpa [Metric.mem_ball, dist_zero_right] using huSr.1)
            linarith [neg_abs_le u.re]
          exact ⟨p, c, hc0, hcge, by linarith, hfor⟩
      obtain ⟨pNeg, cNeg, _, hcNegge, hlogNeg, hforNeg⟩ := hprobe (δ / 2) (by linarith) le_rfl
      let t₀ : ℂ := -((δ / 2 : ℝ) : ℂ)
      have ht₀B : t₀ ∈ B := by
        rw [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]; linarith
      have ht₀re : t₀.re = -(δ / 2) := by simp [t₀]
      have hcNeg1 : ‖cNeg‖ = 1 := by
        by_contra hne1
        have hlog_pos : 0 < Real.log ‖cNeg‖ :=
          Real.log_pos (lt_of_le_of_ne hcNegge (Ne.symm hne1))
        let r₁ : ℝ := min (Real.log ‖cNeg‖ / 2) (δ / 2)
        have hr₁_pos : 0 < r₁ := lt_min (by linarith) (by linarith)
        obtain ⟨p₁, c₁, _, _, hlog₁, hfor₁⟩ := hprobe r₁ hr₁_pos (min_le_right _ _)
        have h1 := hforNeg t₀ ht₀B ⟨by linarith, by linarith⟩
        have h2 := hfor₁ t₀ ht₀B ⟨by linarith, by
          linarith [min_le_right (Real.log ‖cNeg‖ / 2) (δ / 2)]⟩
        have hp₁ : p₁ = pNeg := by
          by_contra hne
          exact Set.disjoint_left.mp (D.pairwise_disjoint hne) h2.1 h1.1
        subst hp₁
        have hc₁ : c₁ = cNeg := mul_right_cancel₀ (Complex.exp_ne_zero _) (h2.2.symm.trans h1.2)
        rw [hc₁] at hlog₁
        linarith [min_le_left (Real.log ‖cNeg‖ / 2) (δ / 2)]
      refine ⟨pNeg, fun t htB htre ↦ ?_⟩
      have hres := hforNeg t htB ⟨htre, by rw [hcNeg1, Real.log_one, neg_zero]; exact htre⟩
      refine ⟨hres.1, ?_⟩
      rw [hres.2, norm_mul, hcNeg1, one_mul, Complex.norm_exp]
    -- Step 4: Combine all three regions (`t.re > 0`, `t.re < 0`, `t.re = 0`) into `f = exp ∘ w`!
    obtain ⟨pPos, hpPos⟩ := hright
    obtain ⟨pNeg, hpNeg⟩ := hleft
    refine ⟨fun z ↦ Complex.exp (w z), ?_, ?_, ?_⟩
    · exact ((Complex.differentiable_exp.comp_differentiableOn hw_diff₀).analyticOnNhd
        hV₀o z₀ hz₀V₀).contDiffAt
    · have hdw : DifferentiableAt ℂ w z₀ := hw_diff₀.differentiableAt (hV₀o.mem_nhds hz₀V₀)
      have hder : deriv (fun z ↦ Complex.exp (w z)) z₀ = Complex.exp (w z₀) * deriv w z₀ :=
        (Complex.hasDerivAt_exp (w z₀)).comp z₀ hdw.hasDerivAt |>.deriv
      rw [hder]
      exact mul_ne_zero (Complex.exp_ne_zero _) (hw_sq₀ z₀ hz₀V₀).2
    · filter_upwards [hVo.mem_nhds hz₀V] with z hzV
      have hzV₀ : z ∈ V₀ := hzV.1
      have hzwB : w z ∈ B := hzV.2
      have hvw : v (w z) = z := hli₀ hzV₀
      have hdw_at : DifferentiableAt ℂ w z := hw_diff₀.differentiableAt (hV₀o.mem_nhds hzV₀)
      have hder_exp : deriv (fun u ↦ Complex.exp (w u)) z = Complex.exp (w z) * deriv w z :=
        (Complex.hasDerivAt_exp (w z)).comp z hdw_at.hasDerivAt |>.deriv
      have hnorm_dw : ‖deriv w z‖ ^ 2 = 4 * Real.pi ^ 2 * ‖q.coeff affineChart z‖ := by
        have hsq := congrArg norm (hw_sq₀ z hzV₀).1
        rw [norm_pow, norm_mul, norm_neg, norm_mul, Complex.norm_ofNat, norm_pow,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le] at hsq
        exact hsq
      have hRHS : roundSphereDensity (Complex.exp (w z)) *
          ‖deriv (fun u ↦ Complex.exp (w u)) z‖ ^ 2 =
          4 * Real.pi ^ 2 * ‖q.coeff affineChart z‖ *
            (4 * Real.exp (w z).re ^ 2 / (1 + Real.exp (w z).re ^ 2) ^ 2) := by
        rw [hder_exp, roundSphereDensity_def, norm_mul, mul_pow, Complex.norm_exp, hnorm_dw]
        ring
      rw [hRHS]
      rcases lt_trichotomy (w z).re 0 with hlt | heq0 | hgt
      · obtain ⟨hzp, hnormψ⟩ := hpNeg (w z) hzwB hlt
        rw [hvw] at hzp hnormψ
        rw [strebelDensityOf_of_mem D hzp,
          D.roundSphereDensity_pullback_eq pNeg hzp (fun hpeq ↦ hv_notP (w z) hzwB (by
            rw [hvw, hpeq]; exact pNeg.2)), hnormψ]
      · have hnot : ∀ p : P, (z : OnePoint ℂ) ∉ D.U p := fun p ↦ by
          rw [← hvw]; exact himag_notMem (w z) hzwB heq0 p
        rw [strebelDensityOf_of_notMem D hnot, heq0, Real.exp_zero]; ring
      · obtain ⟨hzp, hnormψ⟩ := hpPos (w z) hzwB hgt
        rw [hvw] at hzp hnormψ
        rw [strebelDensityOf_of_mem D hzp,
          D.roundSphereDensity_pullback_eq pPos hzp (fun hpeq ↦ hv_notP (w z) hzwB (by
            rw [hvw, hpeq]; exact pPos.2)), hnormψ]
        have he : Real.exp (-(w z).re) = (Real.exp (w z).re)⁻¹ := Real.exp_neg _
        have hp : Real.exp (w z).re ≠ 0 := (Real.exp_pos _).ne'
        rw [he]; field_simp [hp]; ring

/-- At every finite non-zero of `q`, `strebelDensityOf D` is strictly positive, its logarithm is
`C²`, and it satisfies the constant-curvature `+1` Liouville equation `Δ log ρ = -2 ρ`. -/
theorem strebelDensityOf_pos_smooth_curvature {q : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} (hq : q.IsStrebelOn P (fun _ ↦ 1)) (D : RingAtlas q P)
    {z₀ : ℂ} (hz₀ : (z₀ : OnePoint ℂ) ∉ q.zeroFinset) :
    0 < strebelDensityOf D z₀ ∧
      ContDiffAt ℝ 2 (fun z ↦ Real.log (strebelDensityOf D z)) z₀ ∧
      complexLaplacian (fun z ↦ Real.log (strebelDensityOf D z)) z₀ =
        -2 * strebelDensityOf D z₀ := by
  obtain ⟨f, hf_cd, hdf_ne, hev⟩ :=
    strebelDensityOf_eventuallyEq_roundSphere_pullback hq D hz₀
  have hval : strebelDensityOf D z₀ = roundSphereDensity (f z₀) * ‖deriv f z₀‖ ^ 2 :=
    hev.self_of_nhds
  have hpos : 0 < strebelDensityOf D z₀ := by
    rw [hval]
    exact mul_pos (roundSphereDensity_pos _) (pow_pos (norm_pos_iff.mpr hdf_ne) 2)
  have hlog_rs : ContDiffAt ℝ 2 (fun w ↦ Real.log (roundSphereDensity w)) (f z₀) :=
    contDiff_roundSphereDensity.contDiffAt.log (roundSphereDensity_pos _).ne'
  have hpb := complexLaplacian_log_pullback (Eventually.of_forall roundSphereDensity_pos)
    hlog_rs hf_cd hdf_ne
  have hev_log : (fun z ↦ Real.log (strebelDensityOf D z)) =ᶠ[𝓝 z₀]
      fun z ↦ Real.log (roundSphereDensity (f z) * ‖deriv f z‖ ^ 2) :=
    hev.mono fun _ h ↦ congrArg Real.log h
  refine ⟨hpos, hpb.1.congr_of_eventuallyEq hev_log, ?_⟩
  rw [complexLaplacian_congr hev_log, hpb.2, complexLaplacian_log_roundSphereDensity, hval]
  ring

/-! ### 3. Conical asymptotics, `strebelConeMetric`, and Möbius equivariance -/

/-- Monotonicity of `t ↦ 4 t² / (1 + t²)²` on `[0, 1]`. -/
private lemma four_mul_sq_div_one_add_sq_mono {r t : ℝ} (hr0 : 0 ≤ r) (hrt : r ≤ t) (ht1 : t ≤ 1) :
    4 * r ^ 2 / (1 + r ^ 2) ^ 2 ≤ 4 * t ^ 2 / (1 + t ^ 2) ^ 2 := by
  have h1 : 0 < (1 + r ^ 2) ^ 2 := by positivity
  have h2 : 0 < (1 + t ^ 2) ^ 2 := by positivity
  rw [div_le_div_iff₀ h1 h2]
  have hdiff : 4 * t ^ 2 * (1 + r ^ 2) ^ 2 - 4 * r ^ 2 * (1 + t ^ 2) ^ 2 =
      4 * (t - r) * (t + r) * (1 - r * t) * (1 + r * t) := by ring
  have hrt1 : r * t ≤ 1 := by nlinarith
  have hnn : 0 ≤ 4 * (t - r) * (t + r) * (1 - r * t) * (1 + r * t) := by
    have : 0 ≤ t - r := by linarith
    have : 0 ≤ t + r := by linarith
    have : 0 ≤ 1 - r * t := by linarith
    have : 0 ≤ 1 + r * t := by nlinarith
    positivity
  linarith

/-- Near any simple zero `z₀` of `q`, the ratio `strebelDensityOf D z / (4π² ‖q_aff z‖)` tends
to `1`. -/
lemma tendsto_strebelDensityOf_div_four_pi_sq_at_zero {q : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} (hq : q.IsStrebelOn P (fun _ ↦ 1)) (D : RingAtlas q P)
    {z₀ : ℂ} (hz₀ : (0 : WithTop ℤ) < q.order (z₀ : OnePoint ℂ)) :
    Tendsto (fun z : ℂ ↦ strebelDensityOf D z / (4 * Real.pi ^ 2 * ‖q.coeff affineChart z‖))
      (𝓝[≠] z₀) (𝓝 1) := by
  have hzP : (z₀ : OnePoint ℂ) ∉ P := fun hp ↦
    D.notMem_U_of_order_pos hq hz₀ ⟨_, hp⟩ (D.isOpen_mem ⟨_, hp⟩).2
  have han : AnalyticAt ℂ (q.coeff affineChart) z₀ := by
    simpa [QuadraticDifferential.holomorphicAt_def, OnePoint.chartAt_coe, OnePoint.affineChart_coe]
      using hq.holomorphicAt_of_notMem hzP
  have hq_ne_ev : ∀ᶠ z : ℂ in 𝓝[≠] z₀, q.coeff affineChart z ≠ 0 := by
    have hnt : _root_.meromorphicOrderAt (q.coeff affineChart) z₀ ≠ ⊤ := by
      simpa [QuadraticDifferential.order_def, OnePoint.chartAt_coe, OnePoint.affineChart_coe]
        using hq.order_ne_top (z₀ : OnePoint ℂ)
    exact (meromorphicOrderAt_ne_top_iff_eventually_ne_zero han.meromorphicAt).mp hnt
  have hnotP_ev : ∀ᶠ z : ℂ in 𝓝[≠] z₀, (z : OnePoint ℂ) ∉ P :=
    nhdsWithin_le_nhds ((P.finite_toSet.isClosed.isOpen_compl.preimage
      OnePoint.continuous_coe).mem_nhds hzP)
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- Choose `r ∈ (0, 1)` such that `4 r² / (1 + r²)² > 1 - ε`.
  have hlim_r : Tendsto (fun r : ℝ ↦ 4 * r ^ 2 / (1 + r ^ 2) ^ 2) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    have hcont : ContinuousAt (fun r : ℝ ↦ 4 * r ^ 2 / (1 + r ^ 2) ^ 2) 1 := by
      have : (1 + (1 : ℝ) ^ 2) ^ 2 ≠ 0 := by norm_num
      fun_prop (disch := assumption)
    convert hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ))) using 2
    norm_num
  have hmem_I : Ioo (0 : ℝ) 1 ∩ {r : ℝ | 1 - ε < 4 * r ^ 2 / (1 + r ^ 2) ^ 2} ∈ 𝓝[<] (1 : ℝ) :=
    Filter.inter_mem (Ioo_mem_nhdsLT zero_lt_one)
      (hlim_r.eventually (Ioi_mem_nhds (by linarith)))
  obtain ⟨r, ⟨hr0, hr1⟩, hr_eps⟩ := Filter.nonempty_of_mem hmem_I
  have hr_eps' : 1 - ε < 4 * r ^ 2 / (1 + r ^ 2) ^ 2 := hr_eps
  -- The compact union `K = ⋃ p : P, D.φ p '' closedBall 0 r` avoids `z₀`.
  let K : Set (OnePoint ℂ) := ⋃ p : P, D.φ p '' closedBall (0 : ℂ) r
  have hK_compact : IsCompact K := isCompact_iUnion fun p ↦
    (isCompact_closedBall (0 : ℂ) r).image_of_continuousOn
      ((D.continuousOn_φ p).mono (closedBall_subset_ball hr1))
  have hz₀K : (z₀ : OnePoint ℂ) ∉ K := by
    intro hmem
    obtain ⟨p, w, hw, hφ⟩ := mem_iUnion.mp hmem
    exact D.notMem_U_of_order_pos hq hz₀ p (hφ ▸ D.mapsTo_φ p (closedBall_subset_ball hr1 hw))
  have hK_ev : ∀ᶠ z : ℂ in 𝓝[≠] z₀, (z : OnePoint ℂ) ∉ K :=
    nhdsWithin_le_nhds ((hK_compact.isClosed.isOpen_compl.preimage
      OnePoint.continuous_coe).mem_nhds hz₀K)
  filter_upwards [hq_ne_ev, hnotP_ev, hK_ev] with z hqne hzP' hzK
  have hden_pos : 0 < 4 * Real.pi ^ 2 * ‖q.coeff affineChart z‖ :=
    mul_pos (by positivity) (norm_pos_iff.mpr hqne)
  have hle1 : strebelDensityOf D z / (4 * Real.pi ^ 2 * ‖q.coeff affineChart z‖) ≤ 1 :=
    (div_le_one hden_pos).mpr (strebelDensityOf_le_four_pi_sq D hzP')
  have hge_r : 4 * r ^ 2 / (1 + r ^ 2) ^ 2 ≤
      strebelDensityOf D z / (4 * Real.pi ^ 2 * ‖q.coeff affineChart z‖) := by
    by_cases hU : ∃ p : P, (z : OnePoint ℂ) ∈ D.U p
    · obtain ⟨p, hzp⟩ := hU
      rw [strebelDensityOf_of_mem D hzp,
        D.roundSphereDensity_pullback_eq p hzp (fun hpeq ↦ hzP' (hpeq ▸ p.2)),
        mul_div_cancel_left₀ _ hden_pos.ne']
      have hlt1 : ‖D.ψ p (z : OnePoint ℂ)‖ < 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using D.mapsTo_ψ p hzp
      have hgt_r : r < ‖D.ψ p (z : OnePoint ℂ)‖ := by
        by_contra hle
        push Not at hle
        exact hzK (mem_iUnion.mpr ⟨p, D.ψ p (z : OnePoint ℂ),
          by simpa [Metric.mem_closedBall, dist_zero_right] using hle, D.rightInvOn p hzp⟩)
      exact four_mul_sq_div_one_add_sq_mono hr0.le hgt_r.le hlt1.le
    · push Not at hU
      rw [strebelDensityOf_of_notMem D hU, div_self hden_pos.ne']
      exact RingAtlas.four_mul_sq_div_one_add_sq_le_one r
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Conical asymptotic of `strebelDensityOf D` at every finite point `z₀ : ℂ` for a unit-residue
four-simple-zero Strebel differential. -/
theorem strebelDensityOf_asymptotic_coe {q : QuadraticDifferential (OnePoint ℂ)}
    (hq : IsUnitFourSimpleZeroStrebel q) {P : Finset (OnePoint ℂ)}
    (hst : q.IsStrebelOn P (fun _ ↦ 1)) (D : RingAtlas q P) (z₀ : ℂ) :
    ∃ c > 0, Tendsto
      (fun z : ℂ ↦ ‖z - z₀‖ ^ (-(2 * strebelConeDivisorOf q (z₀ : OnePoint ℂ))) *
        strebelDensityOf D z) (𝓝[≠] z₀) (𝓝 c) := by
  have hdiv : strebelConeDivisorOf q = fourThreePiDivisor q.zeroFinset :=
    strebelConeDivisorOf_eq_fourThreePiDivisor hq
  by_cases hz : (z₀ : OnePoint ℂ) ∈ q.zeroFinset
  · have hβ : strebelConeDivisorOf q (z₀ : OnePoint ℂ) = 1 / 2 := by
      rw [hdiv]; exact fourThreePiDivisor_apply_of_mem hz
    have hord_pos : (0 : WithTop ℤ) < q.order (z₀ : OnePoint ℂ) :=
      (QuadraticDifferential.mem_zeroFinset_iff hst.meromorphicAt hst.order_ne_top).mp hz
    have hord1 : q.order (z₀ : OnePoint ℂ) = (1 : ℤ) := hq.order_eq_one hord_pos
    have hzP : (z₀ : OnePoint ℂ) ∉ P := fun hp ↦
      D.notMem_U_of_order_pos hst hord_pos ⟨_, hp⟩ (D.isOpen_mem ⟨_, hp⟩).2
    have hmero : _root_.MeromorphicAt (q.coeff affineChart) z₀ := by
      have han : AnalyticAt ℂ (q.coeff affineChart) z₀ := by
        simpa [QuadraticDifferential.holomorphicAt_def, OnePoint.chartAt_coe,
          OnePoint.affineChart_coe] using hst.holomorphicAt_of_notMem hzP
      exact han.meromorphicAt
    have hmord1 : _root_.meromorphicOrderAt (q.coeff affineChart) z₀ = (1 : ℤ) := by
      simpa [QuadraticDifferential.order_def, OnePoint.chartAt_coe, OnePoint.affineChart_coe]
        using hord1
    obtain ⟨g, hgan, hgne, hev_g⟩ := (meromorphicOrderAt_eq_int_iff hmero).mp hmord1
    have hq_lim : Tendsto
        (fun z : ℂ ↦ ‖z - z₀‖ ^ (-1 : ℝ) * (4 * Real.pi ^ 2 * ‖q.coeff affineChart z‖))
        (𝓝[≠] z₀) (𝓝 (4 * Real.pi ^ 2 * ‖g z₀‖)) := by
      have hlim_g : Tendsto (fun z : ℂ ↦ 4 * Real.pi ^ 2 * ‖g z‖) (𝓝[≠] z₀)
          (𝓝 (4 * Real.pi ^ 2 * ‖g z₀‖)) :=
        ((continuous_const.mul continuous_norm).continuousAt.comp
          hgan.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
      refine hlim_g.congr' ?_
      filter_upwards [hev_g, self_mem_nhdsWithin] with z hzg hz0
      have hne0 : ‖z - z₀‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz0)
      rw [hzg, zpow_one, smul_eq_mul, norm_mul, Real.rpow_neg_one]
      field_simp [hne0]
    have hratio := tendsto_strebelDensityOf_div_four_pi_sq_at_zero hst D hord_pos
    have hq_ne_ev : ∀ᶠ z : ℂ in 𝓝[≠] z₀, q.coeff affineChart z ≠ 0 :=
      (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hmero).mp (by rw [hmord1]; simp)
    refine ⟨4 * Real.pi ^ 2 * ‖g z₀‖, mul_pos (by positivity) (norm_pos_iff.mpr hgne), ?_⟩
    have hprod := hq_lim.mul hratio
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [hq_ne_ev] with z hqne
    have hden_ne : (4 * Real.pi ^ 2 * ‖q.coeff affineChart z‖) ≠ 0 :=
      (mul_pos (by positivity) (norm_pos_iff.mpr hqne)).ne'
    rw [hβ, show -(2 * (1 / 2 : ℝ)) = (-1 : ℝ) by norm_num, mul_assoc,
      mul_div_cancel₀ _ hden_ne]
  · have hβ : strebelConeDivisorOf q (z₀ : OnePoint ℂ) = 0 := by
      rw [hdiv]; exact fourThreePiDivisor_apply_of_notMem hz
    obtain ⟨hpos, hcd, _⟩ := strebelDensityOf_pos_smooth_curvature hst D hz
    have hcont : ContinuousAt (strebelDensityOf D) z₀ := by
      have hev_pos : ∀ᶠ z : ℂ in 𝓝 z₀, 0 < strebelDensityOf D z := by
        have hopen : IsOpen {z : ℂ | (z : OnePoint ℂ) ∉ q.zeroFinset} :=
          q.zeroFinset.finite_toSet.isClosed.isOpen_compl.preimage OnePoint.continuous_coe
        filter_upwards [hopen.mem_nhds hz] with z hzz
        exact (strebelDensityOf_pos_smooth_curvature hst D hzz).1
      exact (Real.continuous_exp.continuousAt.comp hcd.continuousAt).congr
        (hev_pos.mono fun _ h ↦ Real.exp_log h)
    refine ⟨strebelDensityOf D z₀, hpos, ?_⟩
    refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards with z
    rw [hβ, mul_zero, neg_zero, Real.rpow_zero, one_mul]

/-- The canonical constant-curvature `+1` `(3π, 3π, 3π, 3π)` cone spherical metric associated to a
unit-residue four-simple-zero Jenkins--Strebel quadratic differential on `OnePoint ℂ`. -/
def strebelConeMetric
    (q : {q : QuadraticDifferential (OnePoint ℂ) // IsUnitFourSimpleZeroStrebel q}) :
    FourThreePiConeMetric := by
  have hq := q.2
  let P := Classical.choose hq
  have hPspec := Classical.choose_spec hq
  have hst : q.1.IsStrebelOn P (fun _ ↦ 1) := hPspec.2.1
  have hZcard : {z : OnePoint ℂ | (0 : WithTop ℤ) < q.1.order z}.ncard = 4 := hPspec.2.2
  let D : RingAtlas q.1 P := RingAtlas.ofIsStrebelOn hst
  have hdiv : strebelConeDivisorOf q.1 = fourThreePiDivisor q.1.zeroFinset :=
    strebelConeDivisorOf_eq_fourThreePiDivisor hq
  have hsupp : (strebelConeDivisorOf q.1).support = q.1.zeroFinset := by
    rw [hdiv, support_fourThreePiDivisor]
  have hZfin : q.1.zeroFinset.card = 4 := by
    have hZset : (q.1.zeroFinset : Set (OnePoint ℂ)) =
        {x : OnePoint ℂ | (0 : WithTop ℤ) < q.1.order x} := by
      ext x; simp [QuadraticDifferential.mem_zeroFinset_iff hst.meromorphicAt hst.order_ne_top]
    rw [← ncard_coe_finset, hZset]; exact hZcard
  -- Pull back along `invGL` (`w ↦ w⁻¹`) to obtain both axioms at `∞` for free.
  let q_inv := q.1.pullback (mobiusDiffeomorph invGL)
  have hq_inv : IsUnitFourSimpleZeroStrebel q_inv := hq.pullback_mobiusDiffeomorph invGL
  have hst_inv : q_inv.IsStrebelOn (P.map (mobiusDiffeomorph invGL).symm.toEquiv.toEmbedding)
      (fun _ ↦ 1) := hst.pullback_diffeomorph (mobiusDiffeomorph invGL)
  let D_inv := D.pullbackMobius invGL
  have hinv_eq : ∀ w : ℂ, w ≠ 0 →
      ‖w‖ ^ (-4 : ℝ) * strebelDensityOf D w⁻¹ = strebelDensityOf D_inv w := fun w hw0 ↦ by
    have hd : invGL 1 0 * w + invGL 1 1 ≠ 0 := by simpa [invGL, mat2'] using hw0
    have hpb := strebelDensityOf_pullbackMobius D invGL hd
    have heval : (invGL 0 0 * w + invGL 0 1) / (invGL 1 0 * w + invGL 1 1) = w⁻¹ := by
      simp [invGL, mat2', one_div]
    have hderiv :
        (invGL : Matrix (Fin 2) (Fin 2) ℂ).det / (invGL 1 0 * w + invGL 1 1) ^ 2 = -(w ^ 2)⁻¹ := by
      simp [invGL, mat2', Matrix.det_fin_two, neg_div, one_div]
    rw [hpb, heval, hderiv, norm_neg, norm_inv, norm_pow, inv_pow,
      show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (norm_nonneg w),
      Real.rpow_natCast]
    ring
  have hinv_zero : ((0 : ℂ) : OnePoint ℂ) ∈ q_inv.zeroFinset ↔
      (∞ : OnePoint ℂ) ∈ q.1.zeroFinset := by
    rw [QuadraticDifferential.mem_zeroFinset_iff hst_inv.meromorphicAt hst_inv.order_ne_top,
      QuadraticDifferential.mem_zeroFinset_iff hst.meromorphicAt hst.order_ne_top,
      QuadraticDifferential.order_pullback (hst.meromorphicAt _)
        (Eventually.of_forall fun u ↦
          (mobiusDiffeomorph invGL).contMDiff.mdifferentiable (by simp) u)
        (QuadraticDifferential.not_eventuallyConst_diffeomorph _ _),
      QuadraticDifferential.localMultiplicity_diffeomorph]
    have hsm0 : mobiusDiffeomorph invGL ((0 : ℂ) : OnePoint ℂ) = ∞ := by
      rw [mobiusDiffeomorph_apply, OnePoint.smul_some_eq_infty_iff]
      simp [invGL, mat2']
    simp [hsm0]
  have hdiv_inv0 : strebelConeDivisorOf q_inv ((0 : ℂ) : OnePoint ℂ) =
      strebelConeDivisorOf q.1 ∞ := by
    rw [strebelConeDivisorOf_eq_fourThreePiDivisor hq_inv, hdiv]
    by_cases hinf : (∞ : OnePoint ℂ) ∈ q.1.zeroFinset
    · rw [fourThreePiDivisor_apply_of_mem (hinv_zero.mpr hinf),
        fourThreePiDivisor_apply_of_mem hinf]
    · rw [fourThreePiDivisor_apply_of_notMem (mt hinv_zero.mp hinf),
        fourThreePiDivisor_apply_of_notMem hinf]
  refine ⟨{
    density := strebelDensityOf D
    divisor := strebelConeDivisorOf q.1
    gt_neg_one := fun x ↦ by
      rw [hdiv]
      by_cases hx : x ∈ q.1.zeroFinset
      · rw [fourThreePiDivisor_apply_of_mem hx]; norm_num
      · rw [fourThreePiDivisor_apply_of_notMem hx]; norm_num
    density_eq_zero := fun z hz ↦ by
      rw [hsupp] at hz
      exact strebelDensityOf_eq_zero_of_order_pos hst D
        ((QuadraticDifferential.mem_zeroFinset_iff hst.meromorphicAt hst.order_ne_top).mp hz)
    density_pos := fun z hz ↦
      (strebelDensityOf_pos_smooth_curvature hst D (by rwa [← hsupp])).1
    smooth_log_density := fun z hz ↦
      (strebelDensityOf_pos_smooth_curvature hst D (by rwa [← hsupp])).2.1
    curvature_one := fun z hz ↦
      (strebelDensityOf_pos_smooth_curvature hst D (by rwa [← hsupp])).2.2
    asymptotic_coe := fun z₀ ↦ strebelDensityOf_asymptotic_coe hq hst D z₀
    asymptotic_infty := by
      obtain ⟨c, hc, ht⟩ := strebelDensityOf_asymptotic_coe hq_inv hst_inv D_inv 0
      refine ⟨c, hc, ht.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with w hw0
      rw [sub_zero, hdiv_inv0, ← hinv_eq w hw0, ← mul_assoc,
        ← Real.rpow_add (norm_pos_iff.mpr hw0)]
      ring_nf
    smooth_log_invDensity_zero := fun hinf ↦ by
      have h0not : ((0 : ℂ) : OnePoint ℂ) ∉ q_inv.zeroFinset := by
        rw [hinv_zero]; rwa [← hsupp]
      obtain ⟨hpos0, hcd0, _⟩ := strebelDensityOf_pos_smooth_curvature hst_inv D_inv h0not
      refine ⟨strebelDensityOf D_inv, hcd0, hpos0, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with w hw0
      exact (hinv_eq w hw0).symm
  }, ⟨q.1.zeroFinset, hZfin, hdiv⟩⟩

/-- The conical divisor of `strebelConeMetric q` is literally `strebelConeDivisorOf q.1`. -/
@[simp] theorem strebelConeMetric_divisor
    (q : {q : QuadraticDifferential (OnePoint ℂ) // IsUnitFourSimpleZeroStrebel q}) :
    (strebelConeMetric q).1.divisor = strebelConeDivisorOf q.1 := by rfl

/-- The density of `strebelConeMetric q` equals `strebelDensityOf D` for any ring-domain atlas `D`
of `q.1` on its pole finset `P`. -/
theorem strebelConeMetric_density_eq
    (q : {q : QuadraticDifferential (OnePoint ℂ) // IsUnitFourSimpleZeroStrebel q})
    {P : Finset (OnePoint ℂ)} (hst : q.1.IsStrebelOn P (fun _ ↦ 1)) (D : RingAtlas q.1 P) :
    (strebelConeMetric q).1.density = strebelDensityOf D := by
  have hPeq : P = Classical.choose q.2 := by
    rw [← hst.poleFinset_eq, (Classical.choose_spec q.2).2.1.poleFinset_eq]
  have hP3 : 3 ≤ (Classical.choose q.2).card := by linarith [(Classical.choose_spec q.2).1]
  subst hPeq
  exact strebelDensityOf_eq_of_ringAtlas hP3 _ D

/-- Strict `GL (Fin 2) ℂ` Möbius equivariance of `strebelConeMetric`. -/
theorem strebelConeMetric_pullback
    (q : {q : QuadraticDifferential (OnePoint ℂ) // IsUnitFourSimpleZeroStrebel q})
    (A : GL (Fin 2) ℂ) :
    strebelConeMetric ⟨q.1.pullback (mobiusDiffeomorph A), q.2.pullback_mobiusDiffeomorph A⟩ =
      (strebelConeMetric q).pullback A := by
  apply Subtype.ext
  have hPspec := Classical.choose_spec q.2
  let P := Classical.choose q.2
  have hst : q.1.IsStrebelOn P (fun _ ↦ 1) := hPspec.2.1
  let D : RingAtlas q.1 P := RingAtlas.ofIsStrebelOn hst
  have hst' : (q.1.pullback (mobiusDiffeomorph A)).IsStrebelOn
      (P.map (mobiusDiffeomorph A).symm.toEquiv.toEmbedding) (fun _ ↦ 1) :=
    hst.pullback_diffeomorph (mobiusDiffeomorph A)
  have hdiv_eq :
      (strebelConeMetric ⟨q.1.pullback (mobiusDiffeomorph A),
        q.2.pullback_mobiusDiffeomorph A⟩).1.divisor =
      ((strebelConeMetric q).pullback A).1.divisor := by
    ext x
    rw [strebelConeMetric_divisor, FourThreePiConeMetric.val_pullback,
      ConeSphericalMetric.divisor_pullback_apply, strebelConeMetric_divisor,
      strebelConeDivisorOf_eq_fourThreePiDivisor (q.2.pullback_mobiusDiffeomorph A),
      strebelConeDivisorOf_eq_fourThreePiDivisor q.2]
    have hiff : x ∈ (q.1.pullback (mobiusDiffeomorph A)).zeroFinset ↔
        A • x ∈ q.1.zeroFinset := by
      rw [QuadraticDifferential.mem_zeroFinset_iff hst'.meromorphicAt hst'.order_ne_top,
        QuadraticDifferential.mem_zeroFinset_iff hst.meromorphicAt hst.order_ne_top,
        QuadraticDifferential.order_pullback (hst.meromorphicAt _)
          (Eventually.of_forall fun u ↦
            (mobiusDiffeomorph A).contMDiff.mdifferentiable (by simp) u)
          (QuadraticDifferential.not_eventuallyConst_diffeomorph _ _),
        QuadraticDifferential.localMultiplicity_diffeomorph]
      simp [mobiusDiffeomorph_apply]
    by_cases hx : A • x ∈ q.1.zeroFinset
    · rw [fourThreePiDivisor_apply_of_mem (hiff.mpr hx), fourThreePiDivisor_apply_of_mem hx]
    · rw [fourThreePiDivisor_apply_of_notMem (mt hiff.mp hx),
        fourThreePiDivisor_apply_of_notMem hx]
  refine ConeSphericalMetric.ext (funext fun z ↦ ?_) hdiv_eq
  set gL := (strebelConeMetric ⟨q.1.pullback (mobiusDiffeomorph A),
    q.2.pullback_mobiusDiffeomorph A⟩).1
  set gR := ((strebelConeMetric q).pullback A).1
  by_cases hz : (z : OnePoint ℂ) ∈ gL.divisor.support
  · rw [gL.density_eq_zero z hz, gR.density_eq_zero z (hdiv_eq ▸ hz)]
  · have hzR : (z : OnePoint ℂ) ∉ gR.divisor.support := fun h ↦ hz (hdiv_eq.symm ▸ h)
    have hcontL : ContinuousAt gL.density z := by
      have hev : ∀ᶠ w in 𝓝 z, 0 < gL.density w :=
        Filter.Eventually.mono
          ((gL.divisor.support.finite_toSet.isClosed.isOpen_compl.preimage
            OnePoint.continuous_coe).mem_nhds hz) fun w hw ↦ gL.density_pos w hw
      exact (Real.continuous_exp.continuousAt.comp (gL.smooth_log_density z hz).continuousAt).congr
        (hev.mono fun _ h ↦ Real.exp_log h)
    have hcontR : ContinuousAt gR.density z := by
      have hev : ∀ᶠ w in 𝓝 z, 0 < gR.density w :=
        Filter.Eventually.mono
          ((gR.divisor.support.finite_toSet.isClosed.isOpen_compl.preimage
            OnePoint.continuous_coe).mem_nhds hzR) fun w hw ↦ gR.density_pos w hw
      exact (Real.continuous_exp.continuousAt.comp (gR.smooth_log_density z hzR).continuousAt).congr
        (hev.mono fun _ h ↦ Real.exp_log h)
    refine tendsto_nhds_unique
      (hcontL.tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ)))
      ((hcontR.tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ))).congr' ?_)
    have hden_ev : ∀ᶠ w : ℂ in 𝓝[≠] z, A 1 0 * w + A 1 1 ≠ 0 := by
      by_cases hA10 : A 1 0 = 0
      · have hA11 : A 1 1 ≠ 0 := fun h0 ↦ A.det_ne_zero (by simp [Matrix.det_fin_two, hA10, h0])
        exact Eventually.of_forall fun _ ↦ by simpa [hA10] using hA11
      · refine eventually_nhdsWithin_avoid_finite (Set.finite_singleton (-(A 1 1) / A 1 0)) z
          |>.mono fun w hw h0 ↦ hw ?_
        rw [mem_singleton_iff, eq_div_iff hA10]
        linear_combination h0
    have hns_ev : ∀ᶠ w : ℂ in 𝓝[≠] z,
        A • (w : OnePoint ℂ) ∉ (strebelConeMetric q).1.divisor.support := by
      have hnsz : A • (z : OnePoint ℂ) ∉ (strebelConeMetric q).1.divisor.support := by
        simpa [gR, Finsupp.mem_support_iff] using hzR
      exact nhdsWithin_le_nhds <|
        (((strebelConeMetric q).1.divisor.support.finite_toSet.isClosed.isOpen_compl.preimage
          ((continuous_const_smul A).comp OnePoint.continuous_coe)).mem_nhds hnsz)
    filter_upwards [hden_ev, hns_ev] with w hdw hnsw
    dsimp only [gL, gR]
    rw [FourThreePiConeMetric.val_pullback,
      ConeSphericalMetric.density_pullback_of_den_ne_zero (strebelConeMetric q).1 A hnsw hdw,
      strebelConeMetric_density_eq q hst D,
      strebelConeMetric_density_eq
        ⟨q.1.pullback (mobiusDiffeomorph A), q.2.pullback_mobiusDiffeomorph A⟩
        hst' (D.pullbackMobius A),
      strebelDensityOf_pullbackMobius D A hdw]

end TauCeti.RiemannSurface
