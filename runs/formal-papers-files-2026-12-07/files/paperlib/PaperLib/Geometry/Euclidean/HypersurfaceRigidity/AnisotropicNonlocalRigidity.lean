module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Geometry.HypersurfaceRigidity.AnisotropicWulff
public import PaperLib.Geometry.HypersurfaceRigidity.NonlocalPerimeter

import PaperLib.Geometry.HypersurfaceRigidity.AnisotropicHeintzeKarcher
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Anisotropic Wulff Rigidity and Nonlocal Alexandrov Sphere Rigidity

Unconditional proofs (under standard Lean axioms) of anisotropic Alexandrov Wulff rigidity across
all dimensions `n ≥ 1` (He–Li–Ma–Ge 2009; Bianchini–Ciraolo–Salani 2016) and one-dimensional
nonlocal Alexandrov rigidity without connectedness, together with connectedness and boundedness
sharpness counterexamples, genuine non-Euclidean intended-domain witnesses, and the higher-dimension
missing-pillar megatheorem for nonlocal Alexandrov sphere rigidity without connectedness
(Ciraolo–Figalli–Maggi–Novaga 2018; Cabré–Fall–Solà-Morales–Weth 2018) and its
`@[megatheorem_corollary]` consequences.

## Main declarations

* `PaperLib.HypersurfaceRigidity.anisotropic_alexandrov`,
  `PaperLib.HypersurfaceRigidity.anisotropic_alexandrov_isWulffShape`:
  unconditional anisotropic Alexandrov Wulff rigidity (`1 ≤ n`) proved under standard Lean axioms
  via the first and second anisotropic Minkowski integral identities and the inward Cahn–Hoffman
  Heintze–Karcher volume squeeze.
* `PaperLib.HypersurfaceRigidity.nonlocal_alexandrov_unnorm_dim_one_general`,
  `PaperLib.HypersurfaceRigidity.hasNonlocalMeanCurvature_iff_unnorm`:
  unconditional one-dimensional unnormalized nonlocal Alexandrov sphere rigidity without
  connectedness and exact normalization equivalence between `HasNonlocalMeanCurvature` and
  `HasNonlocalMeanCurvatureUnnorm`.
* `PaperLib.HypersurfaceRigidity.not_anisotropic_alexandrov_without_connectedness`,
  `PaperLib.HypersurfaceRigidity.not_nonlocal_alexandrov_without_boundedness`:
  hypothesis-sharpness counterexamples (under standard Lean axioms) refuting anisotropic Alexandrov
  rigidity when connectedness is dropped (two disjoint unit balls) and nonlocal Alexandrov rigidity
  when boundedness is dropped (planar open half-space).
* `PaperLib.HypersurfaceRigidity.not_isOpenBall_openEllipsoidWulff`:
  proof that the Wulff ellipsoid `openEllipsoidWulff` is not a Euclidean open ball.
* `PaperLib.HypersurfaceRigidity.nonlocal_alexandrov`:
  canonical missing-pillar `megatheorem` for normalized nonlocal Alexandrov sphere rigidity
  (`n ≥ 2`, `s ∈ (0, 1 / 2)`, `γ ∈ [2s, 1)`).
* `PaperLib.HypersurfaceRigidity.nonlocal_alexandrov_frontier_isSphere`,
  `PaperLib.HypersurfaceRigidity.nonlocal_alexandrov_frontier_eq_sphere`,
  `PaperLib.HypersurfaceRigidity.const_nonlocalMeanCurvature_iff_eq_ball`,
  `PaperLib.HypersurfaceRigidity.nonlocal_alexandrov_unnorm`,
  `PaperLib.HypersurfaceRigidity.nonlocal_alexandrov_unnorm_frontier_isSphere`,
  `PaperLib.HypersurfaceRigidity.nonlocal_alexandrov_unnorm_frontier_eq_sphere`,
  `PaperLib.HypersurfaceRigidity.const_nonlocalMeanCurvatureUnnorm_iff_eq_ball`:
  `@[megatheorem_corollary]` consequences including unnormalized nonlocal Alexandrov rigidity
  across all dimensions `n ≥ 1` without connectedness.
-/

public section

open HypersurfaceRigidity

namespace PaperLib.HypersurfaceRigidity

open Filter MeasureTheory Metric Set
open scoped Pointwise Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "e[" i "]" => EuclideanSpace.single i (1 : ℝ)

/-! ### 1. One-Dimensional Nonlocal Alexandrov Rigidity Without Connectedness (under standard Lean
  axioms) -/

private noncomputable def euc1IsometryEquiv : Euc[1] ≃ᵢ ℝ where
  toFun x := x 0
  invFun t := EuclideanSpace.single 0 t
  left_inv x := by ext i; rw [Fin.eq_zero i]; simp
  right_inv t := by simp
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm,
      show x - y = EuclideanSpace.single 0 (x 0 - y 0) by ext i; rw [Fin.eq_zero i]; simp,
      PiLp.norm_single]

private lemma euc1_norm_eq_abs (v : Euc[1]) : ‖v‖ = |v 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma euc1IsometryEquiv_symm_eq_smul (t : ℝ) :
    euc1IsometryEquiv.symm t = t • e[(0 : Fin 1)] := by
  change EuclideanSpace.single 0 t = t • e[(0 : Fin 1)]
  ext i; rw [Fin.eq_zero i]; simp

private lemma mem_frontier_of_mem_frontier_euc1_image {Ω : Set Euc[1]} {p : ℝ}
    (hp : p ∈ frontier (euc1IsometryEquiv '' Ω)) :
    euc1IsometryEquiv.symm p ∈ frontier Ω := by
  have hfr : frontier (euc1IsometryEquiv '' Ω) = euc1IsometryEquiv '' frontier Ω := by
    simpa using (euc1IsometryEquiv.toHomeomorph.image_frontier Ω).symm
  rcases hfr ▸ hp with ⟨x, hx, rfl⟩
  simpa using hx

private lemma c1Holder_dim_one_frontier_dichotomy {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    {Ω : Set Euc[1]} (hΩ : IsC1HolderBoundedOpen 1 γ Ω)
    {p : ℝ} (hp : p ∈ frontier (euc1IsometryEquiv '' Ω)) :
    ∃ δ > 0,
      (Disjoint (Set.Ioo (p - δ) p) (euc1IsometryEquiv '' Ω) ∧
        Set.Ioo p (p + δ) ⊆ euc1IsometryEquiv '' Ω) ∨
      (Set.Ioo (p - δ) p ⊆ euc1IsometryEquiv '' Ω ∧
        Disjoint (Set.Ioo p (p + δ)) (euc1IsometryEquiv '' Ω)) := by
  let e := euc1IsometryEquiv
  have hp_fr : e.symm p ∈ frontier Ω := mem_frontier_of_mem_frontier_euc1_image hp
  rcases (isC1HolderBoundedOpen_iff 1 γ Ω).mp hΩ with ⟨_, _, _, hreg⟩
  rcases hreg (e.symm p) hp_fr with ⟨U, hU, hpU, φ, hφcd, hφΩ, hφfr, hg_ne, M, hM, hhold⟩
  let g₀ : ℝ := gradient φ (e.symm p) 0
  have hg₀_abs : 0 < |g₀| := by
    rw [← euc1_norm_eq_abs]; exact norm_pos_iff.mpr hg_ne
  rcases Metric.isOpen_iff.mp hU (e.symm p) hpU with ⟨δU, hδU, hballU⟩
  let δ₁ : ℝ := (|g₀| / (2 * (M + 1))) ^ (1 / γ)
  have hδ₁ : 0 < δ₁ := Real.rpow_pos_of_pos (by positivity) (1 / γ)
  let δ : ℝ := min δU δ₁
  have hδ : 0 < δ := lt_min hδU hδ₁
  let ψ : ℝ → ℝ := fun t ↦ φ (e.symm t)
  have hψp : ψ p = 0 := (hφfr (e.symm p) hpU).mp hp_fr
  have hmemU : ∀ t ∈ Set.Ioo (p - δ) (p + δ), e.symm t ∈ U := fun t ⟨ht1, ht2⟩ ↦ by
    have habs : |t - p| < δ := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    refine hballU ?_
    rw [Metric.mem_ball, e.symm.dist_eq, Real.dist_eq]
    exact habs.trans_le (min_le_left _ _)
  have hmemI : ∀ t ∈ Set.Ioo (p - δ) (p + δ), t ∈ e '' Ω ↔ ψ t < 0 := fun t ht ↦ by
    rw [← e.symm.injective.mem_set_image]
    have himg : e.symm '' (e '' Ω) = Ω := Set.image_image e.symm e Ω ▸ by simp
    rw [himg]
    exact hφΩ (e.symm t) (hmemU t ht)
  have hdψ : ∀ t ∈ Set.Ioo (p - δ) (p + δ), HasDerivAt ψ (gradient φ (e.symm t) 0) t :=
    fun t ht ↦ by
      have hdφ : DifferentiableAt ℝ φ (e.symm t) :=
        (hφcd.contDiffAt (hU.mem_nhds (hmemU t ht))).differentiableAt one_ne_zero
      have hfdφ : HasFDerivAt φ
          (InnerProductSpace.toDual ℝ Euc[1] (gradient φ (e.symm t))) (e.symm t) :=
        hasGradientAt_iff_hasFDerivAt.mp hdφ.hasGradientAt
      have hde : HasDerivAt e.symm e[(0 : Fin 1)] t := by
        have h1 := ((hasDerivAt_id t).smul_const e[(0 : Fin 1)]).congr_deriv (one_smul ℝ _)
        exact h1.congr_of_eventuallyEq (Eventually.of_forall euc1IsometryEquiv_symm_eq_smul)
      refine (hfdφ.comp_hasDerivAt t hde).congr_deriv ?_
      rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right,
        one_mul, starRingEnd_apply, star_trivial]
  have hclose : ∀ t ∈ Set.Ioo (p - δ) (p + δ), |gradient φ (e.symm t) 0 - g₀| < |g₀| :=
    fun t ht ↦ by
      by_cases htp : t = p
      · simp [htp, g₀, hg₀_abs]
      · have habs_pos : 0 < |t - p| := abs_pos.mpr (sub_ne_zero.mpr htp)
        have habs_δ : |t - p| < δ := abs_sub_lt_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
        have habs_lt : |t - p| < δ₁ := habs_δ.trans_le (min_le_right _ _)
        have hpow_lt : |t - p| ^ γ < |g₀| / (2 * (M + 1)) := by
          calc |t - p| ^ γ < δ₁ ^ γ := Real.rpow_lt_rpow habs_pos.le habs_lt hγ.1
            _ = |g₀| / (2 * (M + 1)) := by
              dsimp [δ₁]
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ.1.ne', Real.rpow_one]
        have hb := hhold (e.symm t) (hmemU t ht) (e.symm p) hpU
        have hnorm_sub : ‖e.symm t - e.symm p‖ = |t - p| := by
          rw [← dist_eq_norm, e.symm.dist_eq, Real.dist_eq]
        have hgrad_sub : ‖gradient φ (e.symm t) - gradient φ (e.symm p)‖ =
            |gradient φ (e.symm t) 0 - g₀| := by
          rw [euc1_norm_eq_abs]; rfl
        rw [hnorm_sub, hgrad_sub] at hb
        calc |gradient φ (e.symm t) 0 - g₀| ≤ M * |t - p| ^ γ := hb
          _ ≤ (M + 1) * |t - p| ^ γ := by
            nlinarith [Real.rpow_pos_of_pos habs_pos γ]
          _ < (M + 1) * (|g₀| / (2 * (M + 1))) :=
            mul_lt_mul_of_pos_left hpow_lt (by positivity)
          _ = |g₀| / 2 := by field_simp
          _ < |g₀| := half_lt_self hg₀_abs
  have hψ_cont : ContinuousOn ψ (Set.Ioo (p - δ) (p + δ)) :=
    fun t ht ↦ (hdψ t ht).continuousAt.continuousWithinAt
  have hgp_in : p ∈ Set.Ioo (p - δ) (p + δ) := ⟨by linarith, by linarith⟩
  refine ⟨δ, hδ, ?_⟩
  rcases lt_or_gt_of_ne (abs_pos.mp hg₀_abs) with hg_neg | hg_pos
  · left
    have hanti : StrictAntiOn ψ (Set.Ioo (p - δ) (p + δ)) := by
      refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) hψ_cont fun t ht ↦ ?_
      rw [isOpen_Ioo.interior_eq] at ht
      rw [(hdψ t ht).deriv]
      have hc := (abs_lt.mp (hclose t ht)).2
      rw [abs_of_neg hg_neg] at hc
      linarith
    refine ⟨Set.disjoint_left.mpr fun t ht htI ↦ ?_, fun t ht ↦ ?_⟩
    · have ht_all : t ∈ Set.Ioo (p - δ) (p + δ) := ⟨ht.1, by linarith [ht.2]⟩
      have hpos : 0 < ψ t := hψp ▸ hanti ht_all hgp_in ht.2
      exact not_lt_of_gt hpos ((hmemI t ht_all).mp htI)
    · have ht_all : t ∈ Set.Ioo (p - δ) (p + δ) := ⟨by linarith [ht.1], ht.2⟩
      exact (hmemI t ht_all).mpr (hψp ▸ hanti hgp_in ht_all ht.1)
  · right
    have hmono : StrictMonoOn ψ (Set.Ioo (p - δ) (p + δ)) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) hψ_cont fun t ht ↦ ?_
      rw [isOpen_Ioo.interior_eq] at ht
      rw [(hdψ t ht).deriv]
      have hc := (abs_lt.mp (hclose t ht)).1
      rw [abs_of_pos hg_pos] at hc
      linarith
    refine ⟨fun t ht ↦ ?_, Set.disjoint_left.mpr fun t ht htI ↦ ?_⟩
    · have ht_all : t ∈ Set.Ioo (p - δ) (p + δ) := ⟨ht.1, by linarith [ht.2]⟩
      exact (hmemI t ht_all).mpr (hψp ▸ hmono ht_all hgp_in ht.2)
    · have ht_all : t ∈ Set.Ioo (p - δ) (p + δ) := ⟨by linarith [ht.1], ht.2⟩
      have hpos : 0 < ψ t := hψp ▸ hmono hgp_in ht_all ht.1
      exact not_lt_of_gt hpos ((hmemI t ht_all).mp htI)

private lemma integrableOn_inv_norm_rpow_dim_one {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε)
    (p : Euc[1]) :
    IntegrableOn (fun x : Euc[1] ↦ 1 / ‖x - p‖ ^ (((1 : ℕ) : ℝ) + 2 * s))
      (Metric.ball p ε)ᶜ volume := by
  have h := integrableOn_signedIndicator_div_norm_rpow (by decide : 1 ≤ 1) hs hε
    MeasurableSet.empty p
  simpa only [signedIndicator_empty] using h

/-- Full one-dimensional unnormalized nonlocal Alexandrov rigidity without connectedness: every
`C^{1, γ}` bounded nonempty open set `Ω ⊆ ℝ¹` (`s ∈ (0, 1 / 2)`, `γ ∈ (0, 1)`) with constant
unnormalized nonlocal mean curvature on `frontier Ω` is a single open interval (Euclidean ball of
positive radius). -/
theorem nonlocal_alexandrov_unnorm_dim_one_general {s γ : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    {Ω : Set (EuclideanSpace ℝ (Fin 1))} (hΩ : IsC1HolderBoundedOpen 1 γ Ω)
    (hconst : ∃ c₀ : ℝ, ∀ p ∈ frontier Ω, HasNonlocalMeanCurvatureUnnorm 1 s Ω p c₀) :
    ∃ (c : EuclideanSpace ℝ (Fin 1)) (r : ℝ), 0 < r ∧ Ω = Metric.ball c r := by
  let e := euc1IsometryEquiv
  rcases (isC1HolderBoundedOpen_iff 1 γ Ω).mp hΩ with ⟨hopen, hbdd, hne, _⟩
  let I : Set ℝ := e '' Ω
  have hneI : I.Nonempty := hne.image e
  have hopenI : IsOpen I := e.toHomeomorph.isOpenMap Ω hopen
  have hbddI : Bornology.IsBounded I := e.isometry.lipschitzWith.isBounded_image hbdd
  set a : ℝ := sInf I
  set b : ℝ := sSup I
  have hnot_a : a ∉ I := fun ha ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopenI a ha
    have hmem : a - δ / 2 ∈ I := hball (by
      rw [Metric.mem_ball, Real.dist_eq, show a - δ / 2 - a = -(δ / 2) by ring, abs_neg,
        abs_of_pos (half_pos hδ)]; linarith)
    linarith [csInf_le hbddI.bddBelow hmem]
  have ha_cl : a ∈ closure I := Metric.mem_closure_iff.mpr fun ε hε ↦ by
    obtain ⟨u, huI, hua⟩ := exists_lt_of_csInf_lt hneI (by linarith : a < a + ε)
    have hau : a ≤ u := csInf_le hbddI.bddBelow huI
    exact ⟨u, huI, by rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith⟩
  have ha_fr : a ∈ frontier I := ⟨ha_cl, by rwa [hopenI.interior_eq]⟩
  rcases c1Holder_dim_one_frontier_dichotomy hγ hΩ ha_fr with ⟨δ₀, hδ₀, ha_left | ha_right⟩
  swap
  · exfalso
    have hmem : a - δ₀ / 2 ∈ I := ha_right.1 ⟨by linarith, by linarith⟩
    linarith [csInf_le hbddI.bddBelow hmem]
  have ha_right_Ioo : Set.Ioo a (a + δ₀) ⊆ I := ha_left.2
  let S : Set ℝ := {t : ℝ | a ≤ t ∧ Set.Ioo a t ⊆ I}
  have hS_ne : S.Nonempty := ⟨a + δ₀, by linarith, ha_right_Ioo⟩
  have hS_le_b : ∀ t ∈ S, t ≤ b := fun t ht ↦ by
    by_contra hgt; push Not at hgt
    obtain ⟨x₀, hx₀⟩ := hneI
    have hab_le : a ≤ b := (csInf_le hbddI.bddBelow hx₀).trans (le_csSup hbddI.bddAbove hx₀)
    have hmid : (b + t) / 2 ∈ I := ht.2 ⟨by linarith, by linarith⟩
    linarith [le_csSup hbddI.bddAbove hmid]
  have hS_bdd : BddAbove S := ⟨b, hS_le_b⟩
  set b₁ : ℝ := sSup S
  have hab₁ : a < b₁ := lt_of_lt_of_le (by linarith : a < a + δ₀)
    (le_csSup hS_bdd ⟨by linarith, ha_right_Ioo⟩)
  have hIoo_sub : Set.Ioo a b₁ ⊆ I := fun t ht ↦ by
    obtain ⟨u, huS, htu⟩ := (lt_csSup_iff hS_bdd hS_ne).mp ht.2
    exact huS.2 ⟨ht.1, htu⟩
  have hnot_b₁ : b₁ ∉ I := fun hb₁ ↦ by
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp hopenI b₁ hb₁
    have hmemS : b₁ + η / 2 ∈ S := by
      refine ⟨by linarith, fun y hy ↦ ?_⟩
      rcases lt_or_ge y b₁ with hlt | hge
      · exact hIoo_sub ⟨hy.1, hlt⟩
      · refine hball ?_
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
        linarith [hy.2]
    linarith [le_csSup hS_bdd hmemS]
  have hb₁_cl : b₁ ∈ closure I := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let r : ℝ := min ε (b₁ - a) / 2
    have hr : 0 < r := half_pos (lt_min hε (by linarith))
    refine ⟨b₁ - r, hIoo_sub ⟨?_, by linarith⟩, ?_⟩
    · dsimp [r]; linarith [min_le_right ε (b₁ - a)]
    · rw [Real.dist_eq, show b₁ - (b₁ - r) = r by ring, abs_of_pos hr]
      dsimp [r]; linarith [min_le_left ε (b₁ - a)]
  have hb₁_fr : b₁ ∈ frontier I := ⟨hb₁_cl, by rwa [hopenI.interior_eq]⟩
  let R : Set ℝ := I \ Set.Ioo a b₁
  by_cases hR_emp : R = ∅
  · have hI_eq : I = Set.Ioo a b₁ :=
      Subset.antisymm (Set.sdiff_eq_empty.mp hR_emp) hIoo_sub
    refine ⟨e.symm ((a + b₁) / 2), (b₁ - a) / 2, by linarith, ?_⟩
    ext x
    rw [show (x ∈ Ω) ↔ e x ∈ I from e.injective.mem_set_image.symm, hI_eq, Set.mem_Ioo,
      Metric.mem_ball, ← e.dist_eq, e.apply_symm_apply, Real.dist_eq, abs_sub_lt_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  · exfalso
    have hR_ne : R.Nonempty := Set.nonempty_iff_ne_empty.mpr hR_emp
    have hR_eq_Icc : R = I \ Set.Icc a b₁ := by
      ext t; simp only [R, Set.mem_sdiff, Set.mem_Ioo, Set.mem_Icc]
      refine ⟨fun ⟨htI, hn⟩ ↦ ⟨htI, fun ⟨h1, h2⟩ ↦ hn ⟨?_, ?_⟩⟩,
        fun ⟨htI, hn⟩ ↦ ⟨htI, fun ⟨h1, h2⟩ ↦ hn ⟨h1.le, h2.le⟩⟩⟩
      · exact lt_of_le_of_ne h1 fun heq ↦ hnot_a (heq ▸ htI)
      · exact lt_of_le_of_ne h2 fun heq ↦ hnot_b₁ (heq.symm ▸ htI)
    have hR_open : IsOpen R := hR_eq_Icc ▸ hopenI.sdiff isClosed_Icc
    rcases c1Holder_dim_one_frontier_dichotomy hγ hΩ hb₁_fr with ⟨δ₁, hδ₁, hb_left | hb_right⟩
    · have hw : b₁ - min δ₁ (b₁ - a) / 2 ∈ Set.Ioo (b₁ - δ₁) b₁ ∧
          b₁ - min δ₁ (b₁ - a) / 2 ∈ I := by
        have hm_pos : 0 < min δ₁ (b₁ - a) / 2 := half_pos (lt_min hδ₁ (by linarith))
        exact ⟨⟨by linarith [min_le_left δ₁ (b₁ - a)], by linarith⟩,
          hIoo_sub ⟨by linarith [min_le_right δ₁ (b₁ - a)], by linarith⟩⟩
      exact Set.disjoint_left.mp hb_left.1 hw.1 hw.2
    · have hR_lower : ∀ t ∈ R, b₁ + δ₁ ≤ t := fun t ht ↦ by
        rw [hR_eq_Icc] at ht
        have hat : a ≤ t := csInf_le hbddI.bddBelow ht.1
        have hb₁t : b₁ < t := lt_of_not_ge fun hle ↦ ht.2 ⟨hat, hle⟩
        by_contra hlt; push Not at hlt
        exact Set.disjoint_left.mp hb_right.2 ⟨hb₁t, hlt⟩ ht.1
      let c₁ : Euc[1] := e.symm ((a + b₁) / 2)
      let r₁ : ℝ := (b₁ - a) / 2
      have hr₁ : 0 < r₁ := by dsimp [r₁]; linarith
      let p_a : Euc[1] := e.symm a
      let p_b : Euc[1] := e.symm b₁
      have hp_a_fr : p_a ∈ frontier Ω := mem_frontier_of_mem_frontier_euc1_image ha_fr
      have hp_b_fr : p_b ∈ frontier Ω := mem_frontier_of_mem_frontier_euc1_image hb₁_fr
      have hp_a_sph : p_a ∈ Metric.sphere c₁ r₁ := by
        rw [Metric.mem_sphere, e.symm.dist_eq, Real.dist_eq]
        dsimp [r₁]
        rw [show a - (a + b₁) / 2 = -((b₁ - a) / 2) by ring, abs_neg, abs_of_pos hr₁]
      have hp_b_sph : p_b ∈ Metric.sphere c₁ r₁ := by
        rw [Metric.mem_sphere, e.symm.dist_eq, Real.dist_eq]
        dsimp [r₁]
        rw [show b₁ - (a + b₁) / 2 = (b₁ - a) / 2 by ring, abs_of_pos hr₁]
      have hJ_ball : e.symm '' Set.Ioo a b₁ = Metric.ball c₁ r₁ := by
        ext x
        rw [show (x ∈ e.symm '' Set.Ioo a b₁) ↔ e x ∈ Set.Ioo a b₁ by
          constructor
          · rintro ⟨t, ht, rfl⟩; simpa using ht
          · intro hx; exact ⟨e x, hx, e.symm_apply_apply x⟩]
        rw [Set.mem_Ioo, Metric.mem_ball, ← e.dist_eq, e.apply_symm_apply, Real.dist_eq,
          abs_sub_lt_iff]
        dsimp [r₁]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
      let K : Set Euc[1] := e.symm '' R
      have hK_open : IsOpen K := e.symm.toHomeomorph.isOpenMap R hR_open
      have hK_ne : K.Nonempty := hR_ne.image e.symm
      have hΩ_union : Ω = Metric.ball c₁ r₁ ∪ K := by
        calc Ω = e.symm '' I := by rw [Set.image_image]; simp
          _ = e.symm '' (Set.Ioo a b₁ ∪ R) := by rw [Set.union_sdiff_cancel hIoo_sub]
          _ = (e.symm '' Set.Ioo a b₁) ∪ K := Set.image_union _ _ _
          _ = Metric.ball c₁ r₁ ∪ K := by rw [hJ_ball]
      have hdisj_JK : Disjoint (Metric.ball c₁ r₁) K := by
        rw [← hJ_ball]
        exact disjoint_sdiff_self_right.image e.symm.injective.injOn
          (Set.subset_univ _) (Set.subset_univ _)
      have hK_dist : ∀ x ∈ K, δ₁ ≤ ‖x - p_b‖ ∧ ‖x - p_b‖ < ‖x - p_a‖ := by
        rintro _ ⟨t, htR, rfl⟩
        have hbt : b₁ + δ₁ ≤ t := hR_lower t htR
        have hnb : ‖e.symm t - p_b‖ = t - b₁ := by
          rw [← dist_eq_norm, e.symm.dist_eq, Real.dist_eq, abs_of_pos (by linarith)]
        have hna : ‖e.symm t - p_a‖ = t - a := by
          rw [← dist_eq_norm, e.symm.dist_eq, Real.dist_eq, abs_of_pos (by linarith)]
        rw [hnb, hna]
        exact ⟨by linarith, by linarith⟩
      have hsub_trunc : ∀ {ε : ℝ}, 0 < ε → ε < δ₁ →
          nonlocalMeanCurvatureUnnormTrunc 1 s Ω p_a ε -
            nonlocalMeanCurvatureUnnormTrunc 1 s Ω p_b ε =
          2 * ∫ x in K, (1 / ‖x - p_b‖ ^ (((1 : ℕ) : ℝ) + 2 * s) -
            1 / ‖x - p_a‖ ^ (((1 : ℕ) : ℝ) + 2 * s)) := fun {ε} hε hεδ ↦ by
        have hKb : K ⊆ (Metric.ball p_b ε)ᶜ := fun x hx ↦ by
          rw [Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, not_lt]
          exact hεδ.le.trans (hK_dist x hx).1
        have hKa : K ⊆ (Metric.ball p_a ε)ᶜ := fun x hx ↦ by
          rw [Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, not_lt]
          linarith [(hK_dist x hx).1, (hK_dist x hx).2]
        have hdecomp : ∀ p : Euc[1], K ⊆ (Metric.ball p ε)ᶜ →
            nonlocalMeanCurvatureUnnormTrunc 1 s Ω p ε =
              nonlocalMeanCurvatureUnnormTrunc 1 s (Metric.ball c₁ r₁) p ε -
                2 * ∫ x in K, 1 / ‖x - p‖ ^ (((1 : ℕ) : ℝ) + 2 * s) := fun p hpsub ↦ by
          have hint1 := integrableOn_signedIndicator_div_norm_rpow (by decide : 1 ≤ 1) hs.1 hε
            (Ω := Metric.ball c₁ r₁) measurableSet_ball p
          have hint2 : IntegrableOn (fun x ↦ K.indicator
              (fun y ↦ 1 / ‖y - p‖ ^ (((1 : ℕ) : ℝ) + 2 * s)) x) (Metric.ball p ε)ᶜ volume :=
            ((integrable_indicator_iff hK_open.measurableSet).mpr
              ((integrableOn_inv_norm_rpow_dim_one hs.1 hε p).mono_set hpsub)).integrableOn
          rw [nonlocalMeanCurvatureUnnormTrunc_def, nonlocalMeanCurvatureUnnormTrunc_def, hΩ_union]
          have hpt : ∀ x : Euc[1],
              signedIndicator (Metric.ball c₁ r₁ ∪ K) x / ‖x - p‖ ^ (((1 : ℕ) : ℝ) + 2 * s) =
                signedIndicator (Metric.ball c₁ r₁) x / ‖x - p‖ ^ (((1 : ℕ) : ℝ) + 2 * s) -
                  2 * K.indicator (fun y ↦ 1 / ‖y - p‖ ^ (((1 : ℕ) : ℝ) + 2 * s)) x := fun x ↦ by
            rw [signedIndicator_union_eq_sub_two_indicator hdisj_JK x]
            by_cases hxK : x ∈ K <;> simp [hxK]
            ring
          simp_rw [hpt]
          rw [integral_sub hint1 (hint2.const_mul 2), integral_const_mul,
            setIntegral_indicator hK_open.measurableSet, Set.inter_eq_right.mpr hpsub]
        rw [hdecomp p_a hKa, hdecomp p_b hKb,
          nonlocalMeanCurvatureUnnormTrunc_ball_eq_of_mem_sphere s hp_a_sph hp_b_sph ε,
          integral_sub ((integrableOn_inv_norm_rpow_dim_one hs.1 hε p_b).mono_set hKb)
            ((integrableOn_inv_norm_rpow_dim_one hs.1 hε p_a).mono_set hKa)]
        ring
      set ε₀ : ℝ := δ₁ / 2
      have hε₀ : 0 < ε₀ := half_pos hδ₁
      have hKb₀ : K ⊆ (Metric.ball p_b ε₀)ᶜ := fun x hx ↦ by
        rw [Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, not_lt]
        linarith [show ε₀ = δ₁ / 2 from rfl, (hK_dist x hx).1]
      have hKa₀ : K ⊆ (Metric.ball p_a ε₀)ᶜ := fun x hx ↦ by
        rw [Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, not_lt]
        linarith [show ε₀ = δ₁ / 2 from rfl, (hK_dist x hx).1, (hK_dist x hx).2]
      have hint_b := (integrableOn_inv_norm_rpow_dim_one hs.1 hε₀ p_b).mono_set hKb₀
      have hint_a := (integrableOn_inv_norm_rpow_dim_one hs.1 hε₀ p_a).mono_set hKa₀
      have hpos_pt : ∀ x ∈ K,
          0 < 1 / ‖x - p_b‖ ^ (((1 : ℕ) : ℝ) + 2 * s) -
            1 / ‖x - p_a‖ ^ (((1 : ℕ) : ℝ) + 2 * s) := fun x hx ↦ by
        have hpos_b : 0 < ‖x - p_b‖ := lt_of_lt_of_le hδ₁ (hK_dist x hx).1
        have hexp : 0 < ((1 : ℕ) : ℝ) + 2 * s := by push_cast; linarith [hs.1]
        linarith [one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos hpos_b _)
          (Real.rpow_lt_rpow hpos_b.le (hK_dist x hx).2 hexp)]
      set gap : ℝ := 2 * ∫ x in K,
        (1 / ‖x - p_b‖ ^ (((1 : ℕ) : ℝ) + 2 * s) -
          1 / ‖x - p_a‖ ^ (((1 : ℕ) : ℝ) + 2 * s))
      have hgap_pos : 0 < gap := by
        refine mul_pos two_pos
          ((setIntegral_pos_iff_support_of_nonneg_ae ?_ (hint_b.sub hint_a)).mpr ?_)
        · filter_upwards [ae_restrict_mem hK_open.measurableSet] with x hx
          exact (hpos_pt x hx).le
        · exact (hK_open.measure_pos volume hK_ne).trans_le
            (measure_mono fun x hx ↦ ⟨(hpos_pt x hx).ne', hx⟩)
      rcases hconst with ⟨c₀, hc₀⟩
      have hta : Tendsto (nonlocalMeanCurvatureUnnormTrunc 1 s Ω p_a) (𝓝[>] 0) (𝓝 c₀) :=
        (hasNonlocalMeanCurvatureUnnorm_iff 1 s Ω p_a c₀).mp (hc₀ p_a hp_a_fr)
      have htb : Tendsto (nonlocalMeanCurvatureUnnormTrunc 1 s Ω p_b) (𝓝[>] 0) (𝓝 c₀) :=
        (hasNonlocalMeanCurvatureUnnorm_iff 1 s Ω p_b c₀).mp (hc₀ p_b hp_b_fr)
      have hev : (fun ε ↦ nonlocalMeanCurvatureUnnormTrunc 1 s Ω p_a ε -
          nonlocalMeanCurvatureUnnormTrunc 1 s Ω p_b ε) =ᶠ[𝓝[>] 0] fun _ ↦ gap := by
        filter_upwards [Ioo_mem_nhdsGT hδ₁] with ε hε
        exact hsub_trunc hε.1 hε.2
      have h0 : c₀ - c₀ = gap :=
        tendsto_nhds_unique (hta.sub htb) (tendsto_const_nhds.congr' hev.symm)
      linarith

/-- Normalization equivalence between `HasNonlocalMeanCurvature` and
`HasNonlocalMeanCurvatureUnnorm` via the strictly positive sphere area `unitSphereArea (n - 2)`. -/
theorem hasNonlocalMeanCurvature_iff_unnorm (n : ℕ) (s : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (p : EuclideanSpace ℝ (Fin n)) (H : ℝ) :
    HasNonlocalMeanCurvature n s Ω p H ↔
      HasNonlocalMeanCurvatureUnnorm n s Ω p (unitSphereArea (n - 2) * H) := by
  have harea : 0 < unitSphereArea (n - 2) := unitSphereArea_pos (n - 2)
  rw [hasNonlocalMeanCurvature_iff, hasNonlocalMeanCurvatureUnnorm_iff]
  constructor
  · intro h
    refine (h.const_mul (unitSphereArea (n - 2))).congr fun ε ↦ ?_
    rw [nonlocalMeanCurvatureTrunc_def, mul_inv_cancel_left₀ harea.ne']
  · intro h
    have h' := h.const_mul (unitSphereArea (n - 2))⁻¹
    rw [inv_mul_cancel_left₀ harea.ne'] at h'
    exact h'.congr fun ε ↦ (nonlocalMeanCurvatureTrunc_def n s Ω p ε).symm

/-! ### 2. Hypothesis-Sharpness Counterexamples (under standard Lean axioms) and Intended-Domain
  Witnesses -/

private lemma frontier_union_of_disjoint_closure {E : Type*} [TopologicalSpace E]
    {A B : Set E} (hA : IsOpen A) (hB : IsOpen B) (hdisj : Disjoint (closure A) (closure B)) :
    frontier (A ∪ B) = frontier A ∪ frontier B := by
  ext x
  simp only [frontier, (hA.union hB).interior_eq, hA.interior_eq, hB.interior_eq,
    closure_union, Set.mem_sdiff, mem_union]
  refine ⟨fun ⟨h, hnot⟩ ↦ h.elim (fun hxA ↦ Or.inl ⟨hxA, fun h' ↦ hnot (Or.inl h')⟩)
      (fun hxB ↦ Or.inr ⟨hxB, fun h' ↦ hnot (Or.inr h')⟩), ?_⟩
  rintro (⟨hxA, hnotA⟩ | ⟨hxB, hnotB⟩)
  · exact ⟨Or.inl hxA, fun h ↦ h.elim hnotA fun hxB ↦
      Set.disjoint_left.mp hdisj hxA (subset_closure hxB)⟩
  · exact ⟨Or.inr hxB, fun h ↦ h.elim (fun hxA ↦
      Set.disjoint_left.mp hdisj (subset_closure hxA) hxB) hnotB⟩

private lemma isC2BoundedOpen_union_of_disjoint_closure {n : ℕ} {A B : Set Euc[n + 1]}
    (hA : IsC2BoundedOpen n A) (hB : IsC2BoundedOpen n B)
    (hdisj : Disjoint (closure A) (closure B)) :
    IsC2BoundedOpen n (A ∪ B) := by
  rcases (isC2BoundedOpen_iff n A).mp hA with ⟨hAopen, hAbdd, hAne, hAreg⟩
  rcases (isC2BoundedOpen_iff n B).mp hB with ⟨hBopen, hBbdd, -, hBreg⟩
  have hfr := frontier_union_of_disjoint_closure hAopen hBopen hdisj
  refine (isC2BoundedOpen_iff n (A ∪ B)).mpr
    ⟨hAopen.union hBopen, hAbdd.union hBbdd, hAne.mono subset_union_left, fun x hx ↦ ?_⟩
  have hloc : ∀ {P Q : Set Euc[n + 1]},
      P ∪ Q = A ∪ B → frontier (A ∪ B) = frontier P ∪ frontier Q →
      Disjoint (closure P) (closure Q) → x ∈ frontier P →
      (∀ z ∈ frontier P, ∃ U, IsOpen U ∧ z ∈ U ∧ ∃ φ : Euc[n + 1] → ℝ,
        ContDiffOn ℝ 2 φ U ∧ (∀ y ∈ U, y ∈ P ↔ φ y < 0) ∧
        (∀ y ∈ U, y ∈ frontier P ↔ φ y = 0) ∧ gradient φ z ≠ 0) →
      ∃ U, IsOpen U ∧ x ∈ U ∧ ∃ φ : Euc[n + 1] → ℝ,
        ContDiffOn ℝ 2 φ U ∧ (∀ y ∈ U, y ∈ A ∪ B ↔ φ y < 0) ∧
        (∀ y ∈ U, y ∈ frontier (A ∪ B) ↔ φ y = 0) ∧ gradient φ x ≠ 0 := by
    intro P Q hPQ hfrPQ hdisjPQ hxP hPreg
    have hxnotQ : x ∉ closure Q :=
      fun h ↦ Set.disjoint_left.mp hdisjPQ (frontier_subset_closure hxP) h
    rcases hPreg x hxP with ⟨U, hUopen, hxU, φ, hφcd, hφP, hφfr, hg⟩
    refine ⟨U ∩ (closure Q)ᶜ, hUopen.inter isClosed_closure.isOpen_compl, ⟨hxU, hxnotQ⟩, φ,
      hφcd.mono inter_subset_left, fun y hy ↦ ?_, fun y hy ↦ ?_, hg⟩
    · rw [← hPQ]
      exact ⟨fun h ↦ (hφP y hy.1).mp (h.resolve_right fun hQy ↦ hy.2 (subset_closure hQy)),
        fun h ↦ Or.inl ((hφP y hy.1).mpr h)⟩
    · rw [hfrPQ]
      exact ⟨fun h ↦ (hφfr y hy.1).mp (h.resolve_right fun hQy ↦
          hy.2 (frontier_subset_closure hQy)),
        fun h ↦ Or.inl ((hφfr y hy.1).mpr h)⟩
  exact (hfr ▸ hx).elim (fun hxA ↦ hloc rfl hfr hdisj hxA hAreg)
    (fun hxB ↦ hloc (union_comm B A) (hfr.trans (union_comm _ _)) hdisj.symm hxB hBreg)

private lemma hasMeanCurvature_union_of_disjoint_closure {n : ℕ} {A B : Set Euc[n + 1]}
    {ν₁ ν₂ : Euc[n + 1] → Euc[n + 1]} {H : Euc[n + 1] → ℝ}
    (hA : IsOpen A) (hB : IsOpen B) (hdisj : Disjoint (closure A) (closure B))
    (h1 : HasMeanCurvature A ν₁ H) (h2 : HasMeanCurvature B ν₂ H) :
    ∃ ν, HasMeanCurvature (A ∪ B) ν H := by
  classical
  let ν : Euc[n + 1] → Euc[n + 1] := fun x ↦ if x ∈ closure A then ν₁ x else ν₂ x
  have hfr := frontier_union_of_disjoint_closure hA hB hdisj
  have hloc : ∀ {P Q : Set Euc[n + 1]} {νP : Euc[n + 1] → Euc[n + 1]} {x},
      P ∪ Q = A ∪ B → frontier (A ∪ B) = frontier P ∪ frontier Q →
      Disjoint (closure P) (closure Q) → x ∈ frontier P →
      (∀ y ∈ frontier P, ν y = νP y) → HasMeanCurvature P νP H →
      (‖ν x‖ = 1 ∧ ∃ U, IsOpen U ∧ x ∈ U ∧ ∃ φ : Euc[n + 1] → ℝ,
        ContDiffOn ℝ 2 φ U ∧ (∀ y ∈ U, y ∈ A ∪ B ↔ φ y < 0) ∧
        (∀ y ∈ U, y ∈ frontier (A ∪ B) ↔ φ y = 0) ∧
        gradient φ x ≠ 0 ∧ ν x = ‖gradient φ x‖⁻¹ • gradient φ x) ∧
      (∃ U, IsOpen U ∧ x ∈ U ∧ ∃ νExt : Euc[n + 1] → Euc[n + 1],
        ContDiffOn ℝ 1 νExt U ∧ (∀ y ∈ U ∩ frontier (A ∪ B), νExt y = ν y) ∧
        H x = (∑ i : Fin (n + 1), inner ℝ (fderiv ℝ νExt x e[i]) e[i]) -
          inner ℝ (fderiv ℝ νExt x (ν x)) (ν x)) := by
    intro P Q νP x hPQ hfrPQ hdisjPQ hx hνP hP
    have hP' := (hasMeanCurvature_iff _ _ _).mp hP
    have hxnotQ : x ∉ closure Q :=
      fun h ↦ Set.disjoint_left.mp hdisjPQ (frontier_subset_closure hx) h
    rcases (isOutwardUnitNormal_iff _ _).mp hP'.1 x hx with
      ⟨hnorm, U, hUopen, hxU, φ, hφcd, hφP, hφfr, hgrad, hνeq⟩
    rcases hP'.2 x hx with ⟨V, hVopen, hxV, νExt, hνcd, hνagree, hHeq⟩
    refine ⟨⟨hνP x hx ▸ hnorm, U ∩ (closure Q)ᶜ, hUopen.inter isClosed_closure.isOpen_compl,
      ⟨hxU, hxnotQ⟩, φ, hφcd.mono inter_subset_left, fun y hy ↦ ?_, fun y hy ↦ ?_, hgrad,
      (hνP x hx).trans hνeq⟩,
      V ∩ (closure Q)ᶜ, hVopen.inter isClosed_closure.isOpen_compl, ⟨hxV, hxnotQ⟩, νExt,
      hνcd.mono inter_subset_left, fun y hy ↦ ?_, (hνP x hx).symm ▸ hHeq⟩
    · rw [← hPQ]
      exact ⟨fun h ↦ (hφP y hy.1).mp (h.resolve_right fun hQ ↦ hy.2 (subset_closure hQ)),
        fun h ↦ Or.inl ((hφP y hy.1).mpr h)⟩
    · rw [hfrPQ]
      exact ⟨fun h ↦ (hφfr y hy.1).mp (h.resolve_right fun hQ ↦ hy.2 (frontier_subset_closure hQ)),
        fun h ↦ Or.inl ((hφfr y hy.1).mpr h)⟩
    · have hyP : y ∈ frontier P :=
        (hfrPQ ▸ hy.2).resolve_right fun hQ ↦ hy.1.2 (frontier_subset_closure hQ)
      exact (hνagree y ⟨hy.1.1, hyP⟩).trans (hνP y hyP).symm
  have hνA : ∀ y ∈ frontier A, ν y = ν₁ y := fun y hy ↦ by simp [ν, frontier_subset_closure hy]
  have hνB : ∀ y ∈ frontier B, ν y = ν₂ y := fun y hy ↦ by
    have hnot : y ∉ closure A := fun h ↦ Set.disjoint_left.mp hdisj h (frontier_subset_closure hy)
    simp [ν, hnot]
  refine ⟨ν, (hasMeanCurvature_iff _ _ _).mpr ⟨(isOutwardUnitNormal_iff _ _).mpr fun x hx ↦ ?_,
    fun x hx ↦ ?_⟩⟩
  · exact (hfr ▸ hx).elim (fun hxA ↦ (hloc rfl hfr hdisj hxA hνA h1).1)
      (fun hxB ↦ (hloc (union_comm B A) (hfr.trans (union_comm _ _)) hdisj.symm hxB hνB h2).1)
  · exact (hfr ▸ hx).elim (fun hxA ↦ (hloc rfl hfr hdisj hxA hνA h1).2)
      (fun hxB ↦ (hloc (union_comm B A) (hfr.trans (union_comm _ _)) hdisj.symm hxB hνB h2).2)

/-- Connectedness sharpness for `anisotropic_alexandrov`: for every `1 ≤ n` and `2 < R`, the
disconnected union `Ω := B₁(-R e₀) ∪ B₁(R e₀) ⊆ ℝ^{n+1}` is a `C^2` bounded open set satisfying
`IsAnisotropicNorm norm`, `IsUniformlyConvexSq norm`, and constant positive anisotropic mean
curvature `H_F ≡ n`, yet `closure Ω` is not a Wulff shape of `norm`. -/
theorem not_anisotropic_alexandrov_without_connectedness {n : ℕ} (hn : 1 ≤ n)
    {R : ℝ} (hR : 2 < R) :
    let e₀ : Euc[n + 1] := EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)
    let Ω : Set Euc[n + 1] := Metric.ball (-R • e₀) 1 ∪ Metric.ball (R • e₀) 1
    IsC2BoundedOpen n Ω ∧
      ¬ IsPreconnected Ω ∧
      IsAnisotropicNorm (norm : Euc[n + 1] → ℝ) ∧
      IsUniformlyConvexSq (norm : Euc[n + 1] → ℝ) ∧
      (∃ ν, HasAnisotropicMeanCurvature n norm Ω ν (fun _ ↦ (n : ℝ))) ∧
      (∃ c > 0, ∀ x ∈ frontier Ω, (fun _ : Euc[n + 1] ↦ (n : ℝ)) x = c) ∧
      ¬ IsWulffShape (norm : Euc[n + 1] → ℝ) (closure Ω) := by
  intro e₀ Ω
  let c₁ : Euc[n + 1] := -R • e₀
  let c₂ : Euc[n + 1] := R • e₀
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hR_pos : 0 < R := by linarith
  have hc_dist : dist c₁ c₂ = 2 * R := by
    rw [dist_eq_norm, show c₁ - c₂ = (-2 * R) • e₀ by dsimp [c₁, c₂]; module,
      norm_smul, Real.norm_eq_abs, abs_of_neg (by linarith), he₀]
    ring
  have hdisj_cl : Disjoint (closure (Metric.ball c₁ 1)) (closure (Metric.ball c₂ 1)) := by
    rw [closure_ball _ one_ne_zero, closure_ball _ one_ne_zero, Set.disjoint_left]
    intro y hy₁ hy₂
    rw [Metric.mem_closedBall] at hy₁ hy₂
    have htri := dist_triangle c₁ y c₂
    rw [dist_comm c₁ y, hc_dist] at htri
    linarith
  have hc2 : IsC2BoundedOpen n Ω := isC2BoundedOpen_union_of_disjoint_closure
    (isC2BoundedOpen_ball n c₁ one_pos) (isC2BoundedOpen_ball n c₂ one_pos) hdisj_cl
  have hnot_conn : ¬ IsPreconnected Ω := fun hconn ↦ by
    rcases hconn (Metric.ball c₁ 1) (Metric.ball c₂ 1) isOpen_ball isOpen_ball Subset.rfl
      ⟨c₁, Or.inl (Metric.mem_ball_self one_pos), Metric.mem_ball_self one_pos⟩
      ⟨c₂, Or.inr (Metric.mem_ball_self one_pos), Metric.mem_ball_self one_pos⟩ with ⟨y, -, h1, h2⟩
    exact Set.disjoint_left.mp hdisj_cl (subset_closure h1) (subset_closure h2)
  have hmc_euc : ∃ ν, HasMeanCurvature Ω ν (fun _ ↦ (n : ℝ)) := by
    simpa [div_one] using hasMeanCurvature_union_of_disjoint_closure isOpen_ball isOpen_ball
      hdisj_cl (hasMeanCurvature_ball n c₁ one_pos) (hasMeanCurvature_ball n c₂ one_pos)
  rcases hmc_euc with ⟨ν, hν⟩
  have hnot_wulff : ¬ IsWulffShape (norm : Euc[n + 1] → ℝ) (closure Ω) := by
    rw [isWulffShape_iff]
    rintro ⟨x₀, t, -, hEq⟩
    have hconv : Convex ℝ (closure Ω) :=
      hEq.symm ▸ convex_wulffShape isAnisotropicNorm_norm x₀ t
    have hc₁_mem : c₁ ∈ closure Ω := subset_closure (Or.inl (Metric.mem_ball_self one_pos))
    have hc₂_mem : c₂ ∈ closure Ω := subset_closure (Or.inr (Metric.mem_ball_self one_pos))
    have h0_mem : (0 : Euc[n + 1]) ∈ closure Ω := by
      have hmid := hconv hc₁_mem hc₂_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      rwa [show (1 / 2 : ℝ) • c₁ + (1 / 2 : ℝ) • c₂ = (0 : Euc[n + 1]) by
        dsimp [c₁, c₂]; module] at hmid
    rw [show closure Ω = Metric.closedBall c₁ 1 ∪ Metric.closedBall c₂ 1 by
      dsimp [Ω]; rw [closure_union, closure_ball _ one_ne_zero, closure_ball _ one_ne_zero]]
      at h0_mem
    rcases h0_mem with h01 | h02
    · rw [Metric.mem_closedBall, dist_zero_left, norm_smul, Real.norm_eq_abs,
        abs_of_neg (neg_lt_zero.mpr hR_pos), he₀, mul_one] at h01
      linarith
    · rw [Metric.mem_closedBall, dist_zero_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hR_pos, he₀, mul_one] at h02
      linarith
  exact ⟨hc2, hnot_conn, isAnisotropicNorm_norm, isUniformlyConvexSq_norm,
    ⟨ν, hasAnisotropicMeanCurvature_norm_iff.mpr hν⟩,
    ⟨(n : ℝ), Nat.cast_pos.mpr hn, fun _ _ ↦ rfl⟩, hnot_wulff⟩

/-- Boundedness sharpness for `nonlocal_alexandrov`: on `ℝ²`, the open upper half-space
`H := {x : ℝ² | 0 < x 0}` is open, nonempty, has a global smooth `γ`-Hölder defining function, and
has constant normalized nonlocal mean curvature `0` along `frontier H`, yet `H` is not a Euclidean
ball. -/
theorem not_nonlocal_alexandrov_without_boundedness (s γ : ℝ) :
    let H : Set Euc[2] := {x : Euc[2] | 0 < x 0}
    IsOpen H ∧ H.Nonempty ∧ ¬ Bornology.IsBounded H ∧
      (∀ x ∈ frontier H, ∃ U, IsOpen U ∧ x ∈ U ∧ ∃ φ : Euc[2] → ℝ,
        ContDiffOn ℝ 1 φ U ∧ (∀ y ∈ U, y ∈ H ↔ φ y < 0) ∧
        (∀ y ∈ U, y ∈ frontier H ↔ φ y = 0) ∧ gradient φ x ≠ 0 ∧
        ∃ M ≥ 0, ∀ y ∈ U, ∀ z ∈ U, ‖gradient φ y - gradient φ z‖ ≤ M * ‖y - z‖ ^ γ) ∧
      (∃ H₀ : ℝ, ∀ p ∈ frontier H, HasNonlocalMeanCurvature 2 s H p H₀) ∧
      ¬ ∃ (c : Euc[2]) (r : ℝ), 0 < r ∧ H = Metric.ball c r := by
  intro H
  have hopen : IsOpen H := isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous
  have hne : H.Nonempty := ⟨e[(0 : Fin 2)], by simp [H]⟩
  have hcl : closure H = {x : Euc[2] | 0 ≤ x 0} := by
    refine Subset.antisymm
      (closure_minimal (fun x (hx : 0 < x 0) ↦ (hx.le : 0 ≤ x 0))
        (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous))
      fun x hx ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
    refine ⟨x + (ε / 2) • e[(0 : Fin 2)], ?_, ?_⟩
    · have hx0 : 0 ≤ x 0 := hx
      change 0 < x 0 + (ε / 2) * 1; linarith
    · rw [dist_eq_norm, show x - (x + (ε / 2) • e[(0 : Fin 2)]) = -(ε / 2) • e[(0 : Fin 2)] by
        module, norm_smul, PiLp.norm_single, Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one,
        abs_neg, abs_of_pos (half_pos hε)]
      linarith
  have hfr : frontier H = {x : Euc[2] | x 0 = 0} := by
    ext x
    simp only [frontier, hopen.interior_eq, hcl, Set.mem_sdiff, Set.mem_ofPred_eq, not_lt, H]
    exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩
  have hnot_bdd : ¬ Bornology.IsBounded H := fun hbdd ↦ by
    rcases hbdd.subset_closedBall (0 : Euc[2]) with ⟨R, hR⟩
    have hmem : (|R| + 1) • e[(0 : Fin 2)] ∈ H := by
      change 0 < (|R| + 1) * 1; positivity
    have hb := hR hmem
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, PiLp.norm_single, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_one, mul_one, abs_of_pos (by positivity)] at hb
    linarith [le_abs_self R]
  let φ : Euc[2] → ℝ := fun y ↦ -y 0
  have hgradφ : ∀ y : Euc[2], gradient φ y = -e[(0 : Fin 2)] := fun y ↦ by
    refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
    have hd : HasFDerivAt φ (-(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.neg
    convert hd using 1; ext v
    simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
  have hreg : ∀ x ∈ frontier H, ∃ U, IsOpen U ∧ x ∈ U ∧ ∃ ψ : Euc[2] → ℝ,
      ContDiffOn ℝ 1 ψ U ∧ (∀ y ∈ U, y ∈ H ↔ ψ y < 0) ∧
      (∀ y ∈ U, y ∈ frontier H ↔ ψ y = 0) ∧ gradient ψ x ≠ 0 ∧
      ∃ M ≥ 0, ∀ y ∈ U, ∀ z ∈ U, ‖gradient ψ y - gradient ψ z‖ ≤ M * ‖y - z‖ ^ γ := by
    intro x _
    refine ⟨univ, isOpen_univ, mem_univ x, φ,
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.neg.contDiffOn,
      fun y _ ↦ by simp [H, φ], fun y _ ↦ by simp [hfr, φ], ?_,
      0, le_rfl, fun y _ z _ ↦ by simp [hgradφ]⟩
    rw [hgradφ x]; intro h0
    have h1 : (-e[(0 : Fin 2)]) 0 = 0 := congrArg (· 0) h0
    simp at h1
  have hmc : ∀ p ∈ frontier H, HasNonlocalMeanCurvature 2 s H p 0 := fun p hp ↦ by
    have hp0 : p 0 = 0 := by rwa [hfr] at hp
    let T : Euc[2] ≃ᵢ Euc[2] := IsometryEquiv.addRight p
    have himg : T '' H = H := by
      ext y; simp only [T, IsometryEquiv.addRight_apply, Set.mem_image, H, Set.mem_ofPred_eq]
      refine ⟨?_, fun hy ↦ ⟨y - p, by simp [hp0, hy], sub_add_cancel y p⟩⟩
      rintro ⟨z, hz, rfl⟩; simpa [hp0] using hz
    have hT0 : T 0 = p := by simp [T]
    rw [← himg, ← hT0, hasNonlocalMeanCurvature_isometry]
    exact hasNonlocalMeanCurvature_halfSpace_zero s
  refine ⟨hopen, hne, hnot_bdd, hreg, ⟨0, hmc⟩, ?_⟩
  rintro ⟨c, r, -, hEq⟩
  exact hnot_bdd (hEq ▸ Metric.isBounded_ball)

/-- For every center `x₀ ∈ ℝ²` and positive radius `t > 0`, the open Wulff ellipsoid
`openEllipsoidWulff x₀ t` of `anisotropicEllipsoidNorm` is genuinely non-Euclidean: it is not an
open Euclidean ball. -/
theorem not_isOpenBall_openEllipsoidWulff
    (x₀ : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 0 < t) :
    ¬ IsOpenBall (openEllipsoidWulff x₀ t) := by
  rw [isOpenBall_iff]
  rintro ⟨c, r, hr, hEq⟩
  have hcl : wulffShape anisotropicEllipsoidNorm x₀ t = Metric.closedBall c r := by
    rw [← closure_openEllipsoidWulff x₀ ht, hEq, closure_ball c hr.ne']
  have he₀ : ‖e[(0 : Fin 2)]‖ = 1 := by simp [PiLp.norm_single]
  have he₁ : ‖e[(1 : Fin 2)]‖ = 1 := by simp [PiLp.norm_single]
  have hp_plus : c + r • e[(0 : Fin 2)] ∈ wulffShape anisotropicEllipsoidNorm x₀ t := by
    rw [hcl, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos hr, he₀, mul_one]
  have hp_minus : c - r • e[(0 : Fin 2)] ∈ wulffShape anisotropicEllipsoidNorm x₀ t := by
    rw [hcl, Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_pos hr, he₀, mul_one]
  have hcoord0_le : ∀ y ∈ wulffShape anisotropicEllipsoidNorm x₀ t, |y 0 - x₀ 0| ≤ t :=
    fun y hy ↦ by
      rw [mem_wulffShape, dualNorm_anisotropicEllipsoidNorm] at hy
      have hsq : ((y - x₀) 0) ^ 2 + ((y - x₀) 1) ^ 2 / 4 ≤ t ^ 2 := by
        have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hy 2
        rwa [Real.sq_sqrt (by positivity)] at h1
      have h0sq : (y 0 - x₀ 0) ^ 2 ≤ t ^ 2 := by
        have hsub : (y - x₀) 0 = y 0 - x₀ 0 := rfl
        rw [← hsub]; nlinarith [sq_nonneg ((y - x₀) 1)]
      exact abs_le.mpr (abs_le_of_sq_le_sq' h0sq ht.le)
  have hb_plus := (abs_le.mp (hcoord0_le _ hp_plus)).2
  have hb_minus := (abs_le.mp (hcoord0_le _ hp_minus)).1
  have hr_le_t : r ≤ t := by
    have hc1 : (c + r • e[(0 : Fin 2)]) 0 = c 0 + r := by simp
    have hc2 : (c - r • e[(0 : Fin 2)]) 0 = c 0 - r := by simp
    rw [hc1] at hb_plus
    rw [hc2] at hb_minus
    linarith
  let q₁ : Euc[2] := x₀ + (2 * t) • e[(1 : Fin 2)]
  let q₂ : Euc[2] := x₀ - (2 * t) • e[(1 : Fin 2)]
  have hq₁_mem : q₁ ∈ Metric.closedBall c r := by
    rw [← hcl, mem_wulffShape, dualNorm_anisotropicEllipsoidNorm]
    have h0 : (q₁ - x₀) 0 = 0 := by simp [q₁]
    have h1 : (q₁ - x₀) 1 = 2 * t := by simp [q₁]
    rw [h0, h1, show (0 : ℝ) ^ 2 + (2 * t) ^ 2 / 4 = t ^ 2 by ring, Real.sqrt_sq ht.le]
  have hq₂_mem : q₂ ∈ Metric.closedBall c r := by
    rw [← hcl, mem_wulffShape, dualNorm_anisotropicEllipsoidNorm]
    have h0 : (q₂ - x₀) 0 = 0 := by simp [q₂]
    have h1 : (q₂ - x₀) 1 = -(2 * t) := by simp [q₂]
    rw [h0, h1, show (0 : ℝ) ^ 2 + (-(2 * t)) ^ 2 / 4 = t ^ 2 by ring, Real.sqrt_sq ht.le]
  have hq_dist : dist q₁ q₂ = 4 * t := by
    rw [dist_eq_norm, show q₁ - q₂ = (4 * t) • e[(1 : Fin 2)] by dsimp [q₁, q₂]; module,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), he₁, mul_one]
  have htri := dist_triangle q₁ c q₂
  rw [dist_comm c q₂, hq_dist] at htri
  linarith [Metric.mem_closedBall.mp hq₁_mem, Metric.mem_closedBall.mp hq₂_mem]

/-- Joint intended-domain non-vacuity witness for `anisotropic_alexandrov`: for every center
`x₀ ∈ ℝ²` and radius `t > 0`, `openEllipsoidWulff x₀ t` satisfies all hypotheses of
`anisotropic_alexandrov` with respect to `anisotropicEllipsoidNorm` (`IsAnisotropicNorm`,
`IsUniformlyConvexSq`, `IsC2BoundedDomain 1`, and constant anisotropic mean curvature `t⁻¹`),
satisfies `closure (openEllipsoidWulff x₀ t) = wulffShape anisotropicEllipsoidNorm x₀ t`, and is
not a Euclidean open ball. -/
private theorem openEllipsoidWulff_anisotropic_witness
    (x₀ : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 0 < t) :
    IsAnisotropicNorm anisotropicEllipsoidNorm ∧
      IsUniformlyConvexSq anisotropicEllipsoidNorm ∧
      IsC2BoundedDomain 1 (openEllipsoidWulff x₀ t) ∧
      (∃ ν, HasAnisotropicMeanCurvature 1 anisotropicEllipsoidNorm
        (openEllipsoidWulff x₀ t) ν (fun _ ↦ t⁻¹)) ∧
      (∃ c : ℝ, ∀ x ∈ frontier (openEllipsoidWulff x₀ t),
        (fun _ : EuclideanSpace ℝ (Fin 2) ↦ t⁻¹) x = c) ∧
      openEllipsoidWulff x₀ t =
        {y | dualNorm anisotropicEllipsoidNorm (y - x₀) < t} ∧
      closure (openEllipsoidWulff x₀ t) =
        wulffShape anisotropicEllipsoidNorm x₀ t ∧
      ¬ IsOpenBall (openEllipsoidWulff x₀ t) :=
  ⟨isAnisotropicNorm_anisotropicEllipsoidNorm,
    isUniformlyConvexSq_anisotropicEllipsoidNorm,
    isC2BoundedDomain_openEllipsoidWulff x₀ ht,
    by simpa [one_div] using exists_hasAnisotropicMeanCurvature_openEllipsoidWulff x₀ ht,
    ⟨t⁻¹, fun _ _ ↦ rfl⟩,
    openEllipsoidWulff_def x₀ t,
    closure_openEllipsoidWulff x₀ ht,
    not_isOpenBall_openEllipsoidWulff x₀ ht⟩

/-- Joint intended-domain non-vacuity witness for `nonlocal_alexandrov`: for every `2 ≤ n`,
`s ∈ (0, 1 / 2)`, `γ ∈ [2s, 1)`, center `c ∈ ℝ^n`, and radius `r > 0`, `Metric.ball c r` satisfies
both `IsC1HolderBoundedOpen n γ (Metric.ball c r)` and positive constant normalized nonlocal mean
curvature along `frontier (Metric.ball c r)`. -/
private theorem ball_nonlocal_alexandrov_witness {n : ℕ} (hn : 2 ≤ n)
    {s γ : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hγ : γ ∈ Set.Ico (2 * s) 1)
    (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    IsC1HolderBoundedOpen n γ (Metric.ball c r) ∧
      ∃ H₀ > 0, ∀ p ∈ frontier (Metric.ball c r),
        HasNonlocalMeanCurvature n s (Metric.ball c r) p H₀ :=
  ⟨isC1HolderBoundedOpen_ball n c hr ⟨by linarith [hs.1, hγ.1], hγ.2⟩,
    exists_hasNonlocalMeanCurvature_ball hn hs.1 hs.2 c hr⟩

/-! ### 3. Anisotropic Alexandrov Wulff Rigidity and Nonlocal Alexandrov Sphere Rigidity -/

/-- **Anisotropic Alexandrov Wulff Rigidity** (He–Li–Ma–Ge 2009, *Indiana Univ. Math. J.* 58,
853–868; Bianchini–Ciraolo–Salani 2016, *Calc. Var. Partial Differential Equations* 55, Art. 84):
for `1 ≤ n`, any anisotropic norm `F : ℝ^{n+1} → ℝ` that is `C^2` away from `0` with uniformly
convex `1 / 2 * F ^ 2`, and any connected `C^2` bounded domain `Ω ⊆ ℝ^{n+1}` with constant
anisotropic mean curvature `HF` on `frontier Ω`, there exist `x₀ ∈ ℝ^{n+1}` and `t > 0` such that
`Ω = {x | dualNorm F (x - x₀) < t}` and `closure Ω = wulffShape F x₀ t`. -/
theorem anisotropic_alexandrov {n : ℕ} (hn : 1 ≤ n)
    {F : Euc[n + 1] → ℝ} (hF : IsAnisotropicNorm F) (hconv : IsUniformlyConvexSq F)
    {Ω : Set Euc[n + 1]} (hΩ : IsC2BoundedDomain n Ω)
    {ν : Euc[n + 1] → Euc[n + 1]} {HF : Euc[n + 1] → ℝ}
    (hMC : HasAnisotropicMeanCurvature n F Ω ν HF)
    (hconst : ∃ c : ℝ, ∀ x ∈ frontier Ω, HF x = c) :
    ∃ (x₀ : Euc[n + 1]) (t : ℝ),
      0 < t ∧ Ω = {x | dualNorm F (x - x₀) < t} ∧ closure Ω = wulffShape F x₀ t :=
  anisotropic_alexandrov_core hn hF hconv hΩ hMC hconst

/-- **Nonlocal Alexandrov Sphere Rigidity** (Ciraolo–Figalli–Maggi–Novaga 2018, *J. Reine Angew.
Math.* 741, 275–294; Cabré–Fall–Solà-Morales–Weth 2018, *J. Reine Angew. Math.* 745, 253–280):
for `2 ≤ n`, `s ∈ (0, 1 / 2)`, and `γ ∈ [2s, 1)`, any `C^{1, γ}` bounded nonempty open set
`Ω ⊆ ℝ^n` (with no connectedness hypothesis on `Ω`) whose normalized nonlocal mean curvature takes
a constant value `H₀` at every `p ∈ frontier Ω` is a single open Euclidean ball of positive
radius. -/
megatheorem nonlocal_alexandrov {n : ℕ} (hn : 2 ≤ n)
    {s γ : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hγ : γ ∈ Set.Ico (2 * s) 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC1HolderBoundedOpen n γ Ω)
    (hconst : ∃ H₀ : ℝ, ∀ p ∈ frontier Ω, HasNonlocalMeanCurvature n s Ω p H₀) :
    ∃ (c : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r ∧ Ω = Metric.ball c r

/-! ### 4. Consequences Across Anisotropic and Nonlocal Settings -/

/-- Direct `IsWulffShape` form of anisotropic Alexandrov Wulff rigidity: the closure of any
connected `C^2` bounded domain `Ω ⊆ ℝ^{n+1}` (`1 ≤ n`) with constant anisotropic mean curvature for
a uniformly convex anisotropic norm `F` is a Wulff shape of `F`. -/
theorem anisotropic_alexandrov_isWulffShape {n : ℕ} (hn : 1 ≤ n)
    {F : Euc[n + 1] → ℝ} (hF : IsAnisotropicNorm F) (hconv : IsUniformlyConvexSq F)
    {Ω : Set Euc[n + 1]} (hΩ : IsC2BoundedDomain n Ω)
    {ν : Euc[n + 1] → Euc[n + 1]} {HF : Euc[n + 1] → ℝ}
    (hMC : HasAnisotropicMeanCurvature n F Ω ν HF)
    (hconst : ∃ c : ℝ, ∀ x ∈ frontier Ω, HF x = c) :
    IsWulffShape F (closure Ω) := by
  rcases anisotropic_alexandrov hn hF hconv hΩ hMC hconst with ⟨x₀, t, ht, -, hcl⟩
  exact (isWulffShape_iff F (closure Ω)).mpr ⟨x₀, t, ht, hcl⟩

/-- Spherical-boundary form of normalized nonlocal Alexandrov rigidity at critical regularity
`γ = 2 * s`: for `2 ≤ n` and `s ∈ (0, 1 / 2)`, every `C^{1, 2s}` bounded nonempty open set
`Ω ⊆ ℝ^n` with constant normalized nonlocal mean curvature on `frontier Ω` has boundary equal to a
Euclidean sphere of positive radius. -/
@[megatheorem_corollary]
theorem nonlocal_alexandrov_frontier_eq_sphere {n : ℕ} (hn : 2 ≤ n)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC1HolderBoundedOpen n (2 * s) Ω)
    (hconst : ∃ H₀ : ℝ, ∀ p ∈ frontier Ω, HasNonlocalMeanCurvature n s Ω p H₀) :
    ∃ (c : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r ∧ frontier Ω = Metric.sphere c r := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  rcases nonlocal_alexandrov hn hs ⟨le_rfl, by linarith [hs.2]⟩ hΩ hconst with ⟨c, r, hr, rfl⟩
  exact ⟨c, r, hr, frontier_ball c hr.ne'⟩

/-- `IsSphere` boundary form of normalized nonlocal Alexandrov rigidity at critical regularity
`γ = 2 * s` on `ℝ^{n+1}` (`1 ≤ n`): every `C^{1, 2s}` bounded nonempty open set `Ω ⊆ ℝ^{n+1}`
(`s ∈ (0, 1 / 2)`) with constant normalized nonlocal mean curvature on `frontier Ω` satisfies
`IsSphere (frontier Ω)`. -/
@[megatheorem_corollary]
theorem nonlocal_alexandrov_frontier_isSphere {n : ℕ} (hn : 1 ≤ n)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Ω : Set Euc[n + 1]} (hΩ : IsC1HolderBoundedOpen (n + 1) (2 * s) Ω)
    (hconst : ∃ H₀ : ℝ, ∀ p ∈ frontier Ω, HasNonlocalMeanCurvature (n + 1) s Ω p H₀) :
    IsSphere (frontier Ω) := by
  rcases nonlocal_alexandrov_frontier_eq_sphere (by omega) hs hΩ hconst with ⟨c, r, hr, hfr⟩
  exact (isSphere_iff (frontier Ω)).mpr ⟨c, r, hr, hfr⟩

/-- Exact characterization of open Euclidean balls among `C^{1, γ}` bounded nonempty open sets in
`ℝ^n` (`2 ≤ n`, `s ∈ (0, 1 / 2)`, `γ ∈ [2s, 1)`) by constancy of normalized nonlocal mean curvature
along the boundary. -/
@[megatheorem_corollary]
theorem const_nonlocalMeanCurvature_iff_eq_ball {n : ℕ} (hn : 2 ≤ n)
    {s γ : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hγ : γ ∈ Set.Ico (2 * s) 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC1HolderBoundedOpen n γ Ω) :
    (∃ H₀ : ℝ, ∀ p ∈ frontier Ω, HasNonlocalMeanCurvature n s Ω p H₀) ↔
      ∃ (c : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r ∧ Ω = Metric.ball c r := by
  refine ⟨nonlocal_alexandrov hn hs hγ hΩ, ?_⟩
  rintro ⟨c, r, hr, rfl⟩
  rcases exists_hasNonlocalMeanCurvature_ball hn hs.1 hs.2 c hr with ⟨H₀, -, hH₀⟩
  exact ⟨H₀, hH₀⟩

/-- **Unnormalized Nonlocal Alexandrov Rigidity Across All Dimensions `n ≥ 1`**: for every `1 ≤ n`,
`s ∈ (0, 1 / 2)`, and `γ ∈ [2s, 1)`, any `C^{1, γ}` bounded nonempty open set `Ω ⊆ ℝ^n` (with no
connectedness hypothesis) having constant unnormalized nonlocal mean curvature on `frontier Ω` is a
single open Euclidean ball of positive radius (`n = 1` via
`nonlocal_alexandrov_unnorm_dim_one_general`, `2 ≤ n` via `nonlocal_alexandrov`). -/
@[megatheorem_corollary]
theorem nonlocal_alexandrov_unnorm {n : ℕ} (hn : 1 ≤ n)
    {s γ : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hγ : γ ∈ Set.Ico (2 * s) 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC1HolderBoundedOpen n γ Ω)
    (hconst : ∃ c₀ : ℝ, ∀ p ∈ frontier Ω, HasNonlocalMeanCurvatureUnnorm n s Ω p c₀) :
    ∃ (c : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r ∧ Ω = Metric.ball c r := by
  rcases eq_or_lt_of_le hn with h1 | hn2
  · rcases h1.symm with rfl
    exact nonlocal_alexandrov_unnorm_dim_one_general hs ⟨by linarith [hs.1, hγ.1], hγ.2⟩ hΩ hconst
  · rcases hconst with ⟨c₀, hc₀⟩
    have harea : 0 < unitSphereArea (n - 2) := unitSphereArea_pos (n - 2)
    refine nonlocal_alexandrov hn2 hs hγ hΩ ⟨(unitSphereArea (n - 2))⁻¹ * c₀, fun p hp ↦ ?_⟩
    rw [hasNonlocalMeanCurvature_iff_unnorm, mul_inv_cancel_left₀ harea.ne']
    exact hc₀ p hp

/-- Spherical-boundary form of unnormalized nonlocal Alexandrov rigidity at critical regularity
`γ = 2 * s` for all dimensions `1 ≤ n`: every `C^{1, 2s}` bounded nonempty open set `Ω ⊆ ℝ^n`
(`s ∈ (0, 1 / 2)`) with constant unnormalized nonlocal mean curvature on `frontier Ω` has boundary
equal to a Euclidean sphere of positive radius. -/
@[megatheorem_corollary]
theorem nonlocal_alexandrov_unnorm_frontier_eq_sphere {n : ℕ} (hn : 1 ≤ n)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC1HolderBoundedOpen n (2 * s) Ω)
    (hconst : ∃ c₀ : ℝ, ∀ p ∈ frontier Ω, HasNonlocalMeanCurvatureUnnorm n s Ω p c₀) :
    ∃ (c : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r ∧ frontier Ω = Metric.sphere c r := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  rcases nonlocal_alexandrov_unnorm hn hs ⟨le_rfl, by linarith [hs.2]⟩ hΩ hconst with
    ⟨c, r, hr, rfl⟩
  exact ⟨c, r, hr, frontier_ball c hr.ne'⟩

/-- `IsSphere` boundary form of unnormalized nonlocal Alexandrov rigidity at critical regularity
`γ = 2 * s` across all dimensions `ℝ^{n+1}` (`n : ℕ`): every `C^{1, 2s}` bounded nonempty open set
`Ω ⊆ ℝ^{n+1}` (`s ∈ (0, 1 / 2)`) with constant unnormalized nonlocal mean curvature on
`frontier Ω` satisfies `IsSphere (frontier Ω)`. -/
@[megatheorem_corollary]
theorem nonlocal_alexandrov_unnorm_frontier_isSphere {n : ℕ}
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Ω : Set Euc[n + 1]} (hΩ : IsC1HolderBoundedOpen (n + 1) (2 * s) Ω)
    (hconst : ∃ c₀ : ℝ, ∀ p ∈ frontier Ω, HasNonlocalMeanCurvatureUnnorm (n + 1) s Ω p c₀) :
    IsSphere (frontier Ω) := by
  rcases nonlocal_alexandrov_unnorm_frontier_eq_sphere (Nat.succ_pos n) hs hΩ hconst with
    ⟨c, r, hr, hfr⟩
  exact (isSphere_iff (frontier Ω)).mpr ⟨c, r, hr, hfr⟩

/-- Exact characterization of open Euclidean balls among `C^{1, γ}` bounded nonempty open sets in
`ℝ^n` across all dimensions `1 ≤ n` (`s ∈ (0, 1 / 2)`, `γ ∈ [2s, 1)`) by constancy of unnormalized
nonlocal mean curvature along the boundary. -/
@[megatheorem_corollary]
theorem const_nonlocalMeanCurvatureUnnorm_iff_eq_ball {n : ℕ} (hn : 1 ≤ n)
    {s γ : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hγ : γ ∈ Set.Ico (2 * s) 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC1HolderBoundedOpen n γ Ω) :
    (∃ c₀ : ℝ, ∀ p ∈ frontier Ω, HasNonlocalMeanCurvatureUnnorm n s Ω p c₀) ↔
      ∃ (c : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r ∧ Ω = Metric.ball c r := by
  refine ⟨nonlocal_alexandrov_unnorm hn hs hγ hΩ, ?_⟩
  rintro ⟨c, r, hr, rfl⟩
  rcases exists_hasNonlocalMeanCurvatureUnnorm_ball hn hs.1 hs.2 c hr with ⟨c₀, -, hc₀⟩
  exact ⟨c₀, hc₀⟩

end PaperLib.HypersurfaceRigidity
