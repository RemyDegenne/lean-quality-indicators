/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.EvansKrylovBoundary
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.LinearFourthSchauder

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic

/-!
# Boundary Trace, Exact Jacobi Identity, Inverse-Hessian Coefficients, and Inhomogeneous `C^{3,α}`

This module provides the four (under standard Lean axioms) ingredients for bootstrapping classical
`C^{2,γ}` solutions
of `mongeAmpereDet u = g` to `C^{4,α}` without difference quotients:

1. **Boundary tangential trace** (`eq_on_frontier_fderiv_shift`): for any global domain-preserving
   shift family `S : DomainShiftFamily m Ω` and `C¹(closure Ω)` maps `u, φ` agreeing on
   `frontier Ω`, `D1u z (S.X z) = D1φ z (S.X z)` for all `z ∈ frontier Ω`.
2. **Exact Jacobi identity** (`mongeAmpere_jacobi_identity`): for a `C³` solution `u` of
   `mongeAmpereDet u = g > 0` (`g ∈ C¹(Ω)`) and a `C²` vector field `X`,
   `∑_{i,j} (D²u)⁻¹_{ij} ∂_{ij}(Du · X) = ∂_X(log g) + 2 div(X) + ∑_{i,j} (D²u)⁻¹_{ij} Du(∂_{ij} X)`
   with all third derivatives of `u` and derivatives of `(D²u)⁻¹` cancelling identically.
3. **Weak maximum principle identification** (`eq_of_nonDivOpCLM_eq_and_eqOn_frontier`): identifies
   a classical `C²(Ω) ∩ C(closure Ω)` solution with the unique `DomainCkHolderSpace 2 α` solution
   produced by `GlobalSchauder.existsUnique_nonDivOpCLM_dirichlet`.
4. **Inverse-Hessian `EllipticCoeffs` package** (`inverseHessianCoeffs`) and **`LocalCkHolder`**
   bound (`localCkHolder_inverseHessian`), using spectral bounds and the resolvent identity
   `A⁻¹ - B⁻¹ = A⁻¹ * (B - A) * B⁻¹`.
5. **Inhomogeneous `C^{2,α} → C^{3,α}` Schauder regularity** (`exists_c3alpha_of_c2alpha`),
   wrapping `LinearHigherSchauder.exists_c3alpha_of_c2alpha_zero`.
-/

public section

noncomputable section

open PaperLib.PDE (DomainCkHolderSpace IsUniformlyConvexDomainOfClass dense_open_in_closure
  det_mongeAmpereHessian exists_c3alpha_of_c2alpha_zero mongeAmpereDet mongeAmpereHessian
  mongeAmpereHessian_apply mongeAmpereHessian_isSymm)
open Filter InnerProductSpace Matrix Metric Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace TauCeti.PDE

open PaperLib.Analysis.PDE.MongeAmpere

/-! ## Section 1: Boundary tangential trace along a `DomainShiftFamily` -/

section BoundaryTrace

/-- Along any global domain-preserving shift family `S : DomainShiftFamily m Ω`, if `u` and `φ`
are continuous on `closure Ω`, differentiable on `Ω`, agree on `frontier Ω`, and have continuous
gradient extensions `D1u, D1φ` on `closure Ω`, then `D1u z (S.X z) = D1φ z (S.X z)` for every
`z ∈ frontier Ω`. -/
theorem eq_on_frontier_fderiv_shift {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    (S : DomainShiftFamily m Ω)
    {u φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {D1u D1φ : EuclideanSpace ℝ (Fin (m + 1)) → (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)}
    (hu_cont : ContinuousOn u (closure Ω)) (hφ_cont : ContinuousOn φ (closure Ω))
    (hD1u_c : ContinuousOn D1u (closure Ω)) (hD1u_eq : ∀ x ∈ Ω, D1u x = fderiv ℝ u x)
    (hD1φ_c : ContinuousOn D1φ (closure Ω)) (hD1φ_eq : ∀ x ∈ Ω, D1φ x = fderiv ℝ φ x)
    (hu_diff : DifferentiableOn ℝ u Ω) (hφ_diff : DifferentiableOn ℝ φ Ω)
    (hbdry : EqOn u φ (frontier Ω)) :
    ∀ z ∈ frontier Ω, D1u z (S.X z) = D1φ z (S.X z) := by
  intro z hz
  let w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun y ↦ u y - φ y
  let Dw : EuclideanSpace ℝ (Fin (m + 1)) → (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) :=
    fun y ↦ D1u y - D1φ y
  have hw_cont : ContinuousOn w (closure Ω) := hu_cont.sub hφ_cont
  have hDw_cont : ContinuousOn Dw (closure Ω) := hD1u_c.sub hD1φ_c
  have hw_zero : ∀ y ∈ frontier Ω, w y = 0 := fun y hy ↦ sub_eq_zero.2 (hbdry hy)
  have hDw_eq : ∀ y ∈ Ω, HasFDerivAt w (Dw y) y := fun y hy ↦ by
    have hu_y : HasFDerivAt u (D1u y) y := by
      rw [hD1u_eq y hy]
      exact (hu_diff.differentiableAt (hΩ_open.mem_nhds hy)).hasFDerivAt
    have hφ_y : HasFDerivAt φ (D1φ y) y := by
      rw [hD1φ_eq y hy]
      exact (hφ_diff.differentiableAt (hΩ_open.mem_nhds hy)).hasFDerivAt
    exact hu_y.sub hφ_y
  let F : ℝ × EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun p ↦ S.Ψ p.1 p.2
  have hU_open : IsOpen (Ioo (-2 * S.h0) (2 * S.h0) ×ˢ
      (univ : Set (EuclideanSpace ℝ (Fin (m + 1))))) :=
    isOpen_Ioo.prod isOpen_univ
  have hF_cd : ContDiffOn ℝ 5 F (Ioo (-2 * S.h0) (2 * S.h0) ×ˢ univ) := S.contDiffOn_joint
  have hDF_cont : ContinuousOn (fderiv ℝ F) (Ioo (-2 * S.h0) (2 * S.h0) ×ˢ univ) :=
    (hF_cd.fderiv_of_isOpen (m := 4) hU_open (by norm_num)).continuousOn
  let vel : ℝ × EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun p ↦ fderiv ℝ F p (1, 0)
  have hvel_cont : ContinuousOn vel (Ioo (-2 * S.h0) (2 * S.h0) ×ˢ univ) :=
    (ContinuousLinearMap.apply ℝ _ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (m + 1))))).continuous
      |>.comp_continuousOn hDF_cont
  have hΨ_deriv : ∀ (t : ℝ), t ∈ Ioo (-2 * S.h0) (2 * S.h0) →
      ∀ (y : EuclideanSpace ℝ (Fin (m + 1))),
        HasDerivAt (fun s ↦ S.Ψ s y) (vel (t, y)) t := fun t ht y ↦ by
    have hF_diff : HasFDerivAt F (fderiv ℝ F (t, y)) (t, y) :=
      ((hF_cd.contDiffAt (hU_open.mem_nhds ⟨ht, mem_univ y⟩)).differentiableAt
        (by norm_num)).hasFDerivAt
    have hcurve : HasDerivAt (fun s : ℝ ↦ (s, y)) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (m + 1))))
        t := (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
    exact hF_diff.comp_hasDerivAt t hcurve
  have hvel_zero : ∀ y : EuclideanSpace ℝ (Fin (m + 1)), vel (0, y) = S.X y := fun y ↦ by
    have h0 : (0 : ℝ) ∈ Ioo (-2 * S.h0) (2 * S.h0) := by
      constructor <;> linarith [S.h0_pos]
    exact (hΨ_deriv 0 h0 y).unique (S.hasDerivAt_zero y)
  let I : Set ℝ := Icc (-S.h0) S.h0
  have hI_sub : I ⊆ Ioo (-2 * S.h0) (2 * S.h0) := fun t ht ↦ S.mem_Ioo_of_mem_Icc ht
  let Φ : ℝ × EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun p ↦ Dw (S.Ψ p.1 p.2) (vel p)
  have hΦ_cont : ContinuousOn Φ (I ×ˢ closure Ω) := by
    have hF_c : ContinuousOn F (I ×ˢ closure Ω) :=
      hF_cd.continuousOn.mono (Set.prod_mono hI_sub (subset_univ _))
    have hmaps : MapsTo F (I ×ˢ closure Ω) (closure Ω) :=
      fun p hp ↦ S.mapsTo_closure p.1 hp.1 hp.2
    have hDw_comp : ContinuousOn (fun p ↦ Dw (F p)) (I ×ˢ closure Ω) :=
      hDw_cont.comp hF_c hmaps
    have hvel_c : ContinuousOn vel (I ×ˢ closure Ω) :=
      hvel_cont.mono (Set.prod_mono hI_sub (subset_univ _))
    exact hDw_comp.clm_apply hvel_c
  have h0z : ((0 : ℝ), z) ∈ I ×ˢ closure Ω :=
    ⟨⟨by linarith [S.h0_pos], S.h0_pos.le⟩, frontier_subset_closure hz⟩
  have hΦ_0z : Φ (0, z) = Dw z (S.X z) := by
    simp only [Φ, S.Ψ_zero, hvel_zero]
  suffices hzero : Dw z (S.X z) = 0 by
    have h1 : D1u z (S.X z) - D1φ z (S.X z) = 0 := hzero
    linarith
  suffices hle : ∀ ε > 0, |Dw z (S.X z)| ≤ ε by
    exact abs_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ by
      simpa using hle ε hε) (abs_nonneg _))
  intro ε hε
  have hnhds : {p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) | |Φ p - Φ (0, z)| < ε} ∈
      𝓝[I ×ˢ closure Ω] ((0 : ℝ), z) := by
    have htend := (hΦ_cont (0, z) h0z).tendsto
    have hball : Metric.ball (Φ (0, z)) ε ∈ 𝓝 (Φ (0, z)) := Metric.ball_mem_nhds _ hε
    filter_upwards [htend hball] with p hp
    simpa [Metric.mem_ball, Real.dist_eq] using hp
  rw [Metric.mem_nhdsWithin_iff] at hnhds
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hnhds
  let h : ℝ := min (S.h0 / 2) (δ / 2)
  have hh_pos : 0 < h := lt_min (half_pos S.h0_pos) (half_pos hδ_pos)
  have hh_le_h0 : h ≤ S.h0 := (min_le_left _ _).trans (by linarith [S.h0_pos])
  have hh_lt_δ : h < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos)
  have hbound_x : ∀ x ∈ Ω, dist x z < δ →
      |w (S.Ψ h x) - w x - h * Dw z (S.X z)| ≤ ε * h := by
    intro x hx hxz
    let g : ℝ → ℝ := fun t ↦ w (S.Ψ t x) - t * Dw z (S.X z)
    have hg_deriv : ∀ t ∈ Icc (0 : ℝ) h,
        HasDerivAt g (Φ (t, x) - Dw z (S.X z)) t := fun t ht ↦ by
      have htI : t ∈ I := ⟨by linarith [ht.1, S.h0_pos], ht.2.trans hh_le_h0⟩
      have hΨtx : S.Ψ t x ∈ Ω := S.mapsTo_Ω t htI hx
      have h1 : HasDerivAt (fun s ↦ w (S.Ψ s x)) (Φ (t, x)) t := by
        simpa only [Function.comp_def, Φ] using
          HasFDerivAt.comp_hasDerivAt t (hDw_eq (S.Ψ t x) hΨtx) (hΨ_deriv t (hI_sub htI) x)
      have h2 : HasDerivAt (fun s : ℝ ↦ s * Dw z (S.X z)) (Dw z (S.X z)) t := by
        have h := (hasDerivAt_id' t).mul_const (Dw z (S.X z))
        rwa [one_mul] at h
      exact h1.sub h2
    have hg_bound : ∀ t ∈ Icc (0 : ℝ) h, ‖deriv g t‖ ≤ ε := fun t ht ↦ by
      rw [(hg_deriv t ht).deriv, Real.norm_eq_abs]
      have htI : t ∈ I := ⟨by linarith [ht.1, S.h0_pos], ht.2.trans hh_le_h0⟩
      have hball : (t, x) ∈ Metric.ball ((0 : ℝ), z) δ := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        refine ⟨?_, hxz⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
        exact lt_of_le_of_lt ht.2 hh_lt_δ
      have hlt : |Φ (t, x) - Φ (0, z)| < ε := hδ_sub ⟨hball, ⟨htI, subset_closure hx⟩⟩
      rw [hΦ_0z] at hlt
      exact hlt.le
    have hmvt := (convex_Icc (0 : ℝ) h).norm_image_sub_le_of_norm_deriv_le
      (fun t ht ↦ (hg_deriv t ht).differentiableAt) hg_bound
      (⟨le_rfl, hh_pos.le⟩ : (0 : ℝ) ∈ Icc 0 h) (⟨hh_pos.le, le_rfl⟩ : h ∈ Icc 0 h)
    have hnorm : ‖g h - g 0‖ = |w (S.Ψ h x) - w x - h * Dw z (S.X z)| := by
      simp only [g, S.Ψ_zero, zero_mul, sub_zero, Real.norm_eq_abs]
      congr 1; ring
    have hdist : ‖h - (0 : ℝ)‖ = h := by rw [sub_zero, Real.norm_eq_abs, abs_of_pos hh_pos]
    rw [hnorm, hdist] at hmvt
    exact hmvt
  have hh_I : h ∈ I := ⟨by linarith [S.h0_pos, hh_pos], hh_le_h0⟩
  have hΨ_cont_h : ContinuousOn (S.Ψ h) (closure Ω) :=
    (S.contDiff_Ψ (S.mem_Ioo_of_mem_Icc hh_I)).continuous.continuousOn
  have hwΨ_tend : Tendsto (fun x ↦ w (S.Ψ h x)) (𝓝[Ω] z) (𝓝 (w (S.Ψ h z))) := by
    have hcont : ContinuousWithinAt (fun x ↦ w (S.Ψ h x)) (closure Ω) z :=
      (hw_cont.comp hΨ_cont_h (S.mapsTo_closure h hh_I)) z (frontier_subset_closure hz)
    exact hcont.tendsto.mono_left (nhdsWithin_mono z subset_closure)
  have hw_tend : Tendsto w (𝓝[Ω] z) (𝓝 (w z)) :=
    (hw_cont z (frontier_subset_closure hz)).tendsto.mono_left (nhdsWithin_mono z subset_closure)
  have hlim : Tendsto (fun x ↦ |w (S.Ψ h x) - w x - h * Dw z (S.X z)|) (𝓝[Ω] z)
      (𝓝 |w (S.Ψ h z) - w z - h * Dw z (S.X z)|) :=
    ((hwΨ_tend.sub hw_tend).sub tendsto_const_nhds).abs
  have hev_le : ∀ᶠ x in 𝓝[Ω] z, |w (S.Ψ h x) - w x - h * Dw z (S.X z)| ≤ ε * h := by
    have hball_mem : Metric.ball z δ ∈ 𝓝[Ω] z :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds z hδ_pos)
    filter_upwards [self_mem_nhdsWithin, hball_mem] with x hxΩ hxball
    exact hbound_x x hxΩ (Metric.mem_ball.1 hxball)
  have hneBot : (𝓝[Ω] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (frontier_subset_closure hz)
  have hle_lim : |w (S.Ψ h z) - w z - h * Dw z (S.X z)| ≤ ε * h :=
    le_of_tendsto hlim hev_le
  rw [hw_zero (S.Ψ h z) (S.mapsTo_frontier h hh_I hz), hw_zero z hz, sub_self, zero_sub,
    abs_neg, abs_mul, abs_of_pos hh_pos] at hle_lim
  nlinarith [hh_pos]

end BoundaryTrace

/-! ## Section 2: Exact Jacobi identity and weak maximum principle identification -/

section JacobiPDE

/-- Second-order directional derivative expansion for `q(y) = fderiv ℝ u y (X y)` on open `Ω`:
`∂_{ij} q(x) = D³u(x)(X x, e_i, e_j) + D²u(x)(e_i, ∂_j X) + D²u(x)(e_j, ∂_i X) + Du(x)(∂_{ij} X)`.
-/
theorem fderiv_fderiv_directional_apply {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hu : ContDiffOn ℝ 3 u Ω)
    {X : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hX : ContDiffOn ℝ 2 X Ω) {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ Ω)
    (i j : Fin (m + 1)) :
    fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y (X y))) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x (X x)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
        (fderiv ℝ X x (EuclideanSpace.single j 1)) +
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single j 1)
        (fderiv ℝ X x (EuclideanSpace.single i 1)) +
      fderiv ℝ u x (fderiv ℝ (fderiv ℝ X) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let q : E → ℝ := fun y ↦ fderiv ℝ u y (X y)
  have hu1 : ContDiffOn ℝ 2 (fderiv ℝ u) Ω := hu.fderiv_of_isOpen (m := 2) hΩ (by norm_num)
  have hu2 : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ u)) Ω :=
    hu1.fderiv_of_isOpen (m := 1) hΩ (by norm_num)
  have hX1 : ContDiffOn ℝ 1 (fderiv ℝ X) Ω := hX.fderiv_of_isOpen (m := 1) hΩ (by norm_num)
  have hq_cd : ContDiffOn ℝ 2 q Ω := hu1.clm_apply hX
  have hq1_cd : ContDiffOn ℝ 1 (fderiv ℝ q) Ω := hq_cd.fderiv_of_isOpen (m := 1) hΩ (by norm_num)
  have hD1u_x : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) x) x :=
    ((hu1.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
  have hD2u_x : HasFDerivAt (fderiv ℝ (fderiv ℝ u)) (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) x :=
    ((hu2.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have hX_x : HasFDerivAt X (fderiv ℝ X x) x :=
    ((hX.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
  have hDX_x : HasFDerivAt (fderiv ℝ X) (fderiv ℝ (fderiv ℝ X) x) x :=
    ((hX1.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have hDq_x : HasFDerivAt (fderiv ℝ q) (fderiv ℝ (fderiv ℝ q) x) x :=
    ((hq1_cd.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  let ei : E := EuclideanSpace.single i 1
  let ej : E := EuclideanSpace.single j 1
  let evjR : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ej
  let evjL : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) := ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) ej
  let evjE : (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E ej
  have hev : (fun y ↦ evjR (fderiv ℝ q y)) =ᶠ[𝓝 x]
      (fun y ↦ evjL (fderiv ℝ (fderiv ℝ u) y) (X y) + fderiv ℝ u y (evjE (fderiv ℝ X y))) := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    have hu1_y : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) y) y :=
      ((hu1.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
    have hX_y : HasFDerivAt X (fderiv ℝ X y) y :=
      ((hX.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
    have hq_y := hu1_y.clm_apply hX_y
    change fderiv ℝ q y ej = fderiv ℝ (fderiv ℝ u) y ej (X y) + fderiv ℝ u y (fderiv ℝ X y ej)
    rw [hq_y.fderiv]
    simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
    ring
  have hd_lhs : HasFDerivAt (fun y ↦ evjR (fderiv ℝ q y))
      (evjR.comp (fderiv ℝ (fderiv ℝ q) x)) x := evjR.hasFDerivAt.comp x hDq_x
  have hd_t1 : HasFDerivAt (fun y ↦ evjL (fderiv ℝ (fderiv ℝ u) y) (X y))
      ((evjL (fderiv ℝ (fderiv ℝ u) x)).comp (fderiv ℝ X x) +
        (evjL.comp (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x)).flip (X x)) x :=
    (evjL.hasFDerivAt.comp x hD2u_x).clm_apply hX_x
  have hd_t2 : HasFDerivAt (fun y ↦ fderiv ℝ u y (evjE (fderiv ℝ X y)))
      ((fderiv ℝ u x).comp (evjE.comp (fderiv ℝ (fderiv ℝ X) x)) +
        (fderiv ℝ (fderiv ℝ u) x).flip (evjE (fderiv ℝ X x))) x :=
    hD1u_x.clm_apply (evjE.hasFDerivAt.comp x hDX_x)
  have hfdeq := hev.fderiv_eq (𝕜 := ℝ)
  rw [hd_lhs.fderiv, (hd_t1.fun_add hd_t2).fderiv] at hfdeq
  have hval := congrArg (fun T : E →L[ℝ] ℝ ↦ T ei) hfdeq
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.apply_apply, evjR, evjL, evjE] at hval
  rw [hval, fderiv_fderiv_fderiv_cycle hΩ hu hx ei ej (X x)]
  ring

/-- Helper: second Fréchet derivative of `y ↦ fderiv ℝ u y v` (fixed `v`) equals
`D³u(x)(v, e_i, e_j)`. -/
private lemma fderiv_fderiv_const_dir_eq {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hu : ContDiffOn ℝ 3 u Ω)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ Ω)
    (v : EuclideanSpace ℝ (Fin (m + 1))) (i j : Fin (m + 1)) :
    fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y v)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x v
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have h := fderiv_fderiv_directional_apply hΩ hu (X := fun _ ↦ v) contDiffOn_const hx i j
  have hX1 : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin (m + 1)) ↦ v) x = 0 := by
    simp
  have hX2 : fderiv ℝ (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin (m + 1)) ↦ v)) x = 0 := by
    have hev : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin (m + 1)) ↦ v) = fun _ ↦ 0 := by
      ext y w; simp
    rw [hev]; simp
  rw [hX1, hX2] at h
  simpa using h

/-- **Exact Jacobi identity for `mongeAmpereDet u = g` along an arbitrary `C²` vector field `X`**:
all third derivatives of `u` and derivatives of `(mongeAmpereHessian u)⁻¹` cancel identically. -/
theorem mongeAmpere_jacobi_identity {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsOpen Ω)
    {u g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {X : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hu : ContDiffOn ℝ 3 u Ω) (hX : ContDiffOn ℝ 2 X Ω)
    (hg : ContDiffOn ℝ 1 g Ω) (hg_pos : ∀ x ∈ Ω, 0 < g x)
    (hdet : ∀ x ∈ Ω, mongeAmpereDet u x = g x)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ Ω) :
    ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      (mongeAmpereHessian u x)⁻¹ i j *
        fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y (X y))) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      fderiv ℝ (fun y ↦ Real.log (g y)) x (X x) +
      2 * ∑ j : Fin (m + 1), fderiv ℝ X x (EuclideanSpace.single j 1) j +
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (mongeAmpereHessian u x)⁻¹ i j *
          fderiv ℝ u x (fderiv ℝ (fderiv ℝ X) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
  let H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := mongeAmpereHessian u x
  have hu2 : ContDiffOn ℝ 2 u Ω := hu.of_le (by norm_num)
  have hH_symm : H.IsSymm := mongeAmpereHessian_isSymm (hu2.contDiffAt (hΩ.mem_nhds hx))
  have hH_det_ne : H.det ≠ 0 := by
    have : H.det = g x := by rw [det_mongeAmpereHessian, hdet x hx]
    rw [this]; exact (hg_pos x hx).ne'
  have hinv_symm : H⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hH_symm.eq]
  have hmul_id : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul H (isUnit_iff_ne_zero.2 hH_det_ne)
  have hbasis : ∀ v : EuclideanSpace ℝ (Fin (m + 1)),
      v = ∑ k : Fin (m + 1), v k • EuclideanSpace.single k (1 : ℝ) := fun v ↦ by
    ext r; simp [Pi.single_apply]
  have hD2_exp : ∀ (a : Fin (m + 1)) (v : EuclideanSpace ℝ (Fin (m + 1))),
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single a 1) v =
        ∑ k : Fin (m + 1), v k * H a k := fun a v ↦ by
    conv_lhs => rw [hbasis v]
    simp only [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [H]
    rw [mongeAmpereHessian_apply]
  have hT1 : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      H⁻¹ i j * fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x (X x)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      fderiv ℝ (fun y ↦ Real.log (g y)) x (X x) := by
    have hlog := mongeAmpere_first_deriv_log_det hΩ hu hg hg_pos hdet hx (X x)
    rw [← hlog]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fderiv_fderiv_const_dir_eq hΩ hu hx (X x) i j]
  have hT2 : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      H⁻¹ i j * fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
        (fderiv ℝ X x (EuclideanSpace.single j 1)) =
      ∑ j : Fin (m + 1), fderiv ℝ X x (EuclideanSpace.single j 1) j := by
    calc ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            H⁻¹ i j * fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
              (fderiv ℝ X x (EuclideanSpace.single j 1))
        = ∑ j : Fin (m + 1), ∑ i : Fin (m + 1),
            H⁻¹ j i * ∑ k : Fin (m + 1),
              (fderiv ℝ X x (EuclideanSpace.single j 1) k) * H i k := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          have hij : H⁻¹ i j = H⁻¹ j i := by
            simpa [Matrix.transpose_apply] using congrFun (congrFun hinv_symm.eq j) i
          rw [hD2_exp i _, hij]
      _ = ∑ j : Fin (m + 1), ∑ k : Fin (m + 1),
            (fderiv ℝ X x (EuclideanSpace.single j 1) k) *
              (∑ i : Fin (m + 1), H⁻¹ j i * H i k) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ j : Fin (m + 1), ∑ k : Fin (m + 1),
            (fderiv ℝ X x (EuclideanSpace.single j 1) k) *
              ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) j k) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          have hjk := congrFun (congrFun hmul_id j) k
          rw [Matrix.mul_apply] at hjk
          rw [hjk]
      _ = ∑ j : Fin (m + 1), fderiv ℝ X x (EuclideanSpace.single j 1) j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [Matrix.one_apply]
  have hT3 : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      H⁻¹ i j * fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single j 1)
        (fderiv ℝ X x (EuclideanSpace.single i 1)) =
      ∑ i : Fin (m + 1), fderiv ℝ X x (EuclideanSpace.single i 1) i := by
    calc ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            H⁻¹ i j * fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single j 1)
              (fderiv ℝ X x (EuclideanSpace.single i 1))
        = ∑ i : Fin (m + 1), ∑ k : Fin (m + 1),
            (fderiv ℝ X x (EuclideanSpace.single i 1) k) *
              (∑ j : Fin (m + 1), H⁻¹ i j * H j k) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp_rw [hD2_exp, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ i : Fin (m + 1), ∑ k : Fin (m + 1),
            (fderiv ℝ X x (EuclideanSpace.single i 1) k) *
              ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i k) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          have hik := congrFun (congrFun hmul_id i) k
          rw [Matrix.mul_apply] at hik
          rw [hik]
      _ = ∑ i : Fin (m + 1), fderiv ℝ X x (EuclideanSpace.single i 1) i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [Matrix.one_apply]
  calc ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          H⁻¹ i j * fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y (X y))) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
      = ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          (H⁻¹ i j * fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x (X x)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
           H⁻¹ i j * fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
              (fderiv ℝ X x (EuclideanSpace.single j 1)) +
           H⁻¹ i j * fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single j 1)
              (fderiv ℝ X x (EuclideanSpace.single i 1)) +
           H⁻¹ i j * fderiv ℝ u x (fderiv ℝ (fderiv ℝ X) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [fderiv_fderiv_directional_apply hΩ hu hX hx i j]
        ring
    _ = (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            H⁻¹ i j * fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x (X x)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            H⁻¹ i j * fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
              (fderiv ℝ X x (EuclideanSpace.single j 1))) +
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            H⁻¹ i j * fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single j 1)
              (fderiv ℝ X x (EuclideanSpace.single i 1))) +
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            H⁻¹ i j * fderiv ℝ u x (fderiv ℝ (fderiv ℝ X) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) := by
        simp only [Finset.sum_add_distrib]
    _ = fderiv ℝ (fun y ↦ Real.log (g y)) x (X x) +
        2 * ∑ j : Fin (m + 1), fderiv ℝ X x (EuclideanSpace.single j 1) j +
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          H⁻¹ i j * fderiv ℝ u x (fderiv ℝ (fderiv ℝ X) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
        rw [hT1, hT2, hT3]; ring

/-- **Weak maximum principle identification**: if `q ∈ C(closure Ω) ∩ C²(Ω)` and
`w ∈ DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ` agree on `frontier Ω` and satisfy the same
principal-part elliptic PDE (`E.b = 0`, `E.c = 0`), then `q = w` everywhere on `closure Ω`. -/
theorem eq_of_nonDivOpCLM_eq_and_eqOn_frontier {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω) {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    (E : EllipticCoeffs m α Ω)
    (hb0 : ∀ x ∈ Ω, E.b x = 0) (hc0 : ∀ x ∈ Ω, E.c x = 0)
    (w : DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ)
    {q : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hq_cont : ContinuousOn q (closure Ω)) (hq_cd : ContDiffOn ℝ 2 q Ω)
    (hbdry : ∀ z (hz : z ∈ frontier Ω), q z = w ⟨z, frontier_subset_closure hz⟩)
    (hpde : ∀ x (hx : x ∈ Ω),
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        E.a x i j * fderiv ℝ (fderiv ℝ q) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        -(nonDivOpCLM hΩ.isBounded hΩ.convex hα hα1 E w ⟨x, subset_closure hx⟩)) :
    ∀ x (hx : x ∈ closure Ω), q x = w ⟨x, hx⟩ := by
  let K : Set (EuclideanSpace ℝ (Fin (m + 1))) := closure Ω
  have hK_cpt : IsCompact K := hΩ.isBounded.isCompact_closure
  have hint_K : interior K = Ω := by
    have hne : (interior Ω).Nonempty := by rw [hΩ.isOpen.interior_eq]; exact hΩ.nonempty
    rw [hΩ.convex.interior_closure_eq_interior_of_nonempty_interior hne, hΩ.isOpen.interior_eq]
  have hfr_K : frontier K = frontier Ω := by
    rw [frontier, closure_closure, hint_K, frontier, hΩ.isOpen.interior_eq]
  let f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ q x - w.toAmbientFun x
  have hf_cont : ContinuousOn f K := hq_cont.sub w.continuousOn_closure
  have hf_cd : ∀ x ∈ interior K, ContDiffAt ℝ 2 f x := fun x hx ↦ by
    have hxΩ : x ∈ Ω := hint_K ▸ hx
    exact (hq_cd.contDiffAt (hΩ.isOpen.mem_nhds hxΩ)).sub
      (w.contDiffOn.contDiffAt (hΩ.isOpen.mem_nhds hxΩ))
  have hf_zero_pde : ∀ x ∈ interior K,
      |∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          E.a x i j * fderiv ℝ (fderiv ℝ f) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ f x (E.b x) - E.c x * f x| ≤ 0 := fun x hx ↦ by
    have hxΩ : x ∈ Ω := hint_K ▸ hx
    have hq_d1 : ContDiffOn ℝ 1 (fderiv ℝ q) Ω :=
      hq_cd.fderiv_of_isOpen (m := 1) hΩ.isOpen (by norm_num)
    have hw_d1 : ContDiffOn ℝ 1 (fderiv ℝ w.toAmbientFun) Ω :=
      w.contDiffOn.fderiv_of_isOpen (m := 1) hΩ.isOpen (by norm_num)
    have hf1_ev : fderiv ℝ f =ᶠ[𝓝 x] fun y ↦ fderiv ℝ q y - fderiv ℝ w.toAmbientFun y := by
      filter_upwards [hΩ.isOpen.mem_nhds hxΩ] with y hy
      exact fderiv_fun_sub
        ((hq_cd.contDiffAt (hΩ.isOpen.mem_nhds hy)).differentiableAt (by norm_num))
        ((w.contDiffOn.contDiffAt (hΩ.isOpen.mem_nhds hy)).differentiableAt (by norm_num))
    have hD2f : fderiv ℝ (fderiv ℝ f) x =
        fderiv ℝ (fderiv ℝ q) x - fderiv ℝ (fderiv ℝ w.toAmbientFun) x := by
      rw [hf1_ev.fderiv_eq]
      exact fderiv_fun_sub
        ((hq_d1.contDiffAt (hΩ.isOpen.mem_nhds hxΩ)).differentiableAt one_ne_zero)
        ((hw_d1.contDiffAt (hΩ.isOpen.mem_nhds hxΩ)).differentiableAt one_ne_zero)
    have hw_pde : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        E.a x i j * fderiv ℝ (fderiv ℝ w.toAmbientFun) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        -(nonDivOpCLM hΩ.isBounded hΩ.convex hα hα1 E w ⟨x, subset_closure hxΩ⟩) := by
      have heq := nonDivOpCLM_apply_mem hΩ.isBounded hΩ.convex hα hα1 E w hxΩ
      rw [hb0 x hxΩ, hc0 x hxΩ, map_zero, zero_mul, add_zero, sub_zero] at heq
      linarith
    rw [hb0 x hxΩ, hc0 x hxΩ, map_zero, zero_mul, add_zero, sub_zero, hD2f]
    have hsum : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        E.a x i j * (fderiv ℝ (fderiv ℝ q) x - fderiv ℝ (fderiv ℝ w.toAmbientFun) x)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = 0 := by
      simp only [_root_.sub_apply, mul_sub, Finset.sum_sub_distrib]
      rw [hpde x hxΩ, hw_pde, sub_self]
    rw [hsum, abs_zero]
  have hf_bdry : ∀ x ∈ frontier K, |f x| ≤ 0 := fun x hx ↦ by
    have hxfr : x ∈ frontier Ω := hfr_K ▸ hx
    simp only [f]
    rw [w.toAmbientFun_of_mem (frontier_subset_closure hxfr), DomainCkHolderSpace.toFun_eq_coe,
      hbdry x hxfr, sub_self, abs_zero]
  have hmp := abs_le_add_of_abs_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le_abs_le_frontier
    (K := K) hK_cpt (a := E.a) (b := E.b) (c := E.c) (f := f)
    (lam := E.lam) (β := (E.M : ℝ)) (M := 0) (F := 0)
    E.lam_pos
    (fun x hx ξ ↦ E.elliptic_lower x (subset_closure (hint_K ▸ hx)) ξ)
    (fun x hx ↦ E.b_bound x (subset_closure (hint_K ▸ hx)))
    (fun x hx ↦ E.c_nonneg x (subset_closure (hint_K ▸ hx)))
    E.M.coe_nonneg le_rfl hf_cont hf_cd hf_zero_pde hf_bdry
  intro x hx
  have h0 := hmp hx
  simp only [mul_zero, zero_div, add_zero] at h0
  have hfx : f x = 0 := abs_nonpos_iff.1 h0
  rw [show f x = q x - w.toAmbientFun x from rfl, w.toAmbientFun_of_mem hx,
    DomainCkHolderSpace.toFun_eq_coe] at hfx
  linarith

end JacobiPDE

/-! ## Section 3: Inverse-Hessian `EllipticCoeffs` package and `LocalCkHolder` bounds -/

section InverseHessian

/-- Resolvent identity `A⁻¹ - B⁻¹ = A⁻¹ * (B - A) * B⁻¹` for invertible matrices. -/
theorem matrix_inv_sub_inv {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    A⁻¹ - B⁻¹ = A⁻¹ * (B - A) * B⁻¹ := by
  have hAA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.2 hA)
  have hBB : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.2 hB)
  calc A⁻¹ - B⁻¹
      = A⁻¹ * (B * B⁻¹) - (A⁻¹ * A) * B⁻¹ := by rw [hBB, hAA, Matrix.mul_one, Matrix.one_mul]
    _ = A⁻¹ * (B - A) * B⁻¹ := by
        rw [mul_sub, sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]

/-- Spectral bounds for the inverse of a symmetric uniformly elliptic matrix `A`:
`lam ^ d ≤ A.det`, `(A⁻¹).IsSymm`, `Lam⁻¹ * ‖ξ‖² ≤ (A⁻¹).toQuadraticForm' ξ ≤ lam⁻¹ * ‖ξ‖²`,
and `|A⁻¹ i j| ≤ lam⁻¹`. -/
theorem matrix_inv_spectral_bounds {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {lam Lam : ℝ} (hlam : 0 < lam) (hA_symm : A.IsSymm)
    (hlow : ∀ ξ : EuclideanSpace ℝ (Fin d), lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    (hupp : ∀ ξ : EuclideanSpace ℝ (Fin d), A.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) :
    lam ^ d ≤ A.det ∧
    (A⁻¹).IsSymm ∧
    (∀ ξ : EuclideanSpace ℝ (Fin d), Lam⁻¹ * ‖ξ‖ ^ 2 ≤ (A⁻¹).toQuadraticForm' ξ) ∧
    (∀ ξ : EuclideanSpace ℝ (Fin d), (A⁻¹).toQuadraticForm' ξ ≤ lam⁻¹ * ‖ξ‖ ^ 2) ∧
    (∀ i j : Fin d, |A⁻¹ i j| ≤ lam⁻¹) := by
  have hA_herm : A.IsHermitian := Matrix.isHermitian_iff_isSymm.2 hA_symm
  let b := hA_herm.eigenvectorBasis
  let μ := hA_herm.eigenvalues
  have hμ_bounds : ∀ i : Fin d, lam ≤ μ i ∧ μ i ≤ Lam := fun i ↦ by
    have hb_norm : ‖b i‖ = 1 := b.orthonormal.1 i
    have hbb : WithLp.ofLp (b i) ⬝ᵥ WithLp.ofLp (b i) = 1 := by
      have := EuclideanSpace.norm_sq_eq (b i)
      rw [hb_norm, one_pow] at this
      simpa [dotProduct, Real.norm_eq_abs, sq] using this.symm
    have hq : A.toQuadraticForm' (b i) = μ i := by
      rw [Matrix.toQuadraticForm'_apply]
      change (WithLp.ofLp (b i) ⬝ᵥ (A *ᵥ WithLp.ofLp (b i))) = μ i
      rw [hA_herm.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul]
      change μ i * (WithLp.ofLp (b i) ⬝ᵥ WithLp.ofLp (b i)) = μ i
      rw [hbb, mul_one]
    have h1 := hlow (b i)
    have h2 := hupp (b i)
    rw [hb_norm, one_pow, mul_one, hq] at h1 h2
    exact ⟨h1, h2⟩
  have hdet_ge : lam ^ d ≤ A.det := by
    rw [hA_herm.det_eq_prod_eigenvalues]
    have hprod : ∏ _i : Fin d, lam ≤ ∏ i : Fin d, μ i :=
      Finset.prod_le_prod₀ (fun _ _ ↦ hlam.le) (fun i _ ↦ (hμ_bounds i).1)
    simpa [Finset.prod_const] using hprod
  have hdet_pos : 0 < A.det := lt_of_lt_of_le (pow_pos hlam d) hdet_ge
  have hinv_symm : (A⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hA_symm.eq]
  have hinv_mul : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.2 hdet_pos.ne')
  have hinv_eig : ∀ i : Fin d, A⁻¹.toEuclideanLin (b i) = (μ i)⁻¹ • b i := fun i ↦ by
    have hμ_pos : 0 < μ i := lt_of_lt_of_le hlam (hμ_bounds i).1
    have h1 : A⁻¹ *ᵥ (A *ᵥ WithLp.ofLp (b i)) = WithLp.ofLp (b i) := by
      rw [Matrix.mulVec_mulVec, hinv_mul, Matrix.one_mulVec]
    have h2 : A *ᵥ WithLp.ofLp (b i) = μ i • WithLp.ofLp (b i) := by
      simpa using hA_herm.mulVec_eigenvectorBasis i
    rw [h2, Matrix.mulVec_smul] at h1
    have h3 : A⁻¹ *ᵥ WithLp.ofLp (b i) = (μ i)⁻¹ • WithLp.ofLp (b i) := by
      have := congrArg (fun v ↦ (μ i)⁻¹ • v) h1
      simpa [smul_smul, inv_mul_cancel₀ hμ_pos.ne'] using this
    exact WithLp.ofLp_injective 2 (by simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using h3)
  have hrepr : ∀ η ξ : EuclideanSpace ℝ (Fin d),
      WithLp.ofLp η ⬝ᵥ (A⁻¹ *ᵥ WithLp.ofLp ξ) =
        ∑ i : Fin d, (μ i)⁻¹ * ⟪b i, η⟫_ℝ * ⟪b i, ξ⟫_ℝ := fun η ξ ↦ by
    have h1 : WithLp.ofLp η ⬝ᵥ (A⁻¹ *ᵥ WithLp.ofLp ξ) = ⟪η, A⁻¹.toEuclideanLin ξ⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, dotProduct_comm]
    conv_lhs => rw [h1, ← b.sum_repr' η, ← b.sum_repr' ξ, map_sum]
    simp_rw [map_smul, hinv_eig, smul_smul]
    rw [b.orthonormal.inner_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [starRingEnd_apply, star_trivial]; ring
  have hparseval : ∀ v : EuclideanSpace ℝ (Fin d), ∑ i : Fin d, (⟪b i, v⟫_ℝ) ^ 2 = ‖v‖ ^ 2 :=
    fun v ↦ by simpa [Real.norm_eq_abs, sq_abs] using b.sum_sq_norm_inner_right v
  have hlow_inv : ∀ ξ : EuclideanSpace ℝ (Fin d), Lam⁻¹ * ‖ξ‖ ^ 2 ≤ (A⁻¹).toQuadraticForm' ξ := by
    intro ξ
    rw [Matrix.toQuadraticForm'_apply, hrepr ξ ξ, ← hparseval ξ, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hμ_pos : 0 < μ i := lt_of_lt_of_le hlam (hμ_bounds i).1
    have hinv_ge : Lam⁻¹ ≤ (μ i)⁻¹ := inv_anti₀ hμ_pos (hμ_bounds i).2
    nlinarith [sq_nonneg ⟪b i, ξ⟫_ℝ]
  have hupp_inv : ∀ ξ : EuclideanSpace ℝ (Fin d), (A⁻¹).toQuadraticForm' ξ ≤ lam⁻¹ * ‖ξ‖ ^ 2 := by
    intro ξ
    rw [Matrix.toQuadraticForm'_apply, hrepr ξ ξ, ← hparseval ξ, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hinv_le : (μ i)⁻¹ ≤ lam⁻¹ := inv_anti₀ hlam (hμ_bounds i).1
    nlinarith [sq_nonneg ⟪b i, ξ⟫_ℝ]
  have hentry : ∀ i j : Fin d, |A⁻¹ i j| ≤ lam⁻¹ := fun i j ↦ by
    let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
    let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
    have hei : ‖ei‖ = 1 := by simp [ei, PiLp.norm_single]
    have hej : ‖ej‖ = 1 := by simp [ej, PiLp.norm_single]
    have hval : WithLp.ofLp ei ⬝ᵥ (A⁻¹ *ᵥ WithLp.ofLp ej) = A⁻¹ i j := by
      simp [ei, ej, dotProduct, Matrix.mulVec]
    rw [← hval, hrepr ei ej]
    calc |∑ k : Fin d, (μ k)⁻¹ * ⟪b k, ei⟫_ℝ * ⟪b k, ej⟫_ℝ|
        ≤ ∑ k : Fin d, |(μ k)⁻¹ * ⟪b k, ei⟫_ℝ * ⟪b k, ej⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin d, lam⁻¹ * (|⟪b k, ei⟫_ℝ| * |⟪b k, ej⟫_ℝ|) :=
          Finset.sum_le_sum fun k _ ↦ by
            have hμ_pos : 0 < μ k := lt_of_lt_of_le hlam (hμ_bounds k).1
            rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 hμ_pos), mul_assoc]
            exact mul_le_mul_of_nonneg_right (inv_anti₀ hlam (hμ_bounds k).1)
              (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = lam⁻¹ * ∑ k : Fin d, |⟪b k, ei⟫_ℝ| * |⟪b k, ej⟫_ℝ| := (Finset.mul_sum _ _ _).symm
      _ ≤ lam⁻¹ * (Real.sqrt (∑ k : Fin d, |⟪b k, ei⟫_ℝ| ^ 2) *
            Real.sqrt (∑ k : Fin d, |⟪b k, ej⟫_ℝ| ^ 2)) :=
          mul_le_mul_of_nonneg_left (by
            simpa only [sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
              (fun k ↦ |⟪b k, ei⟫_ℝ|) (fun k ↦ |⟪b k, ej⟫_ℝ|)) (inv_nonneg.2 hlam.le)
      _ = lam⁻¹ := by
          simp only [sq_abs, hparseval, hei, hej, one_pow, Real.sqrt_one, mul_one]
  exact ⟨hdet_ge, hinv_symm, hlow_inv, hupp_inv, hentry⟩

/-- Continuous extension of the Hessian matrix of `u ∈ DomainCkHolderSpace 2 α` to `closure Ω`
(set to the identity matrix outside `closure Ω`). -/
def hessianExtMatrix {m : ℕ} {α : ℝ≥0}
    {U : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (u : DomainCkHolderSpace 2 α U ℝ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := by
  classical
  exact if hx : x ∈ closure (U : Set (EuclideanSpace ℝ (Fin (m + 1)))) then
    Matrix.of fun i j ↦
      u.iteratedFDeriv (Fin.last 2) ⟨x, hx⟩
        ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
  else 1

@[simp]
theorem hessianExtMatrix_apply_mem {m : ℕ} {α : ℝ≥0}
    {U : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (u : DomainCkHolderSpace 2 α U ℝ) {x : EuclideanSpace ℝ (Fin (m + 1))}
    (hx : x ∈ closure (U : Set (EuclideanSpace ℝ (Fin (m + 1))))) (i j : Fin (m + 1)) :
    hessianExtMatrix u x i j =
      u.iteratedFDeriv (Fin.last 2) ⟨x, hx⟩
        ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
  classical
  simp only [hessianExtMatrix, hx, ↓reduceDIte, Matrix.of_apply]

theorem hessianExtMatrix_eq_mongeAmpereHessian {m : ℕ} {α : ℝ≥0}
    {U : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (u : DomainCkHolderSpace 2 α U ℝ) {x : EuclideanSpace ℝ (Fin (m + 1))}
    (hx : x ∈ (U : Set (EuclideanSpace ℝ (Fin (m + 1))))) :
    hessianExtMatrix u x = mongeAmpereHessian u.toAmbientFun x := by
  ext i j
  rw [hessianExtMatrix_apply_mem u (subset_closure hx) i j,
    ← u.iteratedFDeriv_toAmbientFun_eq (Fin.last 2) hx]
  simp [mongeAmpereHessian_apply, iteratedFDeriv_two_apply]

/-- Explicit `C^{0,α}` bound constant `M` for `inverseHessianCoeffs`. -/
@[expose] def invHessianCoeffM (m : ℕ) (lam_H : ℝ) (nu : ℝ≥0) : ℝ≥0 :=
  max (lam_H⁻¹).toNNReal (((m + 1 : ℕ) : ℝ≥0) ^ 2 * (lam_H⁻¹).toNNReal ^ 2 * nu)

@[simp]
theorem invHessianCoeffM_ge_inv (m : ℕ) (lam_H : ℝ) (nu : ℝ≥0) :
    (lam_H⁻¹).toNNReal ≤ invHessianCoeffM m lam_H nu :=
  le_max_left _ _

private theorem continuous_fin_sum_closure {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (s : Finset (Fin (m + 1))) (f : Fin (m + 1) → closure Ω → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun z : closure Ω ↦ ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun z : closure Ω ↦ ∑ i ∈ insert a s, f i z) =
        fun z ↦ f a z + ∑ i ∈ s, f i z := by
      ext z; exact Finset.sum_insert ha
    rw [heq]
    exact h1.add h2

private theorem hessianExtMatrix_continuous_entry {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω) {α : ℝ≥0}
    (u : DomainCkHolderSpace 2 α ⟨Ω, hΩ_open⟩ ℝ) (i j : Fin (m + 1)) :
    Continuous (fun z : closure Ω ↦ hessianExtMatrix u z.1 i j) := by
  have hev : Continuous (fun z : closure Ω ↦
      u.iteratedFDerivHolder z
        ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin (m + 1))) ℝ
      ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]).continuous.comp
      u.iteratedFDerivHolder.continuous
  refine hev.congr fun z ↦ ?_
  rw [hessianExtMatrix_apply_mem u z.2 i j, ← u.toBoundedContinuousFunction_iteratedFDerivHolder,
    HolderSpace.toBoundedContinuousFunction_apply]
  cases z; rfl

private theorem hessianExtMatrix_continuous_quad {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω) {α : ℝ≥0}
    (u : DomainCkHolderSpace 2 α ⟨Ω, hΩ_open⟩ ℝ)
    (ξ : EuclideanSpace ℝ (Fin (m + 1))) :
    Continuous (fun z : closure Ω ↦ (hessianExtMatrix u z.1).toQuadraticForm' ξ) := by
  have heq : (fun z : closure Ω ↦ (hessianExtMatrix u z.1).toQuadraticForm' ξ) =
      fun z ↦ ∑ i : Fin (m + 1), ξ i * ∑ j : Fin (m + 1), hessianExtMatrix u z.1 i j * ξ j := by
    ext z; simp [Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec]
  rw [heq]
  refine continuous_fin_sum_closure Finset.univ
    (fun (i : Fin (m + 1)) (z : closure Ω) ↦
      ξ i * ∑ j : Fin (m + 1), hessianExtMatrix u z.1 i j * ξ j) fun i _ ↦ ?_
  exact continuous_const.mul (continuous_fin_sum_closure Finset.univ
    (fun (j : Fin (m + 1)) (z : closure Ω) ↦ hessianExtMatrix u z.1 i j * ξ j) fun j _ ↦
      (hessianExtMatrix_continuous_entry hΩ_open u i j).mul continuous_const)

private theorem hessianExtMatrix_isSymm {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω) {α : ℝ≥0}
    (u : DomainCkHolderSpace 2 α ⟨Ω, hΩ_open⟩ ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) (hx : x ∈ closure Ω) :
    (hessianExtMatrix u x).IsSymm := by
  have hdense : Dense {z : closure Ω | z.1 ∈ Ω} := dense_open_in_closure Ω
  ext i j
  change hessianExtMatrix u x j i = hessianExtMatrix u x i j
  have hcl : IsClosed {z : closure Ω |
      hessianExtMatrix u z.1 j i = hessianExtMatrix u z.1 i j} :=
    isClosed_eq (hessianExtMatrix_continuous_entry hΩ_open u j i)
      (hessianExtMatrix_continuous_entry hΩ_open u i j)
  have hsub : {z : closure Ω | z.1 ∈ Ω} ⊆
      {z : closure Ω | hessianExtMatrix u z.1 j i = hessianExtMatrix u z.1 i j} := fun z hz ↦ by
    change hessianExtMatrix u z.1 j i = hessianExtMatrix u z.1 i j
    rw [hessianExtMatrix_eq_mongeAmpereHessian u hz]
    have hs := mongeAmpereHessian_isSymm (u.contDiffOn.contDiffAt (hΩ_open.mem_nhds hz))
    exact congrFun (congrFun hs.eq i) j
  have hmem : (⟨x, hx⟩ : closure Ω) ∈ closure {z : closure Ω | z.1 ∈ Ω} := by
    rw [hdense.closure_eq]; exact mem_univ _
  exact closure_minimal hsub hcl hmem

private theorem closure_le_of_dense_le {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {f : closure Ω → ℝ} (hf : Continuous f) {c : ℝ}
    (h : ∀ z : closure Ω, z.1 ∈ Ω → c ≤ f z) (z₀ : closure Ω) : c ≤ f z₀ := by
  have hdense : Dense {z : closure Ω | z.1 ∈ Ω} := dense_open_in_closure Ω
  have hcl : IsClosed {z : closure Ω | c ≤ f z} := isClosed_le continuous_const hf
  have hsub : {z : closure Ω | z.1 ∈ Ω} ⊆ {z : closure Ω | c ≤ f z} := h
  have hmem : z₀ ∈ closure {z : closure Ω | z.1 ∈ Ω} := by
    rw [hdense.closure_eq]; exact mem_univ _
  exact closure_minimal hsub hcl hmem

private theorem closure_ge_of_dense_ge {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {f : closure Ω → ℝ} (hf : Continuous f) {c : ℝ}
    (h : ∀ z : closure Ω, z.1 ∈ Ω → f z ≤ c) (z₀ : closure Ω) : f z₀ ≤ c := by
  have hdense : Dense {z : closure Ω | z.1 ∈ Ω} := dense_open_in_closure Ω
  have hcl : IsClosed {z : closure Ω | f z ≤ c} := isClosed_le hf continuous_const
  have hsub : {z : closure Ω | z.1 ∈ Ω} ⊆ {z : closure Ω | f z ≤ c} := h
  have hmem : z₀ ∈ closure {z : closure Ω | z.1 ∈ Ω} := by
    rw [hdense.closure_eq]; exact mem_univ _
  exact closure_minimal hsub hcl hmem

private theorem hessianExtMatrix_quad_low {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω) {α : ℝ≥0}
    (u : DomainCkHolderSpace 2 α ⟨Ω, hΩ_open⟩ ℝ)
    {lam_H Lam_H : ℝ}
    (hell : UniformlyEllipticOn Ω (mongeAmpereHessian u.toAmbientFun) lam_H Lam_H)
    (x : EuclideanSpace ℝ (Fin (m + 1))) (hx : x ∈ closure Ω)
    (ξ : EuclideanSpace ℝ (Fin (m + 1))) :
    lam_H * ‖ξ‖ ^ 2 ≤ (hessianExtMatrix u x).toQuadraticForm' ξ :=
  closure_le_of_dense_le (hessianExtMatrix_continuous_quad hΩ_open u ξ) (fun z hz ↦ by
    rw [hessianExtMatrix_eq_mongeAmpereHessian u hz]
    exact ((uniformlyEllipticOn_iff.1 hell).2.2 hz).1 ξ) ⟨x, hx⟩

private theorem hessianExtMatrix_quad_upp {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω) {α : ℝ≥0}
    (u : DomainCkHolderSpace 2 α ⟨Ω, hΩ_open⟩ ℝ)
    {lam_H Lam_H : ℝ}
    (hell : UniformlyEllipticOn Ω (mongeAmpereHessian u.toAmbientFun) lam_H Lam_H)
    (x : EuclideanSpace ℝ (Fin (m + 1))) (hx : x ∈ closure Ω)
    (ξ : EuclideanSpace ℝ (Fin (m + 1))) :
    (hessianExtMatrix u x).toQuadraticForm' ξ ≤ Lam_H * ‖ξ‖ ^ 2 :=
  closure_ge_of_dense_ge (hessianExtMatrix_continuous_quad hΩ_open u ξ) (fun z hz ↦ by
    rw [hessianExtMatrix_eq_mongeAmpereHessian u hz, Matrix.toQuadraticForm'_apply]
    have h1 := ((uniformlyEllipticOn_iff.1 hell).2.2 hz).2 ξ ξ
    calc WithLp.ofLp ξ ⬝ᵥ (mongeAmpereHessian u.toAmbientFun z.1 *ᵥ WithLp.ofLp ξ)
        ≤ |WithLp.ofLp ξ ⬝ᵥ (mongeAmpereHessian u.toAmbientFun z.1 *ᵥ WithLp.ofLp ξ)| :=
          le_abs_self _
      _ ≤ Lam_H * ‖ξ‖ * ‖ξ‖ := h1
      _ = Lam_H * ‖ξ‖ ^ 2 := by ring) ⟨x, hx⟩

private theorem hessianExtMatrix_spectral_closure {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω) {α : ℝ≥0}
    (u : DomainCkHolderSpace 2 α ⟨Ω, hΩ_open⟩ ℝ)
    {lam_H Lam_H : ℝ} (hlam_H : 0 < lam_H)
    (hell : UniformlyEllipticOn Ω (mongeAmpereHessian u.toAmbientFun) lam_H Lam_H)
    (x : EuclideanSpace ℝ (Fin (m + 1))) (hx : x ∈ closure Ω) :
    lam_H ^ (m + 1) ≤ (hessianExtMatrix u x).det ∧
    ((hessianExtMatrix u x)⁻¹).IsSymm ∧
    (∀ ξ : EuclideanSpace ℝ (Fin (m + 1)),
      Lam_H⁻¹ * ‖ξ‖ ^ 2 ≤ ((hessianExtMatrix u x)⁻¹).toQuadraticForm' ξ) ∧
    (∀ ξ : EuclideanSpace ℝ (Fin (m + 1)),
      ((hessianExtMatrix u x)⁻¹).toQuadraticForm' ξ ≤ lam_H⁻¹ * ‖ξ‖ ^ 2) ∧
    (∀ i j : Fin (m + 1), |(hessianExtMatrix u x)⁻¹ i j| ≤ lam_H⁻¹) :=
  matrix_inv_spectral_bounds hlam_H (hessianExtMatrix_isSymm hΩ_open u x hx)
    (hessianExtMatrix_quad_low hΩ_open u hell x hx)
    (hessianExtMatrix_quad_upp hΩ_open u hell x hx)

private theorem hessianExtMatrix_entry_holder {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω) {α : ℝ≥0}
    (u : DomainCkHolderSpace 2 α ⟨Ω, hΩ_open⟩ ℝ)
    (r s : Fin (m + 1)) {x y : EuclideanSpace ℝ (Fin (m + 1))}
    (hx : x ∈ closure Ω) (hy : y ∈ closure Ω) :
    |hessianExtMatrix u x r s - hessianExtMatrix u y r s| ≤ ‖u‖ * dist x y ^ (α : ℝ) := by
  have hlast : ∀ z : closure Ω, u.iteratedFDeriv (Fin.last 2) z = u.iteratedFDerivHolder z :=
    fun z ↦ by
      rw [← u.toBoundedContinuousFunction_iteratedFDerivHolder,
        HolderSpace.toBoundedContinuousFunction_apply]
  rw [hessianExtMatrix_apply_mem u hx r s, hessianExtMatrix_apply_mem u hy r s,
    hlast ⟨x, hx⟩, hlast ⟨y, hy⟩]
  have hdiff :
      u.iteratedFDerivHolder ⟨x, hx⟩ ![EuclideanSpace.single r 1, EuclideanSpace.single s 1] -
        u.iteratedFDerivHolder ⟨y, hy⟩ ![EuclideanSpace.single r 1, EuclideanSpace.single s 1] =
      (u.iteratedFDerivHolder ⟨x, hx⟩ - u.iteratedFDerivHolder ⟨y, hy⟩)
          ![EuclideanSpace.single r 1, EuclideanSpace.single s 1] := rfl
  rw [hdiff, ← Real.norm_eq_abs]
  have h1 := (u.iteratedFDerivHolder ⟨x, hx⟩ - u.iteratedFDerivHolder ⟨y, hy⟩).le_opNorm
    ![EuclideanSpace.single r (1 : ℝ), EuclideanSpace.single s (1 : ℝ)]
  have hprod : ∏ i : Fin 2,
      ‖(![EuclideanSpace.single r (1 : ℝ), EuclideanSpace.single s (1 : ℝ)]) i‖ = 1 := by
    simp [Fin.prod_univ_two, PiLp.norm_single]
  rw [hprod, mul_one, ← dist_eq_norm] at h1
  have hhold := u.iteratedFDerivHolder.holderWith ⟨x, hx⟩ ⟨y, hy⟩
  rw [edist_dist, edist_dist] at hhold
  have hdist_le : dist (u.iteratedFDerivHolder ⟨x, hx⟩) (u.iteratedFDerivHolder ⟨y, hy⟩) ≤
      ‖u‖ * dist x y ^ (α : ℝ) := by
    have hnn := u.nnHolderNorm_iteratedFDerivHolder_le
    have hreal : dist (u.iteratedFDerivHolder ⟨x, hx⟩) (u.iteratedFDerivHolder ⟨y, hy⟩) ≤
        (nnHolderNorm α (u.iteratedFDerivHolder : _) : ℝ) *
          dist (⟨x, hx⟩ : closure Ω) (⟨y, hy⟩ : closure Ω) ^ (α : ℝ) := by
      have hrhs_nn : 0 ≤ (nnHolderNorm α (u.iteratedFDerivHolder : _) : ℝ) *
          dist (⟨x, hx⟩ : closure Ω) (⟨y, hy⟩ : closure Ω) ^ (α : ℝ) :=
        mul_nonneg (NNReal.coe_nonneg _) (Real.rpow_nonneg dist_nonneg _)
      rw [← ENNReal.ofReal_le_ofReal_iff hrhs_nn,
        ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg]
      exact hhold
    calc dist (u.iteratedFDerivHolder ⟨x, hx⟩) (u.iteratedFDerivHolder ⟨y, hy⟩)
        ≤ (nnHolderNorm α (u.iteratedFDerivHolder : _) : ℝ) * dist x y ^ (α : ℝ) := by
          simpa only [Subtype.dist_eq] using hreal
      _ ≤ ‖u‖ * dist x y ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_right hnn (Real.rpow_nonneg dist_nonneg _)
  exact h1.trans hdist_le

/-- Private helper assembling the `EllipticCoeffs` proof obligations for
`inverseHessianCoeffs`. -/
private theorem inverseHessianCoeffs_props {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω) {α : ℝ≥0}
    (u : DomainCkHolderSpace 2 α ⟨Ω, hΩ_open⟩ ℝ)
    {lam_H Lam_H : ℝ} (hlam_H : 0 < lam_H)
    (hell : UniformlyEllipticOn Ω (mongeAmpereHessian u.toAmbientFun) lam_H Lam_H) :
    (∀ x ∈ closure Ω, ∀ ξ : EuclideanSpace ℝ (Fin (m + 1)),
      Lam_H⁻¹ * ‖ξ‖ ^ 2 ≤ ((hessianExtMatrix u x)⁻¹).toQuadraticForm' ξ) ∧
    (∀ x ∈ closure Ω, ∀ ξ : EuclideanSpace ℝ (Fin (m + 1)),
      ((hessianExtMatrix u x)⁻¹).toQuadraticForm' ξ ≤ lam_H⁻¹ * ‖ξ‖ ^ 2) ∧
    (∀ x ∈ closure Ω, ∀ i j : Fin (m + 1),
      |(hessianExtMatrix u x)⁻¹ i j| ≤ (invHessianCoeffM m lam_H ‖u‖₊ : ℝ)) ∧
    (∀ i j : Fin (m + 1),
      HolderOnWith (invHessianCoeffM m lam_H ‖u‖₊) α
        (fun x ↦ (hessianExtMatrix u x)⁻¹ i j) (closure Ω)) := by
  have hspec := fun x hx ↦ hessianExtMatrix_spectral_closure hΩ_open u hlam_H hell x hx
  refine ⟨fun x hx ξ ↦ (hspec x hx).2.2.1 ξ, fun x hx ξ ↦ (hspec x hx).2.2.2.1 ξ,
    fun x hx i j ↦ ?_, fun i j ↦ HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
  · have h1 := (hspec x hx).2.2.2.2 i j
    have h2 : lam_H⁻¹ = ((lam_H⁻¹).toNNReal : ℝ) :=
      (Real.coe_toNNReal _ (inv_nonneg.2 hlam_H.le)).symm
    exact h1.trans (h2 ▸ NNReal.coe_le_coe.2 (le_max_left _ _))
  · rw [Real.dist_eq]
    have hdetx : (hessianExtMatrix u x).det ≠ 0 :=
      (lt_of_lt_of_le (pow_pos hlam_H (m + 1)) (hspec x hx).1).ne'
    have hdety : (hessianExtMatrix u y).det ≠ 0 :=
      (lt_of_lt_of_le (pow_pos hlam_H (m + 1)) (hspec y hy).1).ne'
    have hres := matrix_inv_sub_inv hdetx hdety
    have hent := congrFun (congrFun hres i) j
    change |((hessianExtMatrix u x)⁻¹ - (hessianExtMatrix u y)⁻¹) i j| ≤ _
    rw [hent]
    simp only [Matrix.mul_apply, Matrix.sub_apply]
    have hsum_eq :
        ∑ s : Fin (m + 1), (∑ r : Fin (m + 1),
          (hessianExtMatrix u x)⁻¹ i r *
            (hessianExtMatrix u y r s - hessianExtMatrix u x r s)) *
          (hessianExtMatrix u y)⁻¹ s j =
        ∑ s : Fin (m + 1), ∑ r : Fin (m + 1),
          (hessianExtMatrix u x)⁻¹ i r *
            (hessianExtMatrix u y r s - hessianExtMatrix u x r s) *
            (hessianExtMatrix u y)⁻¹ s j :=
      Finset.sum_congr rfl fun s _ ↦ Finset.sum_mul _ _ _
    rw [hsum_eq]
    have hlam_inv_nn : 0 ≤ lam_H⁻¹ := inv_nonneg.2 hlam_H.le
    have hterm : ∀ r s : Fin (m + 1),
        |(hessianExtMatrix u x)⁻¹ i r *
          (hessianExtMatrix u y r s - hessianExtMatrix u x r s) *
          (hessianExtMatrix u y)⁻¹ s j| ≤
          lam_H⁻¹ ^ 2 * ‖u‖ * dist x y ^ (α : ℝ) := fun r s ↦ by
      rw [abs_mul, abs_mul]
      have h1 := (hspec x hx).2.2.2.2 i r
      have h2 := hessianExtMatrix_entry_holder hΩ_open u r s hy hx
      rw [dist_comm] at h2
      have h3 := (hspec y hy).2.2.2.2 s j
      calc |(hessianExtMatrix u x)⁻¹ i r| *
              |hessianExtMatrix u y r s - hessianExtMatrix u x r s| *
              |(hessianExtMatrix u y)⁻¹ s j|
          ≤ lam_H⁻¹ * (‖u‖ * dist x y ^ (α : ℝ)) * lam_H⁻¹ :=
            mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) hlam_inv_nn) h3 (abs_nonneg _)
              (mul_nonneg hlam_inv_nn (mul_nonneg (norm_nonneg _)
                (Real.rpow_nonneg dist_nonneg _)))
        _ = lam_H⁻¹ ^ 2 * ‖u‖ * dist x y ^ (α : ℝ) := by ring
    calc |∑ s : Fin (m + 1), ∑ r : Fin (m + 1),
            (hessianExtMatrix u x)⁻¹ i r *
              (hessianExtMatrix u y r s - hessianExtMatrix u x r s) *
              (hessianExtMatrix u y)⁻¹ s j|
        ≤ ∑ s : Fin (m + 1), ∑ r : Fin (m + 1),
            |(hessianExtMatrix u x)⁻¹ i r *
              (hessianExtMatrix u y r s - hessianExtMatrix u x r s) *
              (hessianExtMatrix u y)⁻¹ s j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _s : Fin (m + 1), ∑ _r : Fin (m + 1),
            lam_H⁻¹ ^ 2 * ‖u‖ * dist x y ^ (α : ℝ) :=
          Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun r _ ↦ hterm r s
      _ = (((m + 1 : ℕ) : ℝ) ^ 2 * lam_H⁻¹ ^ 2 * ‖u‖) * dist x y ^ (α : ℝ) := by
          simp [Finset.sum_const, Finset.card_univ]; ring
      _ ≤ (invHessianCoeffM m lam_H ‖u‖₊ : ℝ) * dist x y ^ (α : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _)
          have hle : (((m + 1 : ℕ) : ℝ≥0) ^ 2 * (lam_H⁻¹).toNNReal ^ 2 * ‖u‖₊) ≤
              invHessianCoeffM m lam_H ‖u‖₊ := le_max_right _ _
          have hcoe : (((((m + 1 : ℕ) : ℝ≥0) ^ 2 * (lam_H⁻¹).toNNReal ^ 2 * ‖u‖₊ : ℝ≥0) :
              ℝ)) = ((m + 1 : ℕ) : ℝ) ^ 2 * lam_H⁻¹ ^ 2 * ‖u‖ := by
            push_cast
            rw [Real.coe_toNNReal _ hlam_inv_nn]
          exact hcoe ▸ NNReal.coe_le_coe.2 hle

/-- Construct an `EllipticCoeffs m α Ω` package whose principal matrix is
`(hessianExtMatrix u x)⁻¹` (agreeing with `(mongeAmpereHessian u.toAmbientFun x)⁻¹` on `Ω`),
with `b = 0`, `c = 0`, `lam = Lam_H⁻¹`, `Lam = lam_H⁻¹`, and `M = invHessianCoeffM m lam_H ‖u‖₊`. -/
def inverseHessianCoeffs {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω) {α : ℝ≥0}
    (u : DomainCkHolderSpace 2 α ⟨Ω, hΩ_open⟩ ℝ)
    {lam_H Lam_H : ℝ} (hlam_H : 0 < lam_H) (hLam_H : lam_H ≤ Lam_H)
    (hell : UniformlyEllipticOn Ω (mongeAmpereHessian u.toAmbientFun) lam_H Lam_H) :
    EllipticCoeffs m α Ω where
  a := fun x ↦ (hessianExtMatrix u x)⁻¹
  b := fun _ ↦ 0
  c := fun _ ↦ 0
  lam := Lam_H⁻¹
  Lam := lam_H⁻¹
  M := invHessianCoeffM m lam_H ‖u‖₊
  lam_pos := inv_pos.2 (lt_of_lt_of_le hlam_H hLam_H)
  elliptic_lower := (inverseHessianCoeffs_props hΩ_open u hlam_H hell).1
  elliptic_upper := (inverseHessianCoeffs_props hΩ_open u hlam_H hell).2.1
  a_bound := (inverseHessianCoeffs_props hΩ_open u hlam_H hell).2.2.1
  a_holder := (inverseHessianCoeffs_props hΩ_open u hlam_H hell).2.2.2
  b_bound := fun _ _ ↦ by simp
  b_holder := HolderOnWith.of_dist_le fun _ _ _ _ ↦ by
    rw [dist_self]
    exact mul_nonneg (NNReal.coe_nonneg _) (Real.rpow_nonneg dist_nonneg _)
  c_nonneg := fun _ _ ↦ le_rfl
  c_bound := fun _ _ ↦ by simp
  c_holder := HolderOnWith.of_dist_le fun _ _ _ _ ↦ by
    rw [dist_self]
    exact mul_nonneg (NNReal.coe_nonneg _) (Real.rpow_nonneg dist_nonneg _)

@[simp]
theorem inverseHessianCoeffs_a_eq_inv {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω) {α : ℝ≥0}
    (u : DomainCkHolderSpace 2 α ⟨Ω, hΩ_open⟩ ℝ)
    {lam_H Lam_H : ℝ} (hlam_H : 0 < lam_H) (hLam_H : lam_H ≤ Lam_H)
    (hell : UniformlyEllipticOn Ω (mongeAmpereHessian u.toAmbientFun) lam_H Lam_H)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ Ω) :
    (inverseHessianCoeffs hΩ_open u hlam_H hLam_H hell).a x =
      (mongeAmpereHessian u.toAmbientFun x)⁻¹ := by
  change (hessianExtMatrix u x)⁻¹ = _
  rw [hessianExtMatrix_eq_mongeAmpereHessian u hx]

@[simp]
theorem inverseHessianCoeffs_b {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω) {α : ℝ≥0}
    (u : DomainCkHolderSpace 2 α ⟨Ω, hΩ_open⟩ ℝ)
    {lam_H Lam_H : ℝ} (hlam_H : 0 < lam_H) (hLam_H : lam_H ≤ Lam_H)
    (hell : UniformlyEllipticOn Ω (mongeAmpereHessian u.toAmbientFun) lam_H Lam_H)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    (inverseHessianCoeffs hΩ_open u hlam_H hLam_H hell).b x = 0 := by
  rw [inverseHessianCoeffs]

@[simp]
theorem inverseHessianCoeffs_c {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω) {α : ℝ≥0}
    (u : DomainCkHolderSpace 2 α ⟨Ω, hΩ_open⟩ ℝ)
    {lam_H Lam_H : ℝ} (hlam_H : 0 < lam_H) (hLam_H : lam_H ≤ Lam_H)
    (hell : UniformlyEllipticOn Ω (mongeAmpereHessian u.toAmbientFun) lam_H Lam_H)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    (inverseHessianCoeffs hΩ_open u hlam_H hLam_H hell).c x = 0 := by
  rw [inverseHessianCoeffs]

@[simp]
theorem inverseHessianCoeffs_lam {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω) {α : ℝ≥0}
    (u : DomainCkHolderSpace 2 α ⟨Ω, hΩ_open⟩ ℝ)
    {lam_H Lam_H : ℝ} (hlam_H : 0 < lam_H) (hLam_H : lam_H ≤ Lam_H)
    (hell : UniformlyEllipticOn Ω (mongeAmpereHessian u.toAmbientFun) lam_H Lam_H) :
    (inverseHessianCoeffs hΩ_open u hlam_H hLam_H hell).lam = Lam_H⁻¹ := by
  rw [inverseHessianCoeffs]

@[simp]
theorem inverseHessianCoeffs_Lam {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω) {α : ℝ≥0}
    (u : DomainCkHolderSpace 2 α ⟨Ω, hΩ_open⟩ ℝ)
    {lam_H Lam_H : ℝ} (hlam_H : 0 < lam_H) (hLam_H : lam_H ≤ Lam_H)
    (hell : UniformlyEllipticOn Ω (mongeAmpereHessian u.toAmbientFun) lam_H Lam_H) :
    (inverseHessianCoeffs hΩ_open u hlam_H hLam_H hell).Lam = lam_H⁻¹ := by
  rw [inverseHessianCoeffs]

@[simp]
theorem inverseHessianCoeffs_M {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω) {α : ℝ≥0}
    (u : DomainCkHolderSpace 2 α ⟨Ω, hΩ_open⟩ ℝ)
    {lam_H Lam_H : ℝ} (hlam_H : 0 < lam_H) (hLam_H : lam_H ≤ Lam_H)
    (hell : UniformlyEllipticOn Ω (mongeAmpereHessian u.toAmbientFun) lam_H Lam_H) :
    (inverseHessianCoeffs hΩ_open u hlam_H hLam_H hell).M =
      invHessianCoeffM m lam_H ‖u‖₊ := by
  rw [inverseHessianCoeffs]

/-- Uniform `LocalCkHolder k α` bound for the entries of `(mongeAmpereHessian u)⁻¹` on `Ω`
from `LocalCkHolder (k + 2) α B K u Ω` and lower ellipticity `lam_H > 0`. -/
theorem localCkHolder_inverseHessian {m k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {α B K : ℝ≥0} (hα1 : α ≤ 1)
    {lam_H Lam_H : ℝ} (hlam_H : 0 < lam_H)
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hu : LocalCkHolder (k + 2) α B K u Ω)
    (hell : UniformlyEllipticOn Ω (mongeAmpereHessian u) lam_H Lam_H) (i j : Fin (m + 1)) :
    let D : ℝ≥0 := (Metric.diam Ω).toNNReal ^ ((1 : ℝ) - α)
    let c_det : ℝ≥0 := (lam_H ^ (m + 1)).toNNReal
    let dt := detBound D k (m + 1) B K
    let ad := detBound D k (m + 1) (max B 1) K
    let gi := invBound D c_det k dt.1 dt.2
    LocalCkHolder k α (bilinBound D 1 k ad.1 ad.2 gi.1 gi.2).1
      (bilinBound D 1 k ad.1 ad.2 gi.1 gi.2).2
      (fun x ↦ (mongeAmpereHessian u x)⁻¹ i j) Ω := by
  have hu2 : ContDiffOn ℝ 2 u Ω :=
    hu.contDiffOn.of_le (by exact_mod_cast (by omega : 2 ≤ k + 2))
  have hc_pos : (0 : ℝ≥0) < (lam_H ^ (m + 1)).toNNReal :=
    Real.toNNReal_pos.2 (pow_pos hlam_H (m + 1))
  have hH_loc : ∀ r s : Fin (m + 1),
      LocalCkHolder k α B K (fun x ↦ mongeAmpereHessian u x r s) Ω := fun r s ↦ by
    have h1 := ((hu.directionalDeriv hΩ_open (EuclideanSpace.single r 1)).directionalDeriv
      hΩ_open (EuclideanSpace.single s 1))
    have hnr : ‖EuclideanSpace.single r (1 : ℝ)‖₊ = 1 := by
      rw [← NNReal.coe_inj, coe_nnNorm, NNReal.coe_one]; simp [PiLp.norm_single]
    have hns : ‖EuclideanSpace.single s (1 : ℝ)‖₊ = 1 := by
      rw [← NNReal.coe_inj, coe_nnNorm, NNReal.coe_one]; simp [PiLp.norm_single]
    simp only [hnr, hns, one_mul] at h1
    refine h1.congr hΩ_open fun x hx ↦ ?_
    rw [mongeAmpereHessian_apply, Sb.fderiv_partial_eq_sndFDeriv hΩ_open hu2 hx r s]
    exact (hu2.contDiffAt (hΩ_open.mem_nhds hx)).isSymmSndFDerivAt (by norm_num) |>.eq _ _
  have hdet_low : ∀ x ∈ Ω, (((lam_H ^ (m + 1)).toNNReal : ℝ≥0) : ℝ) ≤
      |(mongeAmpereHessian u x).det| := fun x hx ↦ by
    have hsymm := mongeAmpereHessian_isSymm (hu2.contDiffAt (hΩ_open.mem_nhds hx))
    have hlow := ((uniformlyEllipticOn_iff.1 hell).2.2 hx).1
    have hupp : ∀ ξ : EuclideanSpace ℝ (Fin (m + 1)),
        (mongeAmpereHessian u x).toQuadraticForm' ξ ≤ Lam_H * ‖ξ‖ ^ 2 := fun ξ ↦ by
      rw [Matrix.toQuadraticForm'_apply]
      calc WithLp.ofLp ξ ⬝ᵥ (mongeAmpereHessian u x *ᵥ WithLp.ofLp ξ)
          ≤ |WithLp.ofLp ξ ⬝ᵥ (mongeAmpereHessian u x *ᵥ WithLp.ofLp ξ)| := le_abs_self _
        _ ≤ Lam_H * ‖ξ‖ * ‖ξ‖ := ((uniformlyEllipticOn_iff.1 hell).2.2 hx).2 ξ ξ
        _ = Lam_H * ‖ξ‖ ^ 2 := by ring
    have hge := (matrix_inv_spectral_bounds hlam_H hsymm hlow hupp).1
    rw [Real.coe_toNNReal _ (pow_nonneg hlam_H.le _)]
    exact hge.trans (le_abs_self _)
  exact LocalCkHolder.matrixInvEntry hΩ_open hΩ_conv hΩ_bdd hα1 hc_pos hH_loc hdet_low i j

end InverseHessian

/-! ## Section 4: Inhomogeneous `C^{2,α} → C^{3,α}` Schauder regularity -/

section InhomThirdSchauder

/-- Linear `LocalCkHolder 1 α` bound for `-∑ a_{ij} ∂_{ij} φ` on `Ω` when `a_{ij} ∈ C^{1,α}` and
`φ ∈ DomainCkHolderSpace 3 α`. -/
private lemma exists_localC1Alpha_principalNonDiv3 {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω) {α : ℝ≥0} (hα1 : α ≤ 1) (M_a : ℝ≥0) :
    ∃ C_op : ℝ≥0,
      ∀ (E : EllipticCoeffs m α Ω),
        (∀ i j, LocalCkHolder 1 α M_a M_a (fun x ↦ E.a x i j) Ω) →
        ∀ φ : DomainCkHolderSpace 3 α ⟨Ω, hΩ.isOpen⟩ ℝ,
          LocalCkHolder 1 α (C_op * ‖φ‖₊) (C_op * ‖φ‖₊)
            (fun x ↦ -∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
              E.a x i j * fderiv ℝ (fderiv ℝ φ.toAmbientFun) x
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) Ω := by
  let D : ℝ≥0 := (Metric.diam Ω).toNNReal ^ ((1 : ℝ) - α)
  let pb := bilinBound D 1 1 M_a M_a 1 1
  let N : ℝ≥0 := ((m + 1 : ℕ) : ℝ≥0) ^ 2
  let C_op : ℝ≥0 := N * max pb.1 pb.2
  refine ⟨C_op, fun E ha_reg φ ↦ ?_⟩
  rcases eq_or_ne ‖φ‖₊ 0 with hφ0 | hφ_ne
  · have hzero : φ = 0 := nnNorm_eq_zero.1 hφ0
    subst hzero
    have heq : EqOn (fun x ↦ -∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        E.a x i j * fderiv ℝ (fderiv ℝ (0 : DomainCkHolderSpace 3 α ⟨Ω, hΩ.isOpen⟩ ℝ).toAmbientFun)
          x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) (fun _ ↦ (0 : ℝ)) Ω := by
      intro x hx
      have hev : (0 : DomainCkHolderSpace 3 α ⟨Ω, hΩ.isOpen⟩ ℝ).toAmbientFun =ᶠ[𝓝 x]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
        rw [DomainCkHolderSpace.toAmbientFun_of_mem _ (subset_closure hy),
          DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.coe_zero, Pi.zero_apply]
      have hfd : fderiv ℝ (0 : DomainCkHolderSpace 3 α ⟨Ω, hΩ.isOpen⟩ ℝ).toAmbientFun =ᶠ[𝓝 x]
          fun _ ↦ 0 := by
        filter_upwards [hev.eventuallyEq_nhds] with y hy
        rw [hy.fderiv_eq]; simp
      dsimp only
      rw [hfd.fderiv_eq]; simp
    have hconst := (LocalCkHolder.const 1 α (0 : ℝ) Ω).congr hΩ.isOpen heq
    simpa only [nnNorm_zero, mul_zero] using hconst
  · have hφ_pos : (0 : ℝ) < ‖φ‖ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hφ_ne)
    let invN : ℝ := ‖φ‖⁻¹
    let ψ : DomainCkHolderSpace 3 α ⟨Ω, hΩ.isOpen⟩ ℝ := invN • φ
    have hψ_nn : ‖ψ‖₊ = 1 := by
      rw [← NNReal.coe_inj, coe_nnNorm, NNReal.coe_one, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hφ_pos), inv_mul_cancel₀ hφ_pos.ne']
    have hψ_loc : LocalCkHolder 3 α 1 1 ψ.toAmbientFun Ω := by
      simpa only [hψ_nn, Opens.coe_mk] using LocalCkHolder.of_domainCkHolder ψ
    have hterm : ∀ i j : Fin (m + 1),
        LocalCkHolder 1 α (max pb.1 pb.2) (max pb.1 pb.2)
          (fun x ↦ E.a x i j * fderiv ℝ (fderiv ℝ ψ.toAmbientFun) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) Ω := fun i j ↦ by
      have hpart : LocalCkHolder 1 α 1 1
          (fun x ↦ fderiv ℝ (fderiv ℝ ψ.toAmbientFun) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) Ω := by
        have h1 := (hψ_loc.directionalDeriv hΩ.isOpen (EuclideanSpace.single i 1)).directionalDeriv
          hΩ.isOpen (EuclideanSpace.single j 1)
        have hni : ‖EuclideanSpace.single i (1 : ℝ)‖₊ = 1 := by
          rw [← NNReal.coe_inj, coe_nnNorm, NNReal.coe_one]; simp [PiLp.norm_single]
        have hnj : ‖EuclideanSpace.single j (1 : ℝ)‖₊ = 1 := by
          rw [← NNReal.coe_inj, coe_nnNorm, NNReal.coe_one]; simp [PiLp.norm_single]
        simp only [hni, hnj, mul_one] at h1
        have hψ2 : ContDiffOn ℝ 2 ψ.toAmbientFun Ω := ψ.contDiffOn.of_le (by norm_num)
        refine h1.congr hΩ.isOpen fun x hx ↦ ?_
        rw [Sb.fderiv_partial_eq_sndFDeriv hΩ.isOpen hψ2 hx i j]
        exact (hψ2.contDiffAt (hΩ.isOpen.mem_nhds hx)).isSymmSndFDerivAt (by norm_num) |>.eq _ _
      exact ((ha_reg i j).mul hΩ.isOpen hΩ.convex hΩ.isBounded hα1 hpart).mono Subset.rfl
        (le_max_left _ _) (le_max_right _ _)
    have hsum := LocalCkHolder.sum Finset.univ hΩ.isOpen fun i _ ↦
      LocalCkHolder.sum Finset.univ hΩ.isOpen fun j _ ↦ hterm i j
    have hcard : ∑ _i : Fin (m + 1), ∑ _j : Fin (m + 1), max pb.1 pb.2 = C_op := by
      simp [C_op, N, Finset.sum_const, sq, mul_assoc]
    rw [hcard] at hsum
    have hscaled := hsum.neg.const_smul hΩ.isOpen ‖φ‖
    have hnn_eq : ‖‖φ‖‖₊ = ‖φ‖₊ := by
      rw [← NNReal.coe_inj, coe_nnNorm, Real.norm_of_nonneg (norm_nonneg _), coe_nnNorm]
    rw [hnn_eq, mul_comm ‖φ‖₊ C_op] at hscaled
    refine hscaled.congr hΩ.isOpen fun x hx ↦ ?_
    have hev : ψ.toAmbientFun =ᶠ[𝓝 x] fun y ↦ invN * φ.toAmbientFun y := by
      filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
      rw [ψ.toAmbientFun_of_mem (subset_closure hy), φ.toAmbientFun_of_mem (subset_closure hy),
        DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe,
        DomainCkHolderSpace.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hfd1 : fderiv ℝ ψ.toAmbientFun =ᶠ[𝓝 x] fun y ↦ invN • fderiv ℝ φ.toAmbientFun y := by
      filter_upwards [hev.eventuallyEq_nhds, hΩ.isOpen.mem_nhds hx] with y hy hyΩ
      rw [hy.fderiv_eq]
      exact fderiv_const_smul
        ((φ.contDiffOn.contDiffAt (hΩ.isOpen.mem_nhds hyΩ)).differentiableAt (by norm_num)) invN
    have hfd2 : fderiv ℝ (fderiv ℝ ψ.toAmbientFun) x =
        invN • fderiv ℝ (fderiv ℝ φ.toAmbientFun) x := by
      rw [hfd1.fderiv_eq]
      have hd := ((φ.contDiffOn.fderiv_of_isOpen (m := 2) hΩ.isOpen (by norm_num)).contDiffAt
        (hΩ.isOpen.mem_nhds hx)).differentiableAt (by norm_num)
      exact fderiv_const_smul hd invN
    simp only [hfd2, _root_.smul_apply, smul_eq_mul, mul_neg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [invN]
    field_simp [hφ_pos.ne']

/-- **Inhomogeneous global `C^{2,α} → C^{3,α}` regularity**: any `C^{2,α}` solution of
principal-part `L_E u = f` (`a_{ij} ∈ C^{1,α}`, `f ∈ C^{1,α}`) agreeing on `frontier Ω` with
`φ ∈ C^{3,α}` belongs to `DomainCkHolderSpace 3 α` with a uniform linear bound in
`(B_f, K_f, ‖φ‖)`. -/
theorem exists_c3alpha_of_c2alpha {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {lam Lam : ℝ} (hlam : 0 < lam) (M M_a : ℝ≥0) :
    ∃ C₃ : ℝ, 0 < C₃ ∧
      ∀ (E : EllipticCoeffs m α Ω),
        lam ≤ E.lam → E.Lam ≤ Lam → E.M ≤ M →
        (∀ x ∈ Ω, E.b x = 0) →
        (∀ x ∈ Ω, E.c x = 0) →
        (∀ i j, LocalCkHolder 1 α M_a M_a (fun x ↦ E.a x i j) Ω) →
        ∀ (u : DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ)
          (φ : DomainCkHolderSpace 3 α ⟨Ω, hΩ.isOpen⟩ ℝ) (B_f K_f : ℝ≥0),
          (∀ x (hx : x ∈ frontier Ω),
            u ⟨x, frontier_subset_closure hx⟩ = φ ⟨x, frontier_subset_closure hx⟩) →
          LocalCkHolder 1 α B_f K_f
            (nonDivOpCLM hΩ.isBounded hΩ.convex hα hα1.le E u).toAmbientFun Ω →
          ∃ u₃ : DomainCkHolderSpace 3 α ⟨Ω, hΩ.isOpen⟩ ℝ,
            (∀ x (hx : x ∈ closure Ω), u₃ ⟨x, hx⟩ = u ⟨x, hx⟩) ∧
            ‖u₃‖ ≤ C₃ * ((B_f : ℝ) + (K_f : ℝ) + ‖φ‖) := by
  obtain ⟨C₀, hC₀_pos, hC3⟩ :=
    exists_c3alpha_of_c2alpha_zero hΩ hα hα1 (Lam := Lam) hlam M M_a
  obtain ⟨C_op, hCop⟩ := exists_localC1Alpha_principalNonDiv3 hΩ hα1.le M_a
  let C₃ : ℝ := C₀ * (2 * (C_op : ℝ) + 1) + 1
  refine ⟨C₃, by positivity, fun E hElam hELam hEM hb0 hc0 ha_reg u φ B_f K_f hbdry hf ↦ ?_⟩
  let incl23 : DomainCkHolderSpace 3 α ⟨Ω, hΩ.isOpen⟩ ℝ →L[ℝ]
      DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ :=
    DomainCkHolderSpace.inclusionOrderL (k := 2) hΩ.isBounded hΩ.convex hα1.le
  have hincl23 : ∀ (v : DomainCkHolderSpace 3 α ⟨Ω, hΩ.isOpen⟩ ℝ) (z : closure Ω),
      incl23 v z = v z := fun v z ↦ by
    simp only [incl23, DomainCkHolderSpace.inclusionOrderL_apply]
  let φ₂ : DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ := incl23 φ
  have hsub_apply : ∀ (a b : DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ) (z : closure Ω),
      (a - b) z = a z - b z := fun a b z ↦ by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ b, DomainCkHolderSpace.coe_add,
      DomainCkHolderSpace.coe_smul]
    simp [sub_eq_add_neg]
  have hw_mem : u - φ₂ ∈ DomainCkHolderSpace.zeroBoundarySubmodule 2 α ⟨Ω, hΩ.isOpen⟩ ℝ := by
    rw [DomainCkHolderSpace.mem_zeroBoundarySubmodule_iff]
    intro x hx
    rw [hsub_apply, hincl23, hbdry x hx, sub_self]
  let w : DomainCkHolderSpace.zeroBoundarySubmodule 2 α ⟨Ω, hΩ.isOpen⟩ ℝ := ⟨u - φ₂, hw_mem⟩
  have hLφ : LocalCkHolder 1 α (C_op * ‖φ‖₊) (C_op * ‖φ‖₊)
      (nonDivOpCLM hΩ.isBounded hΩ.convex hα hα1.le E φ₂).toAmbientFun Ω := by
    refine (hCop E ha_reg φ).congr hΩ.isOpen fun x hx ↦ ?_
    rw [DomainCkHolderSpace.toAmbientFun_of_mem _ (subset_closure hx),
      DomainCkHolderSpace.toFun_eq_coe,
      nonDivOpCLM_apply_mem hΩ.isBounded hΩ.convex hα hα1.le E φ₂ hx, hb0 x hx, hc0 x hx]
    have hev : φ₂.toAmbientFun =ᶠ[𝓝 x] φ.toAmbientFun := by
      filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
      rw [φ₂.toAmbientFun_of_mem (subset_closure hy), φ.toAmbientFun_of_mem (subset_closure hy),
        DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe]
      exact hincl23 φ ⟨y, subset_closure hy⟩
    rw [hev.fderiv.fderiv_eq]
    simp
  have hLw : LocalCkHolder 1 α (B_f + C_op * ‖φ‖₊) (K_f + C_op * ‖φ‖₊)
      (nonDivZeroCLM hΩ.isBounded hΩ.convex hα hα1.le E w).toAmbientFun Ω := by
    refine (hf.sub hΩ.isOpen hLφ).congr hΩ.isOpen fun x hx ↦ ?_
    rw [DomainCkHolderSpace.toAmbientFun_of_mem _ (subset_closure hx),
      DomainCkHolderSpace.toAmbientFun_of_mem _ (subset_closure hx),
      DomainCkHolderSpace.toAmbientFun_of_mem _ (subset_closure hx),
      DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe,
      DomainCkHolderSpace.toFun_eq_coe, nonDivZeroCLM_apply]
    change (nonDivOpCLM hΩ.isBounded hΩ.convex hα hα1.le E (u - φ₂)) ⟨x, subset_closure hx⟩ = _
    rw [map_sub, sub_eq_add_neg, ← neg_one_smul ℝ (nonDivOpCLM _ _ _ _ E φ₂),
      DomainCkHolderSpace.coe_add, DomainCkHolderSpace.coe_smul]
    simp [sub_eq_add_neg]
  obtain ⟨w₃, hw3_eq, hw3_norm⟩ := hC3 E hElam hELam hEM hb0 hc0 ha_reg w _ _ hLw
  refine ⟨w₃.1 + φ, fun x hx ↦ ?_, ?_⟩
  · rw [DomainCkHolderSpace.coe_add, Pi.add_apply, hw3_eq x hx, hsub_apply, hincl23,
      sub_add_cancel]
  · calc ‖w₃.1 + φ‖ ≤ ‖w₃.1‖ + ‖φ‖ := norm_add_le _ _
      _ ≤ C₀ * (((B_f + C_op * ‖φ‖₊ : ℝ≥0) : ℝ) + ((K_f + C_op * ‖φ‖₊ : ℝ≥0) : ℝ)) + ‖φ‖ := by
          linarith [hw3_norm]
      _ ≤ C₃ * ((B_f : ℝ) + (K_f : ℝ) + ‖φ‖) := by
          dsimp only [C₃]; push_cast
          have h1 : 0 ≤ C₀ * (2 * (C_op : ℝ)) * ((B_f : ℝ) + (K_f : ℝ)) := by positivity
          have h2 : 0 ≤ C₀ * ‖φ‖ := by positivity
          linarith [NNReal.coe_nonneg B_f, NNReal.coe_nonneg K_f]

end InhomThirdSchauder

end TauCeti.PDE

end
