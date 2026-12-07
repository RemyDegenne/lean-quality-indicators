module

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerret
public import PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix
public import PaperLib.Geometry.DifferentialGeometry.Lancret
public import PaperLib.Geometry.DifferentialGeometry.SlantHelix.Basic
public import PaperLib.Analysis.Calculus.VectorCalculus.CrossProduct

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Moving Orthonormal Frames, Darboux Vectors, and Frenet Helices

This module develops the kinematics of differentiable moving right-handed orthonormal frames in
oriented Euclidean $3$-space `EuclideanSpace ℝ (Fin 3)` ($\mathbb{R}^3$), the vector space of
frame-constant vector fields, the Frenet Darboux vector, and generalized Frenet helices, verified
under standard Lean axioms:

1. **Darboux angular-velocity vector and Transport Theorem**: for any differentiable moving
   right-handed orthonormal frame $F = (F_1, F_2, F_3)$ on $(a, b)$,
   `InnerProductGeometry.frameDarbouxVector` constructs the unique vector field $D_F(s)$
   satisfying $F_i'(s) = D_F(s) \times F_i(s)$ ($i = 1, 2, 3$)
   (`InnerProductGeometry.existsUnique_frameDarbouxVector`), and
   `InnerProductGeometry.transport_theorem` proves
   $W'(s) = \frac{d_r}{ds}(W)(s) + D_F(s) \times W(s)$.
2. **Frame-constant vector fields**: `InnerProductGeometry.IsFConstantOn` characterizes
   differentiable vector fields satisfying $W' = D_F \times W$, proved equivalent to vanishing
   relative derivative (`InnerProductGeometry.isFConstantOn_iff_relativeDeriv_eq_zero`), having
   constant Euclidean norm (`InnerProductGeometry.IsFConstantOn.norm_const`), and admitting
   constant-coefficient expansions in $(F_1, F_2, F_3)$
   (`InnerProductGeometry.isFConstantOn_iff_exists_const_coeffs`). On $(a, b)$ with $a < b$,
   `InnerProductGeometry.FConstantSpace` is linearly isomorphic to $\mathbb{R}^3$
   (`InnerProductGeometry.fConstantLinearEquiv`, `InnerProductGeometry.finrank_fConstantSpace`).
3. **Frenet frame specialization and Frenet helices**:
   `InnerProductGeometry.frameDarbouxVector_frenet_eq_smul_darbouxVector` and
   `InnerProductGeometry.frameDarbouxVector_frenet_eq_darbouxVector` identify $D_F$ along a Frenet
   frame with $\|\alpha'(s)\| D_\alpha(s)$ and $D_\alpha(s) = \tau_\alpha T_\alpha +
   \kappa_\alpha B_\alpha$, of Euclidean length $\sqrt{\kappa_\gamma^2 + \tau_\gamma^2}$
   (`InnerProductGeometry.norm_darbouxVector`). `InnerProductGeometry.IsNormalFieldOn`,
   `InnerProductGeometry.IsOsculatingFieldOn`, `InnerProductGeometry.IsRectifyingFieldOn`, and
   `InnerProductGeometry.IsFrenetHelixOn` define Frenet plane fields and constant-angle vector
   fields along curves, with unit normalization (`InnerProductGeometry.IsFrenetHelixOn.of_nonunit`),
   equivalence with slant helices for $W = N_\alpha$
   (`InnerProductGeometry.isSlantHelixOn_iff_frenetHelix_principalNormal`), and separating
   witnesses (`InnerProductGeometry.exists_frenetHelixOn_nonplanar`,
   `InnerProductGeometry.not_isFrenetHelixOn_twistedCubicCurve`).

## Main declarations

- `InnerProductGeometry.eq_of_hasDerivAt_zero_Ioo`: constancy on $(a, b)$ from zero derivative.
- `InnerProductGeometry.frameDarbouxVector`,
  `InnerProductGeometry.existsUnique_frameDarbouxVector`: Darboux angular-velocity vector and its
  characterizing cross-product equations.
- `InnerProductGeometry.relativeDeriv`, `InnerProductGeometry.transport_theorem`:
  frame-relative derivative and the Transport Theorem.
- `InnerProductGeometry.IsFConstantOn`, `InnerProductGeometry.FConstantSpace`,
  `InnerProductGeometry.fConstantLinearEquiv`, `InnerProductGeometry.finrank_fConstantSpace`:
  frame-constant vector fields and their $3$-dimensional real vector space structure.
- `InnerProductGeometry.frameDarbouxVector_frenet_eq_smul_darbouxVector`,
  `InnerProductGeometry.frameDarbouxVector_frenet_eq_darbouxVector`,
  `InnerProductGeometry.norm_darbouxVector`: Frenet Darboux vector identification and norm.
- `InnerProductGeometry.IsNormalFieldOn`, `InnerProductGeometry.IsOsculatingFieldOn`,
  `InnerProductGeometry.IsRectifyingFieldOn`, `InnerProductGeometry.IsFrenetHelixOn`,
  `InnerProductGeometry.IsFrenetHelixOn.of_nonunit`,
  `InnerProductGeometry.isSlantHelixOn_iff_frenetHelix_principalNormal`,
  `InnerProductGeometry.exists_frenetHelixOn_nonplanar`,
  `InnerProductGeometry.not_isFrenetHelixOn_twistedCubicCurve`: Frenet plane fields, generalized
  Frenet helices, and separating nonplanar curve witnesses.
-/

public section

open Set WithLp
open scoped ContDiff Matrix RealInnerProductSpace

namespace InnerProductGeometry

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Any function on an open interval `(a, b)` with zero derivative everywhere is constant on
`(a, b)`. -/
theorem eq_of_hasDerivAt_zero_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {f : ℝ → E} (hf : ∀ s ∈ Ioo a b, HasDerivAt f 0 s) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Ioo a b) (ht₂ : t₂ ∈ Ioo a b) : f t₁ = f t₂ :=
  isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s hs ↦ (hf s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (hf s hs).deriv) ht₁ ht₂

/-- The Darboux angular-velocity vector field
$D_F(s) = \langle F_2'(s), F_3(s) \rangle F_1(s) + \langle F_3'(s), F_1(s) \rangle F_2(s) +
\langle F_1'(s), F_2(s) \rangle F_3(s)$ associated to a moving frame $(F_1, F_2, F_3)$ in
$\mathbb{R}^3$. -/
noncomputable def frameDarbouxVector (F₁ F₂ F₃ : ℝ → ℝ³) (s : ℝ) : ℝ³ :=
  ⟪deriv F₂ s, F₃ s⟫ • F₁ s + ⟪deriv F₃ s, F₁ s⟫ • F₂ s + ⟪deriv F₁ s, F₂ s⟫ • F₃ s

/-- Definitional unfolding of `InnerProductGeometry.frameDarbouxVector`. -/
@[simp]
theorem frameDarbouxVector_def (F₁ F₂ F₃ : ℝ → ℝ³) (s : ℝ) :
    frameDarbouxVector F₁ F₂ F₃ s =
      ⟪deriv F₂ s, F₃ s⟫ • F₁ s + ⟪deriv F₃ s, F₁ s⟫ • F₂ s + ⟪deriv F₁ s, F₂ s⟫ • F₃ s := by
  rfl

private lemma inner_deriv_self_eq_zero_of_norm_one {f : ℝ → ℝ³} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hnorm : ∀ᶠ s in nhds t, ‖f s‖ = 1) :
    ⟪deriv f t, f t⟫ = 0 := by
  have hsq : (fun s ↦ ⟪f s, f s⟫) =ᶠ[nhds t] fun _ ↦ (1 : ℝ) :=
    hnorm.mono fun s (hs : ‖f s‖ = 1) ↦ show ⟪f s, f s⟫ = 1 by
      rw [real_inner_self_eq_norm_sq, hs, one_pow]
  have h0 := (hf.hasDerivAt.inner ℝ hf.hasDerivAt).unique
    ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hsq)
  rw [real_inner_comm (deriv f t) (f t)] at h0; linarith

private lemma inner_deriv_skew_of_orth {f g : ℝ → ℝ³} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t)
    (horth : ∀ᶠ s in nhds t, ⟪f s, g s⟫ = 0) :
    ⟪deriv f t, g t⟫ + ⟪f t, deriv g t⟫ = 0 := by
  have h0 := (hf.hasDerivAt.inner ℝ hg.hasDerivAt).unique
    ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq horth)
  rw [add_comm] at h0; exact h0

private lemma frame_inner_derivs {F₁ F₂ F₃ : ℝ → ℝ³} {a b s : ℝ}
    (hF : ∀ t ∈ Ioo a b, IsRightHandedFrame3 (F₁ t) (F₂ t) (F₃ t))
    (hF₁ : DifferentiableOn ℝ F₁ (Ioo a b)) (hF₂ : DifferentiableOn ℝ F₂ (Ioo a b))
    (hF₃ : DifferentiableOn ℝ F₃ (Ioo a b)) (hs : s ∈ Ioo a b) :
    ⟪deriv F₁ s, F₁ s⟫ = 0 ∧ ⟪deriv F₂ s, F₂ s⟫ = 0 ∧ ⟪deriv F₃ s, F₃ s⟫ = 0 ∧
      ⟪deriv F₂ s, F₁ s⟫ = -⟪deriv F₁ s, F₂ s⟫ ∧
      ⟪deriv F₃ s, F₂ s⟫ = -⟪deriv F₂ s, F₃ s⟫ ∧
      ⟪deriv F₁ s, F₃ s⟫ = -⟪deriv F₃ s, F₁ s⟫ := by
  have hnhds : Ioo a b ∈ nhds s := isOpen_Ioo.mem_nhds hs
  have hd₁ := hF₁.differentiableAt hnhds
  have hd₂ := hF₂.differentiableAt hnhds
  have hd₃ := hF₃.differentiableAt hnhds
  have h12 := inner_deriv_skew_of_orth hd₁ hd₂
    (Filter.eventually_of_mem hnhds fun t ht ↦ (hF t ht).inner_t_n)
  have h23 := inner_deriv_skew_of_orth hd₂ hd₃
    (Filter.eventually_of_mem hnhds fun t ht ↦ (hF t ht).inner_n_b)
  have h31 := inner_deriv_skew_of_orth hd₃ hd₁
    (Filter.eventually_of_mem hnhds fun t ht ↦ (hF t ht).inner_b_t)
  have h12' : ⟪F₁ s, deriv F₂ s⟫ = ⟪deriv F₂ s, F₁ s⟫ := real_inner_comm (deriv F₂ s) (F₁ s)
  have h23' : ⟪F₂ s, deriv F₃ s⟫ = ⟪deriv F₃ s, F₂ s⟫ := real_inner_comm (deriv F₃ s) (F₂ s)
  have h31' : ⟪F₃ s, deriv F₁ s⟫ = ⟪deriv F₁ s, F₃ s⟫ := real_inner_comm (deriv F₁ s) (F₃ s)
  exact ⟨inner_deriv_self_eq_zero_of_norm_one hd₁
      (Filter.eventually_of_mem hnhds fun t ht ↦ (hF t ht).norm_t),
    inner_deriv_self_eq_zero_of_norm_one hd₂
      (Filter.eventually_of_mem hnhds fun t ht ↦ (hF t ht).norm_n),
    inner_deriv_self_eq_zero_of_norm_one hd₃
      (Filter.eventually_of_mem hnhds fun t ht ↦ (hF t ht).norm_b),
    by linarith, by linarith, by linarith⟩

private lemma frame_deriv_equations {F₁ F₂ F₃ : ℝ → ℝ³} {a b s : ℝ}
    (hF : ∀ t ∈ Ioo a b, IsRightHandedFrame3 (F₁ t) (F₂ t) (F₃ t))
    (hF₁ : DifferentiableOn ℝ F₁ (Ioo a b)) (hF₂ : DifferentiableOn ℝ F₂ (Ioo a b))
    (hF₃ : DifferentiableOn ℝ F₃ (Ioo a b)) (hs : s ∈ Ioo a b) :
    deriv F₁ s = cross3 (frameDarbouxVector F₁ F₂ F₃ s) (F₁ s) ∧
      deriv F₂ s = cross3 (frameDarbouxVector F₁ F₂ F₃ s) (F₂ s) ∧
      deriv F₃ s = cross3 (frameDarbouxVector F₁ F₂ F₃ s) (F₃ s) := by
  have hfs := hF s hs
  obtain ⟨h11, h22, h33, hc1, hc2, hc3⟩ := frame_inner_derivs hF hF₁ hF₂ hF₃ hs
  refine ⟨?_, ?_, ?_⟩
  · have hexp := hfs.eq_inner_smul_add (deriv F₁ s)
    rw [real_inner_comm (deriv F₁ s) (F₁ s), h11, zero_smul, zero_add,
      real_inner_comm (deriv F₁ s) (F₂ s), real_inner_comm (deriv F₁ s) (F₃ s)] at hexp
    rw [frameDarbouxVector_def, cross3_add_left, cross3_add_left, cross3_smul_left,
      cross3_smul_left, cross3_smul_left, cross3_self, hfs.cross3_n_t, hfs.cross3_b_t,
      smul_zero, zero_add, smul_neg, ← neg_smul, add_comm, ← hc3]; exact hexp
  · have hexp := hfs.eq_inner_smul_add (deriv F₂ s)
    rw [real_inner_comm (deriv F₂ s) (F₂ s), h22, zero_smul, add_zero,
      real_inner_comm (deriv F₂ s) (F₁ s), real_inner_comm (deriv F₂ s) (F₃ s)] at hexp
    rw [frameDarbouxVector_def, cross3_add_left, cross3_add_left, cross3_smul_left,
      cross3_smul_left, cross3_smul_left, hfs.cross3_t_n, cross3_self, hfs.cross3_b_n,
      smul_zero, add_zero, smul_neg, ← neg_smul, add_comm, ← hc1]; exact hexp
  · have hexp := hfs.eq_inner_smul_add (deriv F₃ s)
    rw [real_inner_comm (deriv F₃ s) (F₃ s), h33, zero_smul, add_zero,
      real_inner_comm (deriv F₃ s) (F₁ s), real_inner_comm (deriv F₃ s) (F₂ s)] at hexp
    rw [frameDarbouxVector_def, cross3_add_left, cross3_add_left, cross3_smul_left,
      cross3_smul_left, cross3_smul_left, hfs.cross3_t_b, hfs.cross3_n_b, cross3_self,
      smul_zero, add_zero, smul_neg, ← neg_smul, add_comm, ← hc2]; exact hexp

/-- **Existence and uniqueness of the Darboux vector**: for any differentiable moving
right-handed orthonormal frame $(F_1, F_2, F_3)$ on an open interval $(a, b)$, there exists a
unique vector $D \in \mathbb{R}^3$ at each $s \in (a, b)$ satisfying
$F_i'(s) = D \times F_i(s)$ ($i = 1, 2, 3$), namely $D = D_F(s)$. -/
theorem existsUnique_frameDarbouxVector {F₁ F₂ F₃ : ℝ → ℝ³} {a b s : ℝ}
    (hF : ∀ t ∈ Ioo a b, IsRightHandedFrame3 (F₁ t) (F₂ t) (F₃ t))
    (hF₁ : DifferentiableOn ℝ F₁ (Ioo a b)) (hF₂ : DifferentiableOn ℝ F₂ (Ioo a b))
    (hF₃ : DifferentiableOn ℝ F₃ (Ioo a b)) (hs : s ∈ Ioo a b) :
    ∃! D : ℝ³,
      deriv F₁ s = cross3 D (F₁ s) ∧
      deriv F₂ s = cross3 D (F₂ s) ∧
      deriv F₃ s = cross3 D (F₃ s) := by
  refine ⟨frameDarbouxVector F₁ F₂ F₃ s, frame_deriv_equations hF hF₁ hF₂ hF₃ hs, ?_⟩
  rintro D ⟨h1, h2, _⟩
  have heq := frame_deriv_equations hF hF₁ hF₂ hF₃ hs
  have hfs := hF s hs
  set Δ := D - frameDarbouxVector F₁ F₂ F₃ s
  have hc1 : cross3 Δ (F₁ s) = 0 := by rw [cross3_sub_left, ← h1, ← heq.1, sub_self]
  have hc2 : cross3 Δ (F₂ s) = 0 := by rw [cross3_sub_left, ← h2, ← heq.2.1, sub_self]
  have hb1 : ⟪Δ, F₂ s⟫ = 0 := by
    have h := congrArg (fun v ↦ ⟪v, F₃ s⟫) hc1
    rw [inner_zero_left, ← tripleProduct3_eq_inner_cross3_left, tripleProduct3_def,
      hfs.cross3_t_b, inner_neg_right, neg_eq_zero] at h; exact h
  have hb2 : ⟪Δ, F₃ s⟫ = 0 := by
    have h := congrArg (fun v ↦ ⟪v, F₂ s⟫) hc1
    rw [inner_zero_left, ← tripleProduct3_eq_inner_cross3_left, tripleProduct3_def,
      hfs.cross3_t_n] at h; exact h
  have hb3 : ⟪Δ, F₁ s⟫ = 0 := by
    have h := congrArg (fun v ↦ ⟪v, F₃ s⟫) hc2
    rw [inner_zero_left, ← tripleProduct3_eq_inner_cross3_left, tripleProduct3_def,
      hfs.cross3_n_b] at h; exact h
  have hΔ0 : Δ = 0 := by
    calc
      Δ = ⟪F₁ s, Δ⟫ • F₁ s + ⟪F₂ s, Δ⟫ • F₂ s + ⟪F₃ s, Δ⟫ • F₃ s := hfs.eq_inner_smul_add Δ
      _ = ⟪Δ, F₁ s⟫ • F₁ s + ⟪Δ, F₂ s⟫ • F₂ s + ⟪Δ, F₃ s⟫ • F₃ s := by
          rw [real_inner_comm Δ (F₁ s), real_inner_comm Δ (F₂ s), real_inner_comm Δ (F₃ s)]
      _ = 0 := by simp [hb1, hb2, hb3]
  exact sub_eq_zero.mp hΔ0

/-- The relative derivative $\frac{d_r}{ds}(W)(s) = \sum_{i=1}^3 \langle W, F_i \rangle'(s) F_i(s)$
of a vector field $W$ with respect to the moving frame $F = (F_1, F_2, F_3)$. -/
noncomputable def relativeDeriv (F₁ F₂ F₃ W : ℝ → ℝ³) (s : ℝ) : ℝ³ :=
  deriv (fun t ↦ ⟪W t, F₁ t⟫) s • F₁ s +
    deriv (fun t ↦ ⟪W t, F₂ t⟫) s • F₂ s +
    deriv (fun t ↦ ⟪W t, F₃ t⟫) s • F₃ s

/-- Definitional unfolding of `InnerProductGeometry.relativeDeriv`. -/
@[simp]
theorem relativeDeriv_def (F₁ F₂ F₃ W : ℝ → ℝ³) (s : ℝ) :
    relativeDeriv F₁ F₂ F₃ W s =
      deriv (fun t ↦ ⟪W t, F₁ t⟫) s • F₁ s +
        deriv (fun t ↦ ⟪W t, F₂ t⟫) s • F₂ s +
        deriv (fun t ↦ ⟪W t, F₃ t⟫) s • F₃ s := by
  rfl

/-- **Transport Theorem**: for a differentiable vector field $W$ along a differentiable moving
right-handed frame $F = (F_1, F_2, F_3)$ on $(a, b)$,
$W'(s) = \frac{d_r}{ds}(W)(s) + D_F(s) \times W(s)$. -/
theorem transport_theorem {F₁ F₂ F₃ W : ℝ → ℝ³} {a b s : ℝ}
    (hF : ∀ t ∈ Ioo a b, IsRightHandedFrame3 (F₁ t) (F₂ t) (F₃ t))
    (hF₁ : DifferentiableOn ℝ F₁ (Ioo a b)) (hF₂ : DifferentiableOn ℝ F₂ (Ioo a b))
    (hF₃ : DifferentiableOn ℝ F₃ (Ioo a b)) (hW : DifferentiableOn ℝ W (Ioo a b))
    (hs : s ∈ Ioo a b) :
    deriv W s =
      relativeDeriv F₁ F₂ F₃ W s + cross3 (frameDarbouxVector F₁ F₂ F₃ s) (W s) := by
  have hnhds : Ioo a b ∈ nhds s := isOpen_Ioo.mem_nhds hs
  have hdW := hW.differentiableAt hnhds
  have hfs := hF s hs
  have heq := frame_deriv_equations hF hF₁ hF₂ hF₃ hs
  obtain ⟨h11, h22, h33, hc1', hc2', hc3'⟩ := frame_inner_derivs hF hF₁ hF₂ hF₃ hs
  have hc₁ : deriv (fun t ↦ ⟪W t, F₁ t⟫) s = ⟪deriv W s, F₁ s⟫ + ⟪W s, deriv F₁ s⟫ := by
    rw [add_comm]; exact (hdW.hasDerivAt.inner ℝ (hF₁.differentiableAt hnhds).hasDerivAt).deriv
  have hc₂ : deriv (fun t ↦ ⟪W t, F₂ t⟫) s = ⟪deriv W s, F₂ s⟫ + ⟪W s, deriv F₂ s⟫ := by
    rw [add_comm]; exact (hdW.hasDerivAt.inner ℝ (hF₂.differentiableAt hnhds).hasDerivAt).deriv
  have hc₃ : deriv (fun t ↦ ⟪W t, F₃ t⟫) s = ⟪deriv W s, F₃ s⟫ + ⟪W s, deriv F₃ s⟫ := by
    rw [add_comm]; exact (hdW.hasDerivAt.inner ℝ (hF₃.differentiableAt hnhds).hasDerivAt).deriv
  have hW_exp : W s = ⟪W s, F₁ s⟫ • F₁ s + ⟪W s, F₂ s⟫ • F₂ s + ⟪W s, F₃ s⟫ • F₃ s := by
    have h0 := hfs.eq_inner_smul_add (W s)
    rwa [real_inner_comm (W s) (F₁ s), real_inner_comm (W s) (F₂ s),
      real_inner_comm (W s) (F₃ s)] at h0
  have hDW : cross3 (frameDarbouxVector F₁ F₂ F₃ s) (W s) =
      ⟪W s, F₁ s⟫ • deriv F₁ s + ⟪W s, F₂ s⟫ • deriv F₂ s + ⟪W s, F₃ s⟫ • deriv F₃ s := by
    conv_lhs => rw [hW_exp]
    rw [cross3_add_right, cross3_add_right, cross3_smul_right, cross3_smul_right,
      cross3_smul_right, ← heq.1, ← heq.2.1, ← heq.2.2]
  have hdW_exp : deriv W s =
      ⟪deriv W s, F₁ s⟫ • F₁ s + ⟪deriv W s, F₂ s⟫ • F₂ s + ⟪deriv W s, F₃ s⟫ • F₃ s := by
    have h0 := hfs.eq_inner_smul_add (deriv W s)
    rwa [real_inner_comm (deriv W s) (F₁ s), real_inner_comm (deriv W s) (F₂ s),
      real_inner_comm (deriv W s) (F₃ s)] at h0
  have hD_orth :
      ⟪W s, deriv F₁ s⟫ • F₁ s + ⟪W s, deriv F₂ s⟫ • F₂ s + ⟪W s, deriv F₃ s⟫ • F₃ s +
        (⟪W s, F₁ s⟫ • deriv F₁ s + ⟪W s, F₂ s⟫ • deriv F₂ s + ⟪W s, F₃ s⟫ • deriv F₃ s) = 0 := by
    have hdF₁ := hfs.eq_inner_smul_add (deriv F₁ s)
    have hdF₂ := hfs.eq_inner_smul_add (deriv F₂ s)
    have hdF₃ := hfs.eq_inner_smul_add (deriv F₃ s)
    rw [real_inner_comm (deriv F₁ s) (F₁ s), h11, zero_smul, zero_add,
      real_inner_comm (deriv F₁ s) (F₂ s), real_inner_comm (deriv F₁ s) (F₃ s)] at hdF₁
    rw [real_inner_comm (deriv F₂ s) (F₂ s), h22, zero_smul, add_zero,
      real_inner_comm (deriv F₂ s) (F₁ s), real_inner_comm (deriv F₂ s) (F₃ s)] at hdF₂
    rw [real_inner_comm (deriv F₃ s) (F₃ s), h33, zero_smul, add_zero,
      real_inner_comm (deriv F₃ s) (F₁ s), real_inner_comm (deriv F₃ s) (F₂ s)] at hdF₃
    rw [hdF₁, hdF₂, hdF₃]
    simp only [inner_add_right, real_inner_smul_right, hc1', hc2', hc3']; module
  rw [relativeDeriv_def, hc₁, hc₂, hc₃, hDW]
  calc
    deriv W s =
        ⟪deriv W s, F₁ s⟫ • F₁ s + ⟪deriv W s, F₂ s⟫ • F₂ s + ⟪deriv W s, F₃ s⟫ • F₃ s := hdW_exp
    _ = (⟪deriv W s, F₁ s⟫ + ⟪W s, deriv F₁ s⟫) • F₁ s +
          (⟪deriv W s, F₂ s⟫ + ⟪W s, deriv F₂ s⟫) • F₂ s +
          (⟪deriv W s, F₃ s⟫ + ⟪W s, deriv F₃ s⟫) • F₃ s +
          (⟪W s, F₁ s⟫ • deriv F₁ s + ⟪W s, F₂ s⟫ • deriv F₂ s + ⟪W s, F₃ s⟫ • deriv F₃ s) -
          (⟪W s, deriv F₁ s⟫ • F₁ s + ⟪W s, deriv F₂ s⟫ • F₂ s + ⟪W s, deriv F₃ s⟫ • F₃ s +
            (⟪W s, F₁ s⟫ • deriv F₁ s + ⟪W s, F₂ s⟫ • deriv F₂ s + ⟪W s, F₃ s⟫ • deriv F₃ s)) := by
        module
    _ = (⟪deriv W s, F₁ s⟫ + ⟪W s, deriv F₁ s⟫) • F₁ s +
          (⟪deriv W s, F₂ s⟫ + ⟪W s, deriv F₂ s⟫) • F₂ s +
          (⟪deriv W s, F₃ s⟫ + ⟪W s, deriv F₃ s⟫) • F₃ s +
          (⟪W s, F₁ s⟫ • deriv F₁ s + ⟪W s, F₂ s⟫ • deriv F₂ s + ⟪W s, F₃ s⟫ • deriv F₃ s) := by
        rw [hD_orth, sub_zero]

/-- A differentiable vector field $W$ is **constant with respect to the moving frame**
$(F_1, F_2, F_3)$ ($F$-constant) on $I \subseteq \mathbb{R}$ if $W$ is differentiable on $I$
and $W'(s) = D_F(s) \times W(s)$ for all $s \in I$. -/
def IsFConstantOn (F₁ F₂ F₃ W : ℝ → ℝ³) (I : Set ℝ) : Prop :=
  DifferentiableOn ℝ W I ∧ ∀ s ∈ I, deriv W s = cross3 (frameDarbouxVector F₁ F₂ F₃ s) (W s)

/-- Definitional unfolding of `InnerProductGeometry.IsFConstantOn`. -/
theorem isFConstantOn_def (F₁ F₂ F₃ W : ℝ → ℝ³) (I : Set ℝ) :
    IsFConstantOn F₁ F₂ F₃ W I =
      (DifferentiableOn ℝ W I ∧
        ∀ s ∈ I, deriv W s = cross3 (frameDarbouxVector F₁ F₂ F₃ s) (W s)) := by
  rfl

/-- Logical characterization of `InnerProductGeometry.IsFConstantOn`. -/
@[simp, grind =]
theorem isFConstantOn_iff {F₁ F₂ F₃ W : ℝ → ℝ³} {I : Set ℝ} :
    IsFConstantOn F₁ F₂ F₃ W I ↔
      DifferentiableOn ℝ W I ∧
        ∀ s ∈ I, deriv W s = cross3 (frameDarbouxVector F₁ F₂ F₃ s) (W s) := by
  rfl

/-- Differentiability of an $F$-constant vector field. -/
theorem IsFConstantOn.differentiableOn {F₁ F₂ F₃ W : ℝ → ℝ³} {I : Set ℝ}
    (hFc : IsFConstantOn F₁ F₂ F₃ W I) : DifferentiableOn ℝ W I :=
  hFc.1

/-- On an open interval $(a, b)$, a differentiable vector field $W$ is $F$-constant if and only if
its relative derivative $\frac{d_r}{ds}(W)$ vanishes identically on $(a, b)$. -/
theorem isFConstantOn_iff_relativeDeriv_eq_zero {F₁ F₂ F₃ W : ℝ → ℝ³} {a b : ℝ}
    (hF : ∀ t ∈ Ioo a b, IsRightHandedFrame3 (F₁ t) (F₂ t) (F₃ t))
    (hF₁ : DifferentiableOn ℝ F₁ (Ioo a b)) (hF₂ : DifferentiableOn ℝ F₂ (Ioo a b))
    (hF₃ : DifferentiableOn ℝ F₃ (Ioo a b)) (hW : DifferentiableOn ℝ W (Ioo a b)) :
    IsFConstantOn F₁ F₂ F₃ W (Ioo a b) ↔ ∀ s ∈ Ioo a b, relativeDeriv F₁ F₂ F₃ W s = 0 := by
  refine ⟨fun hFc s hs ↦ ?_, fun hrel ↦ ⟨hW, fun s hs ↦ ?_⟩⟩
  · have htr := transport_theorem hF hF₁ hF₂ hF₃ hW hs
    rw [hFc.2 s hs] at htr
    have hsub := congrArg (fun v ↦ v - cross3 (frameDarbouxVector F₁ F₂ F₃ s) (W s)) htr
    simpa [sub_self, add_sub_cancel_right] using hsub.symm
  · rw [transport_theorem hF hF₁ hF₂ hF₃ hW hs, hrel s hs, zero_add]

/-- Every $F$-constant vector field on an open interval $(a, b)$ has constant Euclidean norm on
$(a, b)$. -/
theorem IsFConstantOn.norm_const {F₁ F₂ F₃ W : ℝ → ℝ³} {a b : ℝ}
    (hFc : IsFConstantOn F₁ F₂ F₃ W (Ioo a b))
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Ioo a b) (hs₂ : s₂ ∈ Ioo a b) :
    ‖W s₁‖ = ‖W s₂‖ := by
  have hsq : ∀ s ∈ Ioo a b, HasDerivAt (fun t ↦ ⟪W t, W t⟫) 0 s := fun s hs ↦ by
    have hd := (hFc.1.differentiableAt (isOpen_Ioo.mem_nhds hs)).hasDerivAt
    refine (hd.inner ℝ hd).congr_deriv ?_
    rw [real_inner_comm (W s), hFc.2 s hs, inner_cross3_self, add_zero]
  have heq := eq_of_hasDerivAt_zero_Ioo hsq hs₁ hs₂
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at heq
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp heq

/-- The zero vector field is $F$-constant on every set. -/
theorem IsFConstantOn.zero (F₁ F₂ F₃ : ℝ → ℝ³) (I : Set ℝ) :
    IsFConstantOn F₁ F₂ F₃ (fun _ ↦ 0) I :=
  ⟨differentiableOn_const 0, fun _ _ ↦ by simp⟩

/-- The sum of two $F$-constant vector fields on $(a, b)$ is $F$-constant on $(a, b)$. -/
theorem IsFConstantOn.add {F₁ F₂ F₃ W₁ W₂ : ℝ → ℝ³} {a b : ℝ}
    (hFc₁ : IsFConstantOn F₁ F₂ F₃ W₁ (Ioo a b)) (hFc₂ : IsFConstantOn F₁ F₂ F₃ W₂ (Ioo a b)) :
    IsFConstantOn F₁ F₂ F₃ (fun s ↦ W₁ s + W₂ s) (Ioo a b) := by
  refine ⟨hFc₁.1.add hFc₂.1, fun s hs ↦ ?_⟩
  have hnhds := isOpen_Ioo.mem_nhds hs
  have hd := ((hFc₁.1.differentiableAt hnhds).hasDerivAt.add
    (hFc₂.1.differentiableAt hnhds).hasDerivAt).deriv
  change deriv (fun t ↦ W₁ t + W₂ t) s = deriv W₁ s + deriv W₂ s at hd
  rw [hd, cross3_add_right, hFc₁.2 s hs, hFc₂.2 s hs]

/-- A constant scalar multiple of an $F$-constant vector field on $(a, b)$ is $F$-constant on
$(a, b)$. -/
theorem IsFConstantOn.smul {F₁ F₂ F₃ W : ℝ → ℝ³} {a b : ℝ} (c : ℝ)
    (hFc : IsFConstantOn F₁ F₂ F₃ W (Ioo a b)) :
    IsFConstantOn F₁ F₂ F₃ (fun s ↦ c • W s) (Ioo a b) := by
  refine ⟨hFc.1.const_smul c, fun s hs ↦ ?_⟩
  have hnhds := isOpen_Ioo.mem_nhds hs
  have hd := ((hFc.1.differentiableAt hnhds).hasDerivAt.const_smul c).deriv
  change deriv (fun t ↦ c • W t) s = c • deriv W s at hd
  rw [hd, cross3_smul_right, hFc.2 s hs]

/-- If $W$ is a nowhere-zero $F$-constant vector field on $(a, b)$ and $h : \mathbb{R} \to
\mathbb{R}$ is differentiable on $(a, b)$, then $h W$ is $F$-constant on $(a, b)$ if and only if
$h$ is constant on $(a, b)$. -/
theorem isFConstantOn_smul_iff_const {F₁ F₂ F₃ W : ℝ → ℝ³} {h : ℝ → ℝ} {a b : ℝ}
    (hFc : IsFConstantOn F₁ F₂ F₃ W (Ioo a b))
    (hW0 : ∀ s ∈ Ioo a b, W s ≠ 0) (hh : DifferentiableOn ℝ h (Ioo a b)) :
    IsFConstantOn F₁ F₂ F₃ (fun s ↦ h s • W s) (Ioo a b) ↔
      ∀ s₁ ∈ Ioo a b, ∀ s₂ ∈ Ioo a b, h s₁ = h s₂ := by
  refine ⟨fun hFc_h s₁ hs₁ s₂ hs₂ ↦ ?_, fun hconst ↦ ⟨hh.smul hFc.1, fun s hs ↦ ?_⟩⟩
  · have hdh0 : ∀ s ∈ Ioo a b, HasDerivAt h 0 s := fun s hs ↦ by
      have hnhds := isOpen_Ioo.mem_nhds hs
      have hds := ((hh.differentiableAt hnhds).hasDerivAt.smul
        (hFc.1.differentiableAt hnhds).hasDerivAt).deriv
      change deriv (fun t ↦ h t • W t) s = h s • deriv W s + deriv h s • W s at hds
      rw [hFc_h.2 s hs, hFc.2 s hs, cross3_smul_right] at hds
      have hsmul0 : deriv h s • W s = 0 := by
        have hsub :=
          congrArg (fun v ↦ v - h s • cross3 (frameDarbouxVector F₁ F₂ F₃ s) (W s)) hds
        simpa [sub_self, add_sub_cancel_left] using hsub.symm
      have hd0 : deriv h s = 0 := (smul_eq_zero.mp hsmul0).resolve_right (hW0 s hs)
      rw [← hd0]; exact (hh.differentiableAt hnhds).hasDerivAt
    exact eq_of_hasDerivAt_zero_Ioo hdh0 hs₁ hs₂
  · by_cases hab : a < b
    · have hnhds := isOpen_Ioo.mem_nhds hs
      have hds := ((hh.differentiableAt hnhds).hasDerivAt.smul
        (hFc.1.differentiableAt hnhds).hasDerivAt).deriv
      change deriv (fun t ↦ h t • W t) s = h s • deriv W s + deriv h s • W s at hds
      have hdh0 : deriv h s = 0 :=
        ((hasDerivAt_const s (h s)).congr_of_eventuallyEq
          (Filter.eventually_of_mem hnhds fun t ht ↦ hconst t ht s hs)).deriv
      rw [hds, hdh0, zero_smul, add_zero, cross3_smul_right, hFc.2 s hs]
    · exact absurd (lt_trans hs.1 hs.2) hab

private lemma inner_const_of_relativeDeriv_eq_zero {W Fᵢ : ℝ → ℝ³} {a b s₀ : ℝ}
    (hs₀ : s₀ ∈ Ioo a b) (hW : DifferentiableOn ℝ W (Ioo a b))
    (hFᵢ : DifferentiableOn ℝ Fᵢ (Ioo a b))
    (hd0 : ∀ r ∈ Ioo a b, deriv (fun u ↦ ⟪W u, Fᵢ u⟫) r = 0) :
    ∀ t ∈ Ioo a b, ⟪W t, Fᵢ t⟫ = ⟪W s₀, Fᵢ s₀⟫ := fun t ht ↦ by
  refine eq_of_hasDerivAt_zero_Ioo (f := fun u ↦ ⟪W u, Fᵢ u⟫) (fun r hr ↦ ?_) ht hs₀
  have hnhds := isOpen_Ioo.mem_nhds hr
  have hd := (hW.differentiableAt hnhds).hasDerivAt.inner ℝ (hFᵢ.differentiableAt hnhds).hasDerivAt
  have h0 := hd0 r hr; rw [hd.deriv] at h0; rwa [h0] at hd

/-- A vector field $W$ along a differentiable moving right-handed frame $(F_1, F_2, F_3)$ on
$(a, b)$ is $F$-constant if and only if $W(s) = c_1 F_1(s) + c_2 F_2(s) + c_3 F_3(s)$ on $(a, b)$
for constants $c_1, c_2, c_3 \in \mathbb{R}$. -/
theorem isFConstantOn_iff_exists_const_coeffs {F₁ F₂ F₃ W : ℝ → ℝ³} {a b : ℝ}
    (hF : ∀ t ∈ Ioo a b, IsRightHandedFrame3 (F₁ t) (F₂ t) (F₃ t))
    (hF₁ : DifferentiableOn ℝ F₁ (Ioo a b)) (hF₂ : DifferentiableOn ℝ F₂ (Ioo a b))
    (hF₃ : DifferentiableOn ℝ F₃ (Ioo a b)) :
    IsFConstantOn F₁ F₂ F₃ W (Ioo a b) ↔
      ∃ c₁ c₂ c₃ : ℝ, ∀ s ∈ Ioo a b, W s = c₁ • F₁ s + c₂ • F₂ s + c₃ • F₃ s := by
  refine ⟨fun hFc ↦ ?_, fun ⟨c₁, c₂, c₃, hform⟩ ↦ ?_⟩
  · by_cases hab : a < b
    · let s₀ := (a + b) / 2
      have hs₀ : s₀ ∈ Ioo a b := ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
      refine ⟨⟪W s₀, F₁ s₀⟫, ⟪W s₀, F₂ s₀⟫, ⟪W s₀, F₃ s₀⟫, fun s hs ↦ ?_⟩
      have hrel := (isFConstantOn_iff_relativeDeriv_eq_zero hF hF₁ hF₂ hF₃ hFc.1).mp hFc
      have hc1 := inner_const_of_relativeDeriv_eq_zero hs₀ hFc.1 hF₁ fun r hr ↦ by
        have hin := congrArg (fun v ↦ ⟪v, F₁ r⟫) (hrel r hr)
        simp only [relativeDeriv_def, inner_add_left, real_inner_smul_left, (hF r hr).inner_t_t,
          (hF r hr).inner_n_t, (hF r hr).inner_b_t, mul_one, mul_zero, add_zero,
          inner_zero_left] at hin
        exact hin
      have hc2 := inner_const_of_relativeDeriv_eq_zero hs₀ hFc.1 hF₂ fun r hr ↦ by
        have hin := congrArg (fun v ↦ ⟪v, F₂ r⟫) (hrel r hr)
        simp only [relativeDeriv_def, inner_add_left, real_inner_smul_left, (hF r hr).inner_t_n,
          (hF r hr).inner_n_n, (hF r hr).inner_b_n, mul_one, mul_zero, add_zero, zero_add,
          inner_zero_left] at hin
        exact hin
      have hc3 := inner_const_of_relativeDeriv_eq_zero hs₀ hFc.1 hF₃ fun r hr ↦ by
        have hin := congrArg (fun v ↦ ⟪v, F₃ r⟫) (hrel r hr)
        simp only [relativeDeriv_def, inner_add_left, real_inner_smul_left, (hF r hr).inner_t_b,
          (hF r hr).inner_n_b, (hF r hr).inner_b_b, mul_one, mul_zero, add_zero, zero_add,
          inner_zero_left] at hin
        exact hin
      have hexp := (hF s hs).eq_inner_smul_add (W s)
      rw [real_inner_comm (W s) (F₁ s), real_inner_comm (W s) (F₂ s),
        real_inner_comm (W s) (F₃ s), hc1 s hs, hc2 s hs, hc3 s hs] at hexp; exact hexp
    · refine ⟨0, 0, 0, fun s hs ↦ absurd (lt_trans hs.1 hs.2) hab⟩
  · have hWdiff : DifferentiableOn ℝ W (Ioo a b) :=
      (((hF₁.const_smul c₁).add (hF₂.const_smul c₂)).add (hF₃.const_smul c₃)).congr
        fun s hs ↦ hform s hs
    refine ⟨hWdiff, fun s hs ↦ ?_⟩
    have hnhds := isOpen_Ioo.mem_nhds hs
    have heq := frame_deriv_equations hF hF₁ hF₂ hF₃ hs
    have hdsum := ((hF₁.differentiableAt hnhds).hasDerivAt.const_smul c₁).add
      ((hF₂.differentiableAt hnhds).hasDerivAt.const_smul c₂) |>.add
      ((hF₃.differentiableAt hnhds).hasDerivAt.const_smul c₃)
    have hdW : deriv W s = c₁ • deriv F₁ s + c₂ • deriv F₂ s + c₃ • deriv F₃ s :=
      (hdsum.congr_of_eventuallyEq
        (Filter.eventually_of_mem hnhds fun t ht ↦ hform t ht)).deriv
    rw [hdW, hform s hs, heq.1, heq.2.1, heq.2.2, cross3_add_right, cross3_add_right,
      cross3_smul_right, cross3_smul_right, cross3_smul_right]

/-- The real vector space $\mathfrak{X}_F(a, b)$ of $F$-constant vector fields on $(a, b)$,
realized as a `Submodule ℝ (Ioo a b → ℝ³)`. -/
noncomputable def FConstantSpace (F₁ F₂ F₃ : ℝ → ℝ³) (a b : ℝ) :
    Submodule ℝ (Ioo a b → ℝ³) where
  carrier := {W | ∃ W₀ : ℝ → ℝ³,
    IsFConstantOn F₁ F₂ F₃ W₀ (Ioo a b) ∧ ∀ s : Ioo a b, W s = W₀ s.1}
  zero_mem' := ⟨fun _ ↦ 0, IsFConstantOn.zero F₁ F₂ F₃ (Ioo a b), fun _ ↦ rfl⟩
  add_mem' := by
    rintro _ _ ⟨W₁, h₁, eq₁⟩ ⟨W₂, h₂, eq₂⟩
    exact ⟨fun s ↦ W₁ s + W₂ s, h₁.add h₂, fun s ↦ by simp [eq₁ s, eq₂ s]⟩
  smul_mem' := by
    rintro c _ ⟨W₀, h₀, eq₀⟩
    exact ⟨fun s ↦ c • W₀ s, h₀.smul c, fun s ↦ by simp [eq₀ s]⟩

/-- Membership characterization for `InnerProductGeometry.FConstantSpace`. -/
@[simp]
theorem mem_fConstantSpace_iff {F₁ F₂ F₃ : ℝ → ℝ³} {a b : ℝ} {W : Ioo a b → ℝ³} :
    W ∈ FConstantSpace F₁ F₂ F₃ a b ↔
      ∃ W₀ : ℝ → ℝ³, IsFConstantOn F₁ F₂ F₃ W₀ (Ioo a b) ∧ ∀ s : Ioo a b, W s = W₀ s.1 := by
  rfl

/-- On a nonempty open interval $(a, b)$ ($a < b$), the space $\mathfrak{X}_F(a, b)$ of
$F$-constant vector fields along a differentiable moving right-handed frame $(F_1, F_2, F_3)$ is
linearly isomorphic to $\mathbb{R}^3$. -/
noncomputable def fConstantLinearEquiv {F₁ F₂ F₃ : ℝ → ℝ³} {a b : ℝ} (hab : a < b)
    (hF : ∀ t ∈ Ioo a b, IsRightHandedFrame3 (F₁ t) (F₂ t) (F₃ t))
    (hF₁ : DifferentiableOn ℝ F₁ (Ioo a b)) (hF₂ : DifferentiableOn ℝ F₂ (Ioo a b))
    (hF₃ : DifferentiableOn ℝ F₃ (Ioo a b)) :
    (Fin 3 → ℝ) ≃ₗ[ℝ] FConstantSpace F₁ F₂ F₃ a b where
  toFun c :=
    ⟨fun s ↦ c 0 • F₁ s.1 + c 1 • F₂ s.1 + c 2 • F₃ s.1,
      ⟨fun s ↦ c 0 • F₁ s + c 1 • F₂ s + c 2 • F₃ s,
        (isFConstantOn_iff_exists_const_coeffs hF hF₁ hF₂ hF₃).mpr
          ⟨c 0, c 1, c 2, fun _ _ ↦ rfl⟩,
        fun _ ↦ rfl⟩⟩
  invFun W i :=
    ⟪W.1 ⟨(a + b) / 2, ⟨by linarith, by linarith⟩⟩,
      ![F₁ ((a + b) / 2), F₂ ((a + b) / 2), F₃ ((a + b) / 2)] i⟫
  left_inv c := by
    let s₀ : Ioo a b := ⟨(a + b) / 2, ⟨by linarith, by linarith⟩⟩
    have hfs := hF s₀.1 s₀.2
    ext i; fin_cases i
    · simp [s₀, inner_add_left, real_inner_smul_left, hfs.norm_t, hfs.inner_n_t, hfs.inner_b_t]
    · simp [s₀, inner_add_left, real_inner_smul_left, hfs.inner_t_n, hfs.norm_n, hfs.inner_b_n]
    · simp [s₀, inner_add_left, real_inner_smul_left, hfs.inner_t_b, hfs.inner_n_b, hfs.norm_b]
  right_inv W := by
    let s₀ : Ioo a b := ⟨(a + b) / 2, ⟨by linarith, by linarith⟩⟩
    obtain ⟨W₀, hFc₀, hW₀⟩ := W.2
    obtain ⟨c₁, c₂, c₃, hform⟩ :=
      (isFConstantOn_iff_exists_const_coeffs hF hF₁ hF₂ hF₃).mp hFc₀
    have hfs := hF s₀.1 s₀.2
    have hc₁ : ⟪W.1 s₀, F₁ s₀.1⟫ = c₁ := by
      rw [hW₀ s₀, hform s₀.1 s₀.2]
      simp [inner_add_left, real_inner_smul_left, hfs.norm_t, hfs.inner_n_t, hfs.inner_b_t]
    have hc₂ : ⟪W.1 s₀, F₂ s₀.1⟫ = c₂ := by
      rw [hW₀ s₀, hform s₀.1 s₀.2]
      simp [inner_add_left, real_inner_smul_left, hfs.inner_t_n, hfs.norm_n, hfs.inner_b_n]
    have hc₃ : ⟪W.1 s₀, F₃ s₀.1⟫ = c₃ := by
      rw [hW₀ s₀, hform s₀.1 s₀.2]
      simp [inner_add_left, real_inner_smul_left, hfs.inner_t_b, hfs.inner_n_b, hfs.norm_b]
    refine Subtype.ext (funext fun s ↦ ?_)
    simp [s₀, hc₁, hc₂, hc₃, hW₀ s, hform s.1 s.2]
  map_add' _ _ := Subtype.ext (funext fun _ ↦ by
    simp only [Pi.add_apply, Submodule.coe_add]; module)
  map_smul' _ _ := Subtype.ext (funext fun _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Submodule.coe_smul]; module)

/-- Evaluation of `InnerProductGeometry.fConstantLinearEquiv` at `s : Ioo a b`. -/
@[simp]
theorem fConstantLinearEquiv_apply_val {F₁ F₂ F₃ : ℝ → ℝ³} {a b : ℝ} (hab : a < b)
    (hF : ∀ t ∈ Ioo a b, IsRightHandedFrame3 (F₁ t) (F₂ t) (F₃ t))
    (hF₁ : DifferentiableOn ℝ F₁ (Ioo a b)) (hF₂ : DifferentiableOn ℝ F₂ (Ioo a b))
    (hF₃ : DifferentiableOn ℝ F₃ (Ioo a b)) (c : Fin 3 → ℝ) (s : Ioo a b) :
    (fConstantLinearEquiv hab hF hF₁ hF₂ hF₃ c).1 s =
      c 0 • F₁ s.1 + c 1 • F₂ s.1 + c 2 • F₃ s.1 := by
  rfl

/-- The real vector space $\mathfrak{X}_F(a, b)$ of $F$-constant vector fields on $(a, b)$
($a < b$) has dimension $3$. -/
theorem finrank_fConstantSpace {F₁ F₂ F₃ : ℝ → ℝ³} {a b : ℝ} (hab : a < b)
    (hF : ∀ t ∈ Ioo a b, IsRightHandedFrame3 (F₁ t) (F₂ t) (F₃ t))
    (hF₁ : DifferentiableOn ℝ F₁ (Ioo a b)) (hF₂ : DifferentiableOn ℝ F₂ (Ioo a b))
    (hF₃ : DifferentiableOn ℝ F₃ (Ioo a b)) :
    Module.finrank ℝ (FConstantSpace F₁ F₂ F₃ a b) = 3 := by
  rw [← (fConstantLinearEquiv hab hF hF₁ hF₂ hF₃).finrank_eq]; simp

/-- Differentiability of the Frenet frame `(T_α, N_α, B_α)` on an open interval `(a, b)` where `α`
is $C^3$ and has strictly positive Frenet curvature. -/
theorem differentiableOn_frenetFrame {α : ℝ → ℝ³} {a b : ℝ}
    (hα : ContDiffOn ℝ 3 α (Ioo a b)) (hκ : ∀ s ∈ Ioo a b, 0 < frenetCurvature α s) :
    DifferentiableOn ℝ (curveTangent α) (Ioo a b) ∧
      DifferentiableOn ℝ (principalNormal α) (Ioo a b) ∧
      DifferentiableOn ℝ (curveBinormal α) (Ioo a b) := by
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · obtain ⟨hreg, _⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
    exact (hasDerivAt_curveTangent ((hα.contDiffAt (isOpen_Ioo.mem_nhds hs)).of_le (by norm_num))
      hreg).differentiableAt.differentiableWithinAt
  · obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
    exact (hasDerivAt_principalNormal (hα.contDiffAt (isOpen_Ioo.mem_nhds hs)) hreg
      hacc).differentiableAt.differentiableWithinAt
  · obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
    exact (hasDerivAt_curveBinormal (hα.contDiffAt (isOpen_Ioo.mem_nhds hs)) hreg
      hacc).differentiableAt.differentiableWithinAt

/-- For a $C^3$ curve $\alpha$ on $(a, b)$ with $\kappa_\alpha > 0$, the Darboux vector of the
Frenet frame $(T_\alpha, N_\alpha, B_\alpha)$ equals $\|\alpha'(s)\| D_\alpha(s)$, where
$D_\alpha(s) = \tau_\alpha(s) T_\alpha(s) + \kappa_\alpha(s) B_\alpha(s)$. -/
theorem frameDarbouxVector_frenet_eq_smul_darbouxVector {α : ℝ → ℝ³} {a b s : ℝ}
    (hα : ContDiffOn ℝ 3 α (Ioo a b)) (hκ : ∀ t ∈ Ioo a b, 0 < frenetCurvature α t)
    (hs : s ∈ Ioo a b) :
    frameDarbouxVector (curveTangent α) (principalNormal α) (curveBinormal α) s =
      ‖deriv α s‖ • darbouxVector α s := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
  have hfs := isRightHandedFrame3_frenetFrame hreg hacc
  obtain ⟨hT, hN, hB⟩ := frenet_serret_equations (hα.contDiffAt (isOpen_Ioo.mem_nhds hs)) hreg hacc
  rw [frameDarbouxVector_def, hT, hN, hB, darbouxVector_def]
  simp only [inner_add_left, real_inner_smul_left, hfs.inner_t_b, hfs.inner_b_b, hfs.inner_n_t,
    hfs.inner_n_n]; module

/-- For a unit-speed $C^3$ curve $\alpha$ on $(a, b)$ with $\kappa_\alpha > 0$, the Darboux vector
of the Frenet frame equals
$D_\alpha(s) = \tau_\alpha(s) T_\alpha(s) + \kappa_\alpha(s) B_\alpha(s)$. -/
theorem frameDarbouxVector_frenet_eq_darbouxVector {α : ℝ → ℝ³} {a b s : ℝ}
    (hα : ContDiffOn ℝ 3 α (Ioo a b)) (hunit : ∀ t ∈ Ioo a b, ‖deriv α t‖ = 1)
    (hκ : ∀ t ∈ Ioo a b, 0 < frenetCurvature α t) (hs : s ∈ Ioo a b) :
    frameDarbouxVector (curveTangent α) (principalNormal α) (curveBinormal α) s =
      darbouxVector α s := by
  rw [frameDarbouxVector_frenet_eq_smul_darbouxVector hα hκ hs, hunit s hs, one_smul]

/-- At any parameter $s$ where $\gamma'(s) \neq 0$ and $(\gamma''(s))^\perp \neq 0$, the Euclidean
length of the Darboux vector $D_\gamma(s)$ is
$\omega(s) = \sqrt{\kappa_\gamma(s)^2 + \tau_\gamma(s)^2}$. -/
theorem norm_darbouxVector {γ : ℝ → ℝ³} {s : ℝ}
    (hreg : deriv γ s ≠ 0) (hacc : curveNormalAccel γ s ≠ 0) :
    ‖darbouxVector γ s‖ = √(frenetCurvature γ s ^ 2 + frenetTorsion γ s ^ 2) := by
  have hfs := isRightHandedFrame3_frenetFrame hreg hacc
  refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [Real.sq_sqrt (by positivity), ← real_inner_self_eq_norm_sq, darbouxVector_def]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hfs.inner_t_t, hfs.inner_t_b, hfs.inner_b_t, hfs.inner_b_b]; ring

/-- A vector field $W$ along $\alpha$ is a **normal vector field** on $I$ if $W(s)$ lies in the
normal plane $\mathrm{span}\{N_\alpha(s), B_\alpha(s)\}$ (equivalently
$\langle W(s), T_\alpha(s) \rangle = 0$) for every $s \in I$. -/
def IsNormalFieldOn (α W : ℝ → ℝ³) (I : Set ℝ) : Prop :=
  ∀ s ∈ I, ⟪W s, curveTangent α s⟫ = 0

/-- Definitional unfolding of `InnerProductGeometry.IsNormalFieldOn`. -/
theorem isNormalFieldOn_def (α W : ℝ → ℝ³) (I : Set ℝ) :
    IsNormalFieldOn α W I = (∀ s ∈ I, ⟪W s, curveTangent α s⟫ = 0) := by rfl

/-- Logical characterization of `InnerProductGeometry.IsNormalFieldOn`. -/
@[simp, grind =]
theorem isNormalFieldOn_iff {α W : ℝ → ℝ³} {I : Set ℝ} :
    IsNormalFieldOn α W I ↔ ∀ s ∈ I, ⟪W s, curveTangent α s⟫ = 0 := by rfl

/-- A vector field $W$ along $\alpha$ is an **osculating vector field** on $I$ if $W(s)$ lies in
the osculating plane $\mathrm{span}\{T_\alpha(s), N_\alpha(s)\}$ (equivalently
$\langle W(s), B_\alpha(s) \rangle = 0$) for every $s \in I$. -/
def IsOsculatingFieldOn (α W : ℝ → ℝ³) (I : Set ℝ) : Prop :=
  ∀ s ∈ I, ⟪W s, curveBinormal α s⟫ = 0

/-- Definitional unfolding of `InnerProductGeometry.IsOsculatingFieldOn`. -/
theorem isOsculatingFieldOn_def (α W : ℝ → ℝ³) (I : Set ℝ) :
    IsOsculatingFieldOn α W I = (∀ s ∈ I, ⟪W s, curveBinormal α s⟫ = 0) := by rfl

/-- Logical characterization of `InnerProductGeometry.IsOsculatingFieldOn`. -/
@[simp, grind =]
theorem isOsculatingFieldOn_iff {α W : ℝ → ℝ³} {I : Set ℝ} :
    IsOsculatingFieldOn α W I ↔ ∀ s ∈ I, ⟪W s, curveBinormal α s⟫ = 0 := by rfl

/-- A vector field $W$ along $\alpha$ is a **rectifying vector field** on $I$ if $W(s)$ lies in
the rectifying plane $\mathrm{span}\{T_\alpha(s), B_\alpha(s)\}$ (equivalently
$\langle W(s), N_\alpha(s) \rangle = 0$) for every $s \in I$. -/
def IsRectifyingFieldOn (α W : ℝ → ℝ³) (I : Set ℝ) : Prop :=
  ∀ s ∈ I, ⟪W s, principalNormal α s⟫ = 0

/-- Definitional unfolding of `InnerProductGeometry.IsRectifyingFieldOn`. -/
theorem isRectifyingFieldOn_def (α W : ℝ → ℝ³) (I : Set ℝ) :
    IsRectifyingFieldOn α W I = (∀ s ∈ I, ⟪W s, principalNormal α s⟫ = 0) := by rfl

/-- Logical characterization of `InnerProductGeometry.IsRectifyingFieldOn`. -/
@[simp, grind =]
theorem isRectifyingFieldOn_iff {α W : ℝ → ℝ³} {I : Set ℝ} :
    IsRectifyingFieldOn α W I ↔ ∀ s ∈ I, ⟪W s, principalNormal α s⟫ = 0 := by rfl

/-- A vector field $W : \mathbb{R} \to \mathbb{R}^3$ forms a constant angle with a fixed axis on
$(a, b)$ (`IsFrenetHelixOn W a b`) if there exist a unit vector $V \in \mathbb{R}^3$ and a
scalar $c \in \mathbb{R}$ such that $\langle W(s), V \rangle = c \|W(s)\|$ for all
$s \in (a, b)$. -/
def IsFrenetHelixOn (W : ℝ → ℝ³) (a b : ℝ) : Prop :=
  ∃ V : ℝ³, ‖V‖ = 1 ∧ ∃ c : ℝ, ∀ s ∈ Ioo a b, ⟪W s, V⟫ = c * ‖W s‖

/-- Definitional unfolding of `InnerProductGeometry.IsFrenetHelixOn`. -/
theorem isFrenetHelixOn_def (W : ℝ → ℝ³) (a b : ℝ) :
    IsFrenetHelixOn W a b =
      (∃ V : ℝ³, ‖V‖ = 1 ∧ ∃ c : ℝ, ∀ s ∈ Ioo a b, ⟪W s, V⟫ = c * ‖W s‖) := by rfl

/-- Logical characterization of `InnerProductGeometry.IsFrenetHelixOn`. -/
@[simp, grind =]
theorem isFrenetHelixOn_iff {W : ℝ → ℝ³} {a b : ℝ} :
    IsFrenetHelixOn W a b ↔
      ∃ V : ℝ³, ‖V‖ = 1 ∧ ∃ c : ℝ, ∀ s ∈ Ioo a b, ⟪W s, V⟫ = c * ‖W s‖ := by rfl

/-- Scale invariance of `InnerProductGeometry.IsFrenetHelixOn`: a nowhere-zero vector field $W$ on
$(a, b)$ forms a constant angle with a fixed direction if and only if its unit normalization
$s \mapsto \|W(s)\|^{-1} W(s)$ does. -/
theorem IsFrenetHelixOn.of_nonunit {W : ℝ → ℝ³} {a b : ℝ} (hW : ∀ s ∈ Ioo a b, W s ≠ 0) :
    IsFrenetHelixOn W a b ↔ IsFrenetHelixOn (fun s ↦ (‖W s‖)⁻¹ • W s) a b := by
  refine ⟨fun ⟨V, hV1, c, hc⟩ ↦ ⟨V, hV1, c, fun s hs ↦ ?_⟩,
    fun ⟨V, hV1, c, hc⟩ ↦ ⟨V, hV1, c, fun s hs ↦ ?_⟩⟩
  · have hn : ‖W s‖ ≠ 0 := norm_ne_zero_iff.mpr (hW s hs)
    have hunit : ‖(‖W s‖)⁻¹ • W s‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hn]
    rw [hunit, mul_one, real_inner_smul_left, hc s hs]; field_simp [hn]
  · have hn : ‖W s‖ ≠ 0 := norm_ne_zero_iff.mpr (hW s hs)
    have hunit : ‖(‖W s‖)⁻¹ • W s‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hn]
    have hcs := hc s hs; rw [hunit, mul_one, real_inner_smul_left] at hcs
    calc
      ⟪W s, V⟫ = ‖W s‖ * ((‖W s‖)⁻¹ * ⟪W s, V⟫) := by field_simp [hn]
      _ = ‖W s‖ * c := by rw [hcs]
      _ = c * ‖W s‖ := mul_comm _ _

/-- A curve $\alpha$ with nonvanishing Frenet curvature on $(a, b)$ is a slant helix on $(a, b)$ if
and only if its principal normal field $N_\alpha$ forms a constant angle with a fixed axis on
$(a, b)$. -/
theorem isSlantHelixOn_iff_frenetHelix_principalNormal {α : ℝ → ℝ³} {a b : ℝ}
    (hκ : ∀ s ∈ Ioo a b, frenetCurvature α s ≠ 0) :
    IsSlantHelixOn α (Ioo a b) ↔ IsFrenetHelixOn (principalNormal α) a b := by
  have hκpos : ∀ s ∈ Ioo a b, 0 < frenetCurvature α s := fun s hs ↦
    lt_of_le_of_ne (frenetCurvature_nonneg α s) (hκ s hs).symm
  have hN1 : ∀ s ∈ Ioo a b, ‖principalNormal α s‖ = 1 := fun s hs ↦
    norm_principalNormal (frenetCurvature_pos_iff.mp (hκpos s hs)).2
  rw [isSlantHelixOn_iff, isFrenetHelixOn_iff]
  refine ⟨fun ⟨_, V, hV1, c, hc⟩ ↦ ⟨V, hV1, c, fun s hs ↦ by rw [hN1 s hs, mul_one]; exact hc s hs⟩,
    fun ⟨V, hV1, c, hc⟩ ↦ ⟨hκpos, V, hV1, c, fun s hs ↦ ?_⟩⟩
  have hcs := hc s hs; rwa [hN1 s hs, mul_one] at hcs

/-- Non-vacuity witness: there exist a smooth nonplanar space curve $\alpha$ (with
$\kappa_\alpha > 0$ and $\tau_\alpha \neq 0$ on $(0, 3)$) and a unit Frenet-constant vector field
$W$ along $\alpha$ satisfying `InnerProductGeometry.IsFrenetHelixOn W 0 3`. -/
theorem exists_frenetHelixOn_nonplanar :
    ∃ α W : ℝ → ℝ³,
      ContDiff ℝ 3 α ∧
      (∀ s ∈ Ioo (0 : ℝ) 3, 0 < frenetCurvature α s) ∧
      (∃ s₀ ∈ Ioo (0 : ℝ) 3, frenetTorsion α s₀ ≠ 0) ∧
      IsFConstantOn (curveTangent α) (principalNormal α) (curveBinormal α) W (Ioo 0 3) ∧
      (∀ s ∈ Ioo (0 : ℝ) 3, ‖W s‖ = 1) ∧
      IsFrenetHelixOn W 0 3 := by
  let α := circularHelix 1 1
  have hα : ContDiff ℝ 3 α := contDiff_circularHelix 1 1
  have hκ : ∀ s ∈ Ioo (0 : ℝ) 3, 0 < frenetCurvature α s := fun s _ ↦ by
    dsimp [α]; rw [frenetCurvature_circularHelix zero_lt_one]; norm_num
  have hτ : ∃ s₀ ∈ Ioo (0 : ℝ) 3, frenetTorsion α s₀ ≠ 0 := by
    refine ⟨1, ⟨by norm_num, by norm_num⟩, ?_⟩
    dsimp [α]; rw [frenetTorsion_circularHelix zero_lt_one]; norm_num
  obtain ⟨hdT, hdN, hdB⟩ := differentiableOn_frenetFrame hα.contDiffOn hκ
  have hT_fc :
      IsFConstantOn (curveTangent α) (principalNormal α) (curveBinormal α)
        (curveTangent α) (Ioo 0 3) :=
    (isFConstantOn_iff_exists_const_coeffs
      (fun s hs ↦
        let ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
        isRightHandedFrame3_frenetFrame hreg hacc)
      hdT hdN hdB).mpr ⟨1, 0, 0, fun _ _ ↦ by simp⟩
  have hT1 : ∀ s ∈ Ioo (0 : ℝ) 3, ‖curveTangent α s‖ = 1 := fun s hs ↦
    norm_curveTangent (frenetCurvature_pos_iff.mp (hκ s hs)).1
  obtain ⟨V, hV1, c, hc⟩ :=
    isGeneralizedHelixOn_iff.mp (isGeneralizedHelixOn_circularHelix 1 1 (Ioo 0 3))
  refine ⟨α, curveTangent α, hα, hκ, hτ, hT_fc, hT1,
    V, hV1, c, fun s hs ↦ by rw [hT1 s hs, mul_one]; exact hc s hs⟩

private lemma inner_toLp_vec3 (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    ⟪(toLp 2 ![a₀, a₁, a₂] : ℝ³), toLp 2 ![b₀, b₁, b₂]⟫ = a₀ * b₀ + a₁ * b₁ + a₂ * b₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, ofLp_toLp, ofLp_toLp,
    Matrix.vec3_dotProduct]; dsimp only [Matrix.cons_val]

private lemma norm_sq_toLp_vec3 (a₀ a₁ a₂ : ℝ) :
    ‖(toLp 2 ![a₀, a₁, a₂] : ℝ³)‖ ^ 2 = a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp_vec3]; ring

private lemma hasDerivAt_toLp_vec3 {f₀ f₁ f₂ : ℝ → ℝ} {a₀ a₁ a₂ t : ℝ}
    (h₀ : HasDerivAt f₀ a₀ t) (h₁ : HasDerivAt f₁ a₁ t) (h₂ : HasDerivAt f₂ a₂ t) :
    HasDerivAt (fun s ↦ (toLp 2 ![f₀ s, f₁ s, f₂ s] : ℝ³))
      (toLp 2 ![a₀, a₁, a₂]) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt,
    hasFDerivWithinAt_euclidean]
  intro i
  have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ (toLp 2 ![a₀, a₁, a₂]) =
      ContinuousLinearMap.toSpanSingleton ℝ ((toLp 2 ![a₀, a₁, a₂] : ℝ³).ofLp i) := by
    ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]
  fin_cases i <;> assumption

private lemma deriv_twistedCubicCurve (t : ℝ) :
    deriv twistedCubicCurve t = toLp 2 ![1, t, t ^ 2] := by
  rw [funext twistedCubicCurve_def]
  exact (hasDerivAt_toLp_vec3 (hasDerivAt_id' t)
    (((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring))
    (((hasDerivAt_pow 3 t).div_const 3).congr_deriv (by ring))).deriv

private lemma deriv_deriv_twistedCubicCurve (t : ℝ) :
    deriv (deriv twistedCubicCurve) t = toLp 2 ![0, 1, 2 * t] := by
  rw [funext deriv_twistedCubicCurve]
  exact (hasDerivAt_toLp_vec3 (hasDerivAt_const t (1 : ℝ)) (hasDerivAt_id' t)
    ((hasDerivAt_pow 2 t).congr_deriv (by ring))).deriv

private lemma deriv3_twistedCubicCurve (t : ℝ) :
    deriv (deriv (deriv twistedCubicCurve)) t = toLp 2 ![0, 0, 2] := by
  rw [funext deriv_deriv_twistedCubicCurve]
  exact (hasDerivAt_toLp_vec3 (hasDerivAt_const t (0 : ℝ)) (hasDerivAt_const t (1 : ℝ))
    (((hasDerivAt_id' t).const_mul 2).congr_deriv (by ring))).deriv

private lemma twistedCubicCurve_ratio_eq_imp {t₁ t₂ : ℝ}
    (heq : frenetTorsion twistedCubicCurve t₁ / frenetCurvature twistedCubicCurve t₁ =
      frenetTorsion twistedCubicCurve t₂ / frenetCurvature twistedCubicCurve t₂) :
    (t₂ ^ 2 - t₁ ^ 2) * (1 - t₁ ^ 2 * t₂ ^ 2) = 0 := by
  have hsq_form : ∀ t : ℝ,
      (frenetTorsion twistedCubicCurve t / frenetCurvature twistedCubicCurve t) ^ 2 =
        4 * (1 + t ^ 2 + t ^ 4) ^ 3 / (1 + 4 * t ^ 2 + t ^ 4) ^ 3 := fun t ↦ by
    obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (frenetCurvature_twistedCubicCurve_pos t)
    have hcross : toLp 2 (ofLp (deriv twistedCubicCurve t) ⨯₃
        ofLp (deriv (deriv twistedCubicCurve) t)) = toLp 2 ![t ^ 2, -2 * t, 1] := by
      rw [deriv_twistedCubicCurve, deriv_deriv_twistedCubicCurve]
      ext i; fin_cases i <;>
      · dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ofLp_toLp,
          cross_apply, Matrix.cons_val]; ring
    have hnd : ‖deriv twistedCubicCurve t‖ = √(1 + t ^ 2 + t ^ 4) := by
      refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
      rw [Real.sq_sqrt (by positivity), deriv_twistedCubicCurve, norm_sq_toLp_vec3]; ring
    have hnc : ‖toLp 2 (ofLp (deriv twistedCubicCurve t) ⨯₃
        ofLp (deriv (deriv twistedCubicCurve) t))‖ = √(1 + 4 * t ^ 2 + t ^ 4) := by
      refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
      rw [Real.sq_sqrt (by positivity), hcross, norm_sq_toLp_vec3]; ring
    rw [frenetTorsion_eq_inner_crossProduct_div contDiff_twistedCubicCurve.contDiffAt hreg hacc,
      frenetCurvature_eq_norm_crossProduct_div, hnc, hnd, hcross,
      deriv3_twistedCubicCurve, inner_toLp_vec3]
    have ha : 0 < 1 + t ^ 2 + t ^ 4 := by positivity
    have hb : 0 < 1 + 4 * t ^ 2 + t ^ 4 := by positivity
    have hpa : (√(1 + t ^ 2 + t ^ 4) ^ 3) ^ 2 = (1 + t ^ 2 + t ^ 4) ^ 3 := by
      rw [← pow_mul, mul_comm 3 2, pow_mul, Real.sq_sqrt ha.le]
    rw [Real.sq_sqrt hb.le, div_pow, div_pow, div_pow, hpa, Real.sq_sqrt hb.le]
    field_simp [ha.ne', hb.ne']; ring
  have hsq := congrArg (· ^ 2) heq
  rw [hsq_form t₁, hsq_form t₂] at hsq
  set a₁ : ℝ := 1 + t₁ ^ 2 + t₁ ^ 4
  set b₁ : ℝ := 1 + 4 * t₁ ^ 2 + t₁ ^ 4
  set a₂ : ℝ := 1 + t₂ ^ 2 + t₂ ^ 4
  set b₂ : ℝ := 1 + 4 * t₂ ^ 2 + t₂ ^ 4
  have ha₁ : 0 < a₁ := by dsimp [a₁]; positivity
  have hb₁ : 0 < b₁ := by dsimp [b₁]; positivity
  have ha₂ : 0 < a₂ := by dsimp [a₂]; positivity
  have hb₂ : 0 < b₂ := by dsimp [b₂]; positivity
  have hcross : 4 * (a₁ * b₂) ^ 3 = 4 * (a₂ * b₁) ^ 3 := by
    rw [div_eq_div_iff (pow_ne_zero 3 hb₁.ne') (pow_ne_zero 3 hb₂.ne')] at hsq
    linear_combination hsq
  have hcube : (a₁ * b₂ - a₂ * b₁) *
      ((a₁ * b₂) ^ 2 + (a₁ * b₂) * (a₂ * b₁) + (a₂ * b₁) ^ 2) = 0 := by
    linear_combination hcross / 4
  have hpos : 0 < (a₁ * b₂) ^ 2 + (a₁ * b₂) * (a₂ * b₁) + (a₂ * b₁) ^ 2 := by positivity
  have hlin : a₁ * b₂ - a₂ * b₁ = 0 := (mul_eq_zero.mp hcube).resolve_right hpos.ne'
  have hfac : 3 * ((t₂ ^ 2 - t₁ ^ 2) * (1 - t₁ ^ 2 * t₂ ^ 2)) = 0 := by
    calc
      3 * ((t₂ ^ 2 - t₁ ^ 2) * (1 - t₁ ^ 2 * t₂ ^ 2)) = a₁ * b₂ - a₂ * b₁ := by
        dsimp [a₁, b₁, a₂, b₂]; ring
      _ = 0 := hlin
  exact (mul_eq_zero.mp hfac).resolve_left (by norm_num)

private lemma exists_three_distinct_sq_in_Ioo {a b : ℝ} (hab : a < b) :
    ∃ t₁ t₂ t₃ : ℝ, t₁ ∈ Ioo a b ∧ t₂ ∈ Ioo a b ∧ t₃ ∈ Ioo a b ∧
      t₁ ≠ 0 ∧ t₂ ^ 2 - t₁ ^ 2 ≠ 0 ∧ t₃ ^ 2 - t₁ ^ 2 ≠ 0 ∧ t₂ ^ 2 ≠ t₃ ^ 2 := by
  by_cases hb : 0 < b
  · let a' := max a 0
    have ha'b : a' < b := max_lt hab hb
    have ha'0 : 0 ≤ a' := le_max_right a 0
    let d := (b - a') / 4
    have hd : 0 < d := by dsimp [d]; linarith
    refine ⟨a' + d, a' + 2 * d, a' + 3 * d,
      ⟨lt_of_le_of_lt (le_max_left a 0) (by linarith), by dsimp [d]; linarith⟩,
      ⟨lt_of_le_of_lt (le_max_left a 0) (by linarith), by dsimp [d]; linarith⟩,
      ⟨lt_of_le_of_lt (le_max_left a 0) (by linarith), by dsimp [d]; linarith⟩,
      by linarith, ?_, ?_, ?_⟩
    · have : (a' + d) ^ 2 < (a' + 2 * d) ^ 2 := by nlinarith
      linarith
    · have : (a' + d) ^ 2 < (a' + 3 * d) ^ 2 := by nlinarith
      linarith
    · have : (a' + 2 * d) ^ 2 < (a' + 3 * d) ^ 2 := by nlinarith
      exact this.ne
  · push Not at hb
    let d := (b - a) / 4
    have hd : 0 < d := by dsimp [d]; linarith
    refine ⟨a + d, a + 2 * d, a + 3 * d,
      ⟨by linarith, by dsimp [d]; linarith⟩,
      ⟨by linarith, by dsimp [d]; linarith⟩,
      ⟨by linarith, by dsimp [d]; linarith⟩,
      by dsimp [d]; linarith, ?_, ?_, ?_⟩
    · have : (a + 2 * d) ^ 2 < (a + d) ^ 2 := by dsimp [d] at *; nlinarith
      linarith
    · have : (a + 3 * d) ^ 2 < (a + d) ^ 2 := by dsimp [d] at *; nlinarith
      linarith
    · have : (a + 3 * d) ^ 2 < (a + 2 * d) ^ 2 := by dsimp [d] at *; nlinarith
      exact this.ne'

/-- Counterexample: for every nonempty open interval $(a, b)$ ($a < b$), the unit tangent field of
the twisted cubic `InnerProductGeometry.twistedCubicCurve` does not satisfy
`InnerProductGeometry.IsFrenetHelixOn`. -/
theorem not_isFrenetHelixOn_twistedCubicCurve {a b : ℝ} (hab : a < b) :
    ¬ IsFrenetHelixOn (curveTangent twistedCubicCurve) a b := by
  intro ⟨V, hV1, c, hc⟩
  have hT1 : ∀ s, ‖curveTangent twistedCubicCurve s‖ = 1 := fun s ↦
    norm_curveTangent (frenetCurvature_pos_iff.mp (frenetCurvature_twistedCubicCurve_pos s)).1
  have hhel : IsGeneralizedHelixOn twistedCubicCurve (Ioo a b) :=
    isGeneralizedHelixOn_iff.mpr
      ⟨V, hV1, c, fun s hs ↦ by have h := hc s hs; rwa [hT1 s, mul_one] at h⟩
  obtain ⟨r, hr⟩ := (isGeneralizedHelixOn_Ioo_iff_torsion_div_curvature_const hab
    contDiff_twistedCubicCurve.contDiffOn
    (fun s _ ↦ frenetCurvature_twistedCubicCurve_pos s)).mp hhel
  obtain ⟨t₁, t₂, t₃, ht₁, ht₂, ht₃, ht₁0, h12, h13, h23⟩ := exists_three_distinct_sq_in_Ioo hab
  have heq12 := twistedCubicCurve_ratio_eq_imp ((hr t₁ ht₁).trans (hr t₂ ht₂).symm)
  have heq13 := twistedCubicCurve_ratio_eq_imp ((hr t₁ ht₁).trans (hr t₃ ht₃).symm)
  have hk12 : 1 - t₁ ^ 2 * t₂ ^ 2 = 0 := (mul_eq_zero.mp heq12).resolve_left h12
  have hk13 : 1 - t₁ ^ 2 * t₃ ^ 2 = 0 := (mul_eq_zero.mp heq13).resolve_left h13
  have hdiff : t₁ ^ 2 * (t₂ ^ 2 - t₃ ^ 2) = 0 := by linear_combination hk13 - hk12
  rcases mul_eq_zero.mp hdiff with ht1sq | htsq
  · exact pow_ne_zero 2 ht₁0 ht1sq
  · exact h23 (sub_eq_zero.mp htsq)

end InnerProductGeometry
