module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqi Chen, Yuri Nikolayevsky, Joseph A.
   Wolf, Shaoxiang Zhang, "Pseudo-Riemannian geodesic orbit nilmanifolds of signature
   $\boldsymbol{(n-2,2)}$", arXiv:2307.07937, https://arxiv.org/abs/2307.07937. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Generalized Cartan's Lemma and Pencils of Forms

This module proves the multilinear algebra lemmas on alternating $2$-forms and pencils of linear
maps used in the classification of geodesic orbit nilmanifolds of signature $(n - 2, 2)$:

* The wedge product `wedgeOne` of two real $1$-forms and the cyclic $3$-form vanishing predicate
  `WedgeTwoOneZero`.
* Generalized Cartan's Lemma for $r = 1$ (`cartan_lemma_one`) and $r = 2$ (`cartan_lemma_two`),
  together with codimension-$4$ kernel bounds.
* Evenness of the rank of an alternating $2$-form (`even_codim_ker_of_isAlt`), decomposability of
  rank-$2$ alternating $2$-forms (`exists_wedge_of_codim_ker_eq_two`), and the rank-$2$ pencil
  common-factor lemma (`exists_common_factor_of_rank_two_pencil`).
* The rank-$1$ linear map pencil lemma (`linearMap_rank_le_one_pencil`).

All results are proved under standard Lean axioms.

## Source correspondence

In `main.tex` (`arXiv:2307.07937`):
* Section 4 (generalized Cartan's Lemma `[Aga, Lemma 1]`): `cartan_lemma_one`, `cartan_lemma_two`,
  `finrank_ker_ge_sub_four_of_wedge_two`, `ker_le_ker_of_codim_four`.
* Section 4 (rank-$1$ linear pencil and rank-$2$ alternating pencil):
  `linearMap_rank_le_one_pencil`, `even_codim_ker_of_isAlt`, `exists_wedge_of_codim_ker_eq_two`,
  `exists_common_factor_of_rank_two_pencil`, `ker_inf_le_ker_of_wedge_common_factor`.
-/

public section

namespace Papers.arxiv_2307_07937

open LinearMap (BilinForm)
open scoped Matrix

/-! ### Wedge product of 1-forms and generalized Cartan's Lemma -/

section CartanLemma

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The alternating bilinear form $\alpha \wedge \beta$ defined by
$(\alpha \wedge \beta)(x, y) = \alpha(x)\beta(y) - \alpha(y)\beta(x)$. -/
def wedgeOne (α β : Module.Dual ℝ V) : BilinForm ℝ V :=
  LinearMap.mk₂ ℝ (fun x y ↦ α x * β y - α y * β x)
    (fun x₁ x₂ y ↦ by simp only [map_add]; ring)
    (fun c x y ↦ by simp only [map_smul, smul_eq_mul]; ring)
    (fun x y₁ y₂ ↦ by simp only [map_add]; ring)
    (fun c x y ↦ by simp only [map_smul, smul_eq_mul]; ring)

theorem wedgeOne_def (α β : Module.Dual ℝ V) :
    wedgeOne α β =
      LinearMap.mk₂ ℝ (fun x y ↦ α x * β y - α y * β x)
        (fun x₁ x₂ y ↦ by simp only [map_add]; ring)
        (fun c x y ↦ by simp only [map_smul, smul_eq_mul]; ring)
        (fun x y₁ y₂ ↦ by simp only [map_add]; ring)
        (fun c x y ↦ by simp only [map_smul, smul_eq_mul]; ring) := by rfl

@[simp]
theorem wedgeOne_apply (α β : Module.Dual ℝ V) (x y : V) :
    wedgeOne α β x y = α x * β y - α y * β x := by
  simp [wedgeOne]

/-- The wedge product of two $1$-forms is alternating. -/
theorem wedgeOne_isAlt (α β : Module.Dual ℝ V) : (wedgeOne α β).IsAlt :=
  fun x ↦ by simp

/-- The vanishing condition $\omega \wedge \alpha = 0$ for a bilinear form $\omega$ and a $1$-form
$\alpha$, written via cyclic summation. -/
def WedgeTwoOneZero (ω : BilinForm ℝ V) (α : Module.Dual ℝ V) : Prop :=
  ∀ x y z : V, ω x y * α z + ω y z * α x + ω z x * α y = 0

theorem wedgeTwoOneZero_def (ω : BilinForm ℝ V) (α : Module.Dual ℝ V) :
    WedgeTwoOneZero ω α =
      (∀ x y z : V, ω x y * α z + ω y z * α x + ω z x * α y = 0) := by rfl

@[simp]
theorem wedgeTwoOneZero_iff {ω : BilinForm ℝ V} {α : Module.Dual ℝ V} :
    WedgeTwoOneZero ω α ↔ ∀ x y z : V, ω x y * α z + ω y z * α x + ω z x * α y = 0 := Iff.rfl

private theorem exists_dual_vectors_of_linearIndependent {n : ℕ} {f : Fin n → Module.Dual ℝ V}
    (hli : LinearIndependent ℝ f) :
    ∃ v : Fin n → V, ∀ i j : Fin n, f i (v j) = if i = j then 1 else 0 := by
  let Φ : V →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun x i ↦ f i x
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun c x ↦ by ext i; simp }
  have hsurj : Function.Surjective Φ := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    obtain ⟨U, hU⟩ := Submodule.exists_isCompl (LinearMap.range Φ)
    have hUnt : U ≠ ⊥ := fun hbot ↦ by
      rw [hbot] at hU
      exact hne (eq_top_of_isCompl_bot hU)
    obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hUnt
    obtain ⟨k, hk⟩ : ∃ k : Fin n, u k ≠ 0 := by
      by_contra h; push Not at h; exact hu0 (funext h)
    let projU : (Fin n → ℝ) →ₗ[ℝ] U := U.projectionOnto (LinearMap.range Φ) hU.symm
    let ψ : (Fin n → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj k).comp (U.subtype.comp projU)
    have hψu : ψ u ≠ 0 := by
      change (U.subtype (projU u)) k ≠ 0
      have hpu : projU u = ⟨u, huU⟩ := U.projectionOnto_apply_left hU.symm ⟨u, huU⟩
      rw [hpu]
      exact hk
    have hψΦ : ∀ x : V, ψ (Φ x) = 0 := fun x ↦ by
      change (U.subtype (projU (Φ x))) k = 0
      have h0 : projU (Φ x) = 0 :=
        U.projectionOnto_apply_right hU.symm ⟨Φ x, LinearMap.mem_range_self Φ x⟩
      simp [h0]
    let c : Fin n → ℝ := fun i ↦ ψ (Pi.single i 1)
    have hsum : ∑ i : Fin n, c i • f i = 0 := by
      ext x
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
      have hdecomp : Φ x = ∑ i : Fin n, f i x • Pi.single i (1 : ℝ) := by
        ext j; simp [Φ, Pi.single_apply]
      have := hψΦ x
      rw [hdecomp, map_sum] at this
      simp only [map_smul, smul_eq_mul] at this
      simpa [c, mul_comm] using this
    have hc0 : ∀ i : Fin n, c i = 0 := fun i ↦
      (Fintype.linearIndependent_iff.mp hli c hsum) i
    apply hψu
    have hu_dec : u = ∑ i : Fin n, u i • Pi.single i (1 : ℝ) := by
      ext j; simp [Pi.single_apply]
    rw [hu_dec, map_sum]
    simp [c, hc0]
  choose v hv using fun j : Fin n ↦ hsurj (Pi.single j 1)
  exact ⟨v, fun i j ↦ by
    have := congrFun (hv j) i
    simpa [Φ, Pi.single_apply, eq_comm] using this⟩

private theorem isAlt_swap {ω : BilinForm ℝ V} (hω : ω.IsAlt) (x y : V) :
    ω x y = -ω y x := by
  have := hω.neg_eq x y
  linarith

/-- **Generalized Cartan's Lemma ($r = 1$)**: if $\omega$ is an alternating $2$-form and
$\alpha \ne 0$ satisfies $\omega \wedge \alpha = 0$, then $\omega = \gamma \wedge \alpha$ for
some $1$-form $\gamma$. -/
theorem cartan_lemma_one {ω : BilinForm ℝ V} (hω : ω.IsAlt) {α : Module.Dual ℝ V} (hα : α ≠ 0)
    (h : WedgeTwoOneZero ω α) :
    ∃ γ : Module.Dual ℝ V, ω = wedgeOne γ α := by
  obtain ⟨u, hu⟩ : ∃ u : V, α u ≠ 0 := by
    by_contra h0; push Not at h0; exact hα (LinearMap.ext h0)
  let v₀ : V := (α u)⁻¹ • u
  have hv₀ : α v₀ = 1 := by simp [v₀, inv_mul_cancel₀ hu]
  refine ⟨BilinForm.flipHom ω v₀, LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_⟩
  have hxyz := h x y v₀
  rw [hv₀, mul_one, isAlt_swap hω v₀ x] at hxyz
  simp only [wedgeOne_apply, BilinForm.flip_apply]
  linarith

/-- **Generalized Cartan's Lemma ($r = 2$)**: if $\omega_1, \omega_2$ are alternating $2$-forms and
$\xi, \eta$ are linearly independent $1$-forms satisfying $\omega_1 \wedge \xi + \omega_2 \wedge
\eta = 0$, then there exist $1$-forms $\gamma_{11}, \gamma_{12}, \gamma_{22}$ such that
$\omega_1 = \gamma_{11} \wedge \xi + \gamma_{12} \wedge \eta$ and
$\omega_2 = \gamma_{12} \wedge \xi + \gamma_{22} \wedge \eta$. -/
theorem cartan_lemma_two {ω₁ ω₂ : BilinForm ℝ V} (hω₁ : ω₁.IsAlt) (hω₂ : ω₂.IsAlt)
    {ξ η : Module.Dual ℝ V} (hli : LinearIndependent ℝ ![ξ, η])
    (h : ∀ x y z : V,
      (ω₁ x y * ξ z + ω₁ y z * ξ x + ω₁ z x * ξ y) +
        (ω₂ x y * η z + ω₂ y z * η x + ω₂ z x * η y) = 0) :
    ∃ γ₁₁ γ₁₂ γ₂₂ : Module.Dual ℝ V,
      ω₁ = wedgeOne γ₁₁ ξ + wedgeOne γ₁₂ η ∧
      ω₂ = wedgeOne γ₁₂ ξ + wedgeOne γ₂₂ η := by
  obtain ⟨v, hv⟩ := exists_dual_vectors_of_linearIndependent hli
  let v₁ := v 0
  let v₂ := v 1
  have hξ₁ : ξ v₁ = 1 := by simpa [v₁] using hv 0 0
  have hη₁ : η v₁ = 0 := by simpa [v₁] using hv 1 0
  have hξ₂ : ξ v₂ = 0 := by simpa [v₂] using hv 0 1
  have hη₂ : η v₂ = 1 := by simpa [v₂] using hv 1 1
  have hK₁ : ∀ x₀ y₀ : V, ξ x₀ = 0 → η x₀ = 0 → ξ y₀ = 0 → η y₀ = 0 → ω₁ x₀ y₀ = 0 := by
    intro x₀ y₀ hx1 hx2 hy1 hy2
    simpa [hξ₁, hη₁, hx1, hx2, hy1, hy2] using h x₀ y₀ v₁
  have hK₂ : ∀ x₀ y₀ : V, ξ x₀ = 0 → η x₀ = 0 → ξ y₀ = 0 → η y₀ = 0 → ω₂ x₀ y₀ = 0 := by
    intro x₀ y₀ hx1 hx2 hy1 hy2
    simpa [hξ₂, hη₂, hx1, hx2, hy1, hy2] using h x₀ y₀ v₂
  have hK12 : ∀ x₀ : V, ξ x₀ = 0 → η x₀ = 0 → ω₁ x₀ v₂ = ω₂ x₀ v₁ := by
    intro x₀ hx1 hx2
    have := h x₀ v₁ v₂
    simp only [hξ₁, hη₁, hξ₂, hη₂, hx1, hx2, mul_zero, mul_one, add_zero, zero_add] at this
    rw [isAlt_swap hω₁ v₂ x₀] at this
    linarith
  let γ₁₁ : Module.Dual ℝ V := BilinForm.flipHom ω₁ v₁ + (ω₁ v₁ v₂) • η
  let γ₁₂ : Module.Dual ℝ V := BilinForm.flipHom ω₁ v₂
  let γ₂₂ : Module.Dual ℝ V := BilinForm.flipHom ω₂ v₂
  refine ⟨γ₁₁, γ₁₂, γ₂₂, ?_, ?_⟩
  · ext x y
    let x₀ := x - ξ x • v₁ - η x • v₂
    let y₀ := y - ξ y • v₁ - η y • v₂
    have hx₀1 : ξ x₀ = 0 := by simp [x₀, hξ₁, hξ₂]
    have hx₀2 : η x₀ = 0 := by simp [x₀, hη₁, hη₂]
    have hy₀1 : ξ y₀ = 0 := by simp [y₀, hξ₁, hξ₂]
    have hy₀2 : η y₀ = 0 := by simp [y₀, hη₁, hη₂]
    have hx : x = x₀ + ξ x • v₁ + η x • v₂ := by simp only [x₀]; abel
    have hy : y = y₀ + ξ y • v₁ + η y • v₂ := by simp only [y₀]; abel
    have hxy0 := hK₁ x₀ y₀ hx₀1 hx₀2 hy₀1 hy₀2
    have h1 : ω₁ x y =
        ξ y * ω₁ x₀ v₁ + η y * ω₁ x₀ v₂ - ξ x * ω₁ y₀ v₁ - η x * ω₁ y₀ v₂ +
          (ξ x * η y - η x * ξ y) * ω₁ v₁ v₂ := by
      conv_lhs => rw [hx, hy]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hxy0, hω₁.self_eq_zero, isAlt_swap hω₁ v₁ y₀, isAlt_swap hω₁ v₂ y₀,
        isAlt_swap hω₁ v₂ v₁]
      ring
    have hγx1 : ω₁ x v₁ = ω₁ x₀ v₁ - η x * ω₁ v₁ v₂ := by
      conv_lhs => rw [hx]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hω₁.self_eq_zero, isAlt_swap hω₁ v₂ v₁]
      ring
    have hγy1 : ω₁ y v₁ = ω₁ y₀ v₁ - η y * ω₁ v₁ v₂ := by
      conv_lhs => rw [hy]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hω₁.self_eq_zero, isAlt_swap hω₁ v₂ v₁]
      ring
    have hγx2 : ω₁ x v₂ = ω₁ x₀ v₂ + ξ x * ω₁ v₁ v₂ := by
      conv_lhs => rw [hx]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hω₁.self_eq_zero]
      ring
    have hγy2 : ω₁ y v₂ = ω₁ y₀ v₂ + ξ y * ω₁ v₁ v₂ := by
      conv_lhs => rw [hy]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hω₁.self_eq_zero]
      ring
    simp only [LinearMap.add_apply, wedgeOne_apply, γ₁₁, γ₁₂, LinearMap.smul_apply, smul_eq_mul,
      BilinForm.flip_apply]
    rw [h1, hγx1, hγy1, hγx2, hγy2]
    ring
  · ext x y
    let x₀ := x - ξ x • v₁ - η x • v₂
    let y₀ := y - ξ y • v₁ - η y • v₂
    have hx₀1 : ξ x₀ = 0 := by simp [x₀, hξ₁, hξ₂]
    have hx₀2 : η x₀ = 0 := by simp [x₀, hη₁, hη₂]
    have hy₀1 : ξ y₀ = 0 := by simp [y₀, hξ₁, hξ₂]
    have hy₀2 : η y₀ = 0 := by simp [y₀, hη₁, hη₂]
    have hx : x = x₀ + ξ x • v₁ + η x • v₂ := by simp only [x₀]; abel
    have hy : y = y₀ + ξ y • v₁ + η y • v₂ := by simp only [y₀]; abel
    have hxy0 := hK₂ x₀ y₀ hx₀1 hx₀2 hy₀1 hy₀2
    have hx12 := hK12 x₀ hx₀1 hx₀2
    have hy12 := hK12 y₀ hy₀1 hy₀2
    have h2 : ω₂ x y =
        ξ y * ω₂ x₀ v₁ + η y * ω₂ x₀ v₂ - ξ x * ω₂ y₀ v₁ - η x * ω₂ y₀ v₂ +
          (ξ x * η y - η x * ξ y) * ω₂ v₁ v₂ := by
      conv_lhs => rw [hx, hy]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hxy0, hω₂.self_eq_zero, isAlt_swap hω₂ v₁ y₀, isAlt_swap hω₂ v₂ y₀,
        isAlt_swap hω₂ v₂ v₁]
      ring
    have hγx2 : ω₁ x v₂ = ω₂ x₀ v₁ + ξ x * ω₁ v₁ v₂ := by
      conv_lhs => rw [hx]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hω₁.self_eq_zero, hx12]
      ring
    have hγy2 : ω₁ y v₂ = ω₂ y₀ v₁ + ξ y * ω₁ v₁ v₂ := by
      conv_lhs => rw [hy]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hω₁.self_eq_zero, hy12]
      ring
    have hδx2 : ω₂ x v₂ = ω₂ x₀ v₂ + ξ x * ω₂ v₁ v₂ := by
      conv_lhs => rw [hx]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hω₂.self_eq_zero]
      ring
    have hδy2 : ω₂ y v₂ = ω₂ y₀ v₂ + ξ y * ω₂ v₁ v₂ := by
      conv_lhs => rw [hy]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hω₂.self_eq_zero]
      ring
    simp only [LinearMap.add_apply, wedgeOne_apply, γ₁₂, γ₂₂, BilinForm.flip_apply]
    rw [h2, hγx2, hγy2, hδx2, hδy2]
    ring

private theorem finrank_le_finrank_inf_ker_add_one [FiniteDimensional ℝ V]
    (W : Submodule ℝ V) (f : Module.Dual ℝ V) :
    Module.finrank ℝ W ≤ Module.finrank ℝ (W ⊓ LinearMap.ker f : Submodule ℝ V) + 1 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (f.comp W.subtype)
  have hrange : Module.finrank ℝ (LinearMap.range (f.comp W.subtype)) ≤ 1 := by
    have := Submodule.finrank_le (LinearMap.range (f.comp W.subtype))
    simpa [Module.finrank_self] using this
  have hmap : (LinearMap.ker (f.comp W.subtype)).map W.subtype = W ⊓ LinearMap.ker f := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply,
      Submodule.coe_subtype, Submodule.mem_inf]
    exact ⟨fun ⟨⟨y, hyW⟩, hyf, hyx⟩ ↦ ⟨hyx ▸ hyW, hyx ▸ hyf⟩,
      fun ⟨hxW, hxf⟩ ↦ ⟨⟨x, hxW⟩, hxf, rfl⟩⟩
  have hker : Module.finrank ℝ (LinearMap.ker (f.comp W.subtype)) =
      Module.finrank ℝ (W ⊓ LinearMap.ker f : Submodule ℝ V) := by
    rw [← hmap, Submodule.finrank_map_subtype_eq]
  omega

/-- The common kernel of $\gamma_{11}, \gamma_{12}, \xi, \eta$ lies in the kernel of
$\gamma_{11} \wedge \xi + \gamma_{12} \wedge \eta$. -/
theorem ker_inf_le_ker_of_wedge_two {ω : BilinForm ℝ V} {γ₁₁ γ₁₂ ξ η : Module.Dual ℝ V}
    (hω : ω = wedgeOne γ₁₁ ξ + wedgeOne γ₁₂ η) :
    LinearMap.ker γ₁₁ ⊓ LinearMap.ker γ₁₂ ⊓ LinearMap.ker ξ ⊓ LinearMap.ker η ≤
      LinearMap.ker ω := by
  intro x hx
  rcases hx with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  change γ₁₁ x = 0 at h1
  change γ₁₂ x = 0 at h2
  change ξ x = 0 at h3
  change η x = 0 at h4
  change ω x = 0
  ext y
  simp [hω, h1, h2, h3, h4]

/-- If $\omega = \gamma_{11} \wedge \xi + \gamma_{12} \wedge \eta$ on a finite-dimensional space,
then $\mathrm{codim}(\ker \omega) \le 4$. -/
theorem finrank_ker_ge_sub_four_of_wedge_two [FiniteDimensional ℝ V]
    {ω : BilinForm ℝ V} {γ₁₁ γ₁₂ ξ η : Module.Dual ℝ V}
    (hω : ω = wedgeOne γ₁₁ ξ + wedgeOne γ₁₂ η) :
    Module.finrank ℝ V - Module.finrank ℝ (LinearMap.ker ω) ≤ 4 := by
  have h1 := finrank_le_finrank_inf_ker_add_one (⊤ : Submodule ℝ V) γ₁₁
  have h2 := finrank_le_finrank_inf_ker_add_one (LinearMap.ker γ₁₁) γ₁₂
  have h3 := finrank_le_finrank_inf_ker_add_one (LinearMap.ker γ₁₁ ⊓ LinearMap.ker γ₁₂) ξ
  have h4 := finrank_le_finrank_inf_ker_add_one
    (LinearMap.ker γ₁₁ ⊓ LinearMap.ker γ₁₂ ⊓ LinearMap.ker ξ) η
  rw [top_inf_eq, finrank_top] at h1
  have hle : Module.finrank ℝ
      (LinearMap.ker γ₁₁ ⊓ LinearMap.ker γ₁₂ ⊓ LinearMap.ker ξ ⊓ LinearMap.ker η : Submodule ℝ V) ≤
      Module.finrank ℝ (LinearMap.ker ω) :=
    Submodule.finrank_mono (ker_inf_le_ker_of_wedge_two hω)
  omega

/-- If $\omega = \gamma_{11} \wedge \xi + \gamma_{12} \wedge \eta$ has rank $4$ (i.e.
$\mathrm{codim}(\ker \omega) = 4$), then
$\ker \omega = \ker \gamma_{11} \cap \ker \gamma_{12} \cap \ker \xi \cap \ker \eta \le
\ker \xi \cap \ker \eta$. -/
theorem ker_le_ker_of_codim_four [FiniteDimensional ℝ V]
    {ω : BilinForm ℝ V} {γ₁₁ γ₁₂ ξ η : Module.Dual ℝ V}
    (hω : ω = wedgeOne γ₁₁ ξ + wedgeOne γ₁₂ η)
    (hcodim : Module.finrank ℝ V - Module.finrank ℝ (LinearMap.ker ω) = 4) :
    LinearMap.ker ω =
        LinearMap.ker γ₁₁ ⊓ LinearMap.ker γ₁₂ ⊓ LinearMap.ker ξ ⊓ LinearMap.ker η ∧
      LinearMap.ker ω ≤ LinearMap.ker ξ ⊓ LinearMap.ker η := by
  let I := LinearMap.ker γ₁₁ ⊓ LinearMap.ker γ₁₂ ⊓ LinearMap.ker ξ ⊓ LinearMap.ker η
  have hsub : I ≤ LinearMap.ker ω := ker_inf_le_ker_of_wedge_two hω
  have h1 := finrank_le_finrank_inf_ker_add_one (⊤ : Submodule ℝ V) γ₁₁
  have h2 := finrank_le_finrank_inf_ker_add_one (LinearMap.ker γ₁₁) γ₁₂
  have h3 := finrank_le_finrank_inf_ker_add_one (LinearMap.ker γ₁₁ ⊓ LinearMap.ker γ₁₂) ξ
  have h4 := finrank_le_finrank_inf_ker_add_one
    (LinearMap.ker γ₁₁ ⊓ LinearMap.ker γ₁₂ ⊓ LinearMap.ker ξ) η
  rw [top_inf_eq, finrank_top] at h1
  have hfin : Module.finrank ℝ (LinearMap.ker ω) ≤ Module.finrank ℝ I := by
    change Module.finrank ℝ (LinearMap.ker ω) ≤ Module.finrank ℝ
      (LinearMap.ker γ₁₁ ⊓ LinearMap.ker γ₁₂ ⊓ LinearMap.ker ξ ⊓ LinearMap.ker η : Submodule ℝ V)
    omega
  have heq : LinearMap.ker ω = I := (Submodule.eq_of_le_of_finrank_le hsub hfin).symm
  refine ⟨heq, ?_⟩
  rw [heq]
  exact le_inf (inf_le_left.trans inf_le_right) inf_le_right

end CartanLemma

/-! ### Even rank of alternating 2-forms and rank-2 pencil lemma -/

section RankTwoPencil

private theorem symp_split_pair {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {ω : BilinForm ℝ V} (hω : ω.IsAlt)
    {x y : V} (hxy : ω x y = 1) :
    let U : Submodule ℝ V := LinearMap.ker (ω x) ⊓ LinearMap.ker (ω y)
    Module.finrank ℝ U + 2 = Module.finrank ℝ V ∧
      Module.finrank ℝ (LinearMap.ker (ω.restrict U)) = Module.finrank ℝ (LinearMap.ker ω) := by
  intro U
  let P : Submodule ℝ V := Submodule.span ℝ {x, y}
  have hli : LinearIndependent ℝ ![x, y] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : ω x (∑ i : Fin 2, c i • ![x, y] i) = 0 := by rw [hc, map_zero]
    have h1 : ω y (∑ i : Fin 2, c i • ![x, y] i) = 0 := by rw [hc, map_zero]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
      smul_eq_mul, hω.self_eq_zero, hxy, isAlt_swap hω y x] at h0 h1
    have hc0 : c 0 = 0 := by linarith
    have hc1 : c 1 = 0 := by linarith
    intro i; fin_cases i <;> simp [hc0, hc1]
  have hdisj : Disjoint P U := by
    rw [Submodule.disjoint_def]
    intro z hzP hzU
    rw [Submodule.mem_span_pair] at hzP
    rcases hzP with ⟨a, b, rfl⟩
    have hx0 : ω x (a • x + b • y) = 0 := hzU.1
    have hy0 : ω y (a • x + b • y) = 0 := hzU.2
    simp only [map_add, map_smul, smul_eq_mul, hω.self_eq_zero, hxy, isAlt_swap hω y x] at hx0 hy0
    have ha : a = 0 := by linarith
    have hb : b = 0 := by linarith
    simp [ha, hb]
  have hsup : P ⊔ U = ⊤ := by
    rw [eq_top_iff]
    intro z _
    let u := z + (ω y z) • x - (ω x z) • y
    have hu : u ∈ U := by
      refine ⟨?_, ?_⟩
      · change ω x u = 0
        simp [u, hω.self_eq_zero, hxy]
      · change ω y u = 0
        simp [u, hω.self_eq_zero, isAlt_swap hω y x, hxy]
    have hp : -(ω y z) • x + (ω x z) • y ∈ P :=
      Submodule.mem_span_pair.mpr ⟨-ω y z, ω x z, rfl⟩
    have hz : z = (-(ω y z) • x + (ω x z) • y) + u := by
      simp only [u, neg_smul]; abel
    rw [hz]
    exact Submodule.add_mem_sup hp hu
  have hPdim : Module.finrank ℝ P = 2 := by
    have hrange : Set.range ![x, y] = {x, y} := by
      ext v; simp [or_comm]
    rw [show P = Submodule.span ℝ (Set.range ![x, y]) by rw [hrange],
      finrank_span_eq_card hli, Fintype.card_fin]
  have hdim : Module.finrank ℝ U + 2 = Module.finrank ℝ V := by
    have := Submodule.finrank_sup_add_finrank_inf_eq P U
    rw [hsup, hdisj.eq_bot, finrank_top, finrank_bot, add_zero, hPdim] at this
    omega
  have hker_map : (LinearMap.ker (ω.restrict U)).map U.subtype = LinearMap.ker ω := by
    ext z
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype]
    constructor
    · rintro ⟨⟨u, huU⟩, huk, rfl⟩
      ext w
      let u' := w + (ω y w) • x - (ω x w) • y
      have hu' : u' ∈ U := ⟨by change ω x u' = 0; simp [u', hω.self_eq_zero, hxy],
        by change ω y u' = 0; simp [u', hω.self_eq_zero, isAlt_swap hω y x, hxy]⟩
      have hw : w = u' - (ω y w) • x + (ω x w) • y := by simp only [u']; abel
      have hux : ω u x = 0 := by rw [isAlt_swap hω]; simpa using huU.1
      have huy : ω u y = 0 := by rw [isAlt_swap hω]; simpa using huU.2
      have huu' : ω u u' = 0 := by
        have := LinearMap.congr_fun huk ⟨u', hu'⟩
        simpa using this
      rw [hw]
      simp [hux, huy, huu']
    · intro hz
      have hzU : z ∈ U := ⟨by change ω x z = 0; rw [isAlt_swap hω]; simp [hz],
        by change ω y z = 0; rw [isAlt_swap hω]; simp [hz]⟩
      refine ⟨⟨z, hzU⟩, ?_, rfl⟩
      ext ⟨u, huU⟩
      change ω z u = 0
      simp [hz]
  exact ⟨hdim, by rw [← hker_map, Submodule.finrank_map_subtype_eq]⟩

universe u

/-- The rank $\mathrm{codim}(\ker \omega)$ of an alternating real bilinear form on a
finite-dimensional vector space is even. -/
theorem even_codim_ker_of_isAlt {V : Type u} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {ω : BilinForm ℝ V} (hω : ω.IsAlt) :
    Even (Module.finrank ℝ V - Module.finrank ℝ (LinearMap.ker ω)) := by
  suffices h : ∀ (n : ℕ) (W : Type u) [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
      (ω : BilinForm ℝ W), ω.IsAlt → Module.finrank ℝ W = n →
      Even (Module.finrank ℝ W - Module.finrank ℝ (LinearMap.ker ω)) from
    h (Module.finrank ℝ V) V ω hω rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ _ ω hω hn
    by_cases h0 : ω = 0
    · subst h0
      have hker : LinearMap.ker (0 : BilinForm ℝ W) = ⊤ := LinearMap.ker_zero
      rw [hker, finrank_top, Nat.sub_self]
      exact ⟨0, rfl⟩
    · obtain ⟨x, y, hxy⟩ : ∃ x y : W, ω x y ≠ 0 := by
        by_contra hall; push Not at hall
        exact h0 (LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ hall a b)
      let y' := (ω x y)⁻¹ • y
      have hxy' : ω x y' = 1 := by simp [y', inv_mul_cancel₀ hxy]
      let U : Submodule ℝ W := LinearMap.ker (ω x) ⊓ LinearMap.ker (ω y')
      have hsp := symp_split_pair hω hxy'
      have hdim : Module.finrank ℝ U + 2 = Module.finrank ℝ W := hsp.1
      have hker : Module.finrank ℝ (LinearMap.ker (ω.restrict U)) =
          Module.finrank ℝ (LinearMap.ker ω) := hsp.2
      have hlt : Module.finrank ℝ U < n := by omega
      have hUalt : (ω.restrict U).IsAlt := fun u ↦ hω u.1
      have hev := ih (Module.finrank ℝ U) hlt U (ω.restrict U) hUalt rfl
      have hle : Module.finrank ℝ (LinearMap.ker (ω.restrict U)) ≤ Module.finrank ℝ U :=
        Submodule.finrank_le _
      have heq : Module.finrank ℝ W - Module.finrank ℝ (LinearMap.ker ω) =
          (Module.finrank ℝ U - Module.finrank ℝ (LinearMap.ker (ω.restrict U))) + 2 := by
        omega
      rw [heq]
      exact hev.add even_two

/-- An alternating $2$-form of rank $2$ ($\mathrm{codim}(\ker \omega) = 2$) is decomposable:
$\omega = \alpha \wedge \beta$ for linearly independent $1$-forms $\alpha, \beta$. -/
theorem exists_wedge_of_codim_ker_eq_two {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {ω : BilinForm ℝ V} (hω : ω.IsAlt)
    (hcodim : Module.finrank ℝ V - Module.finrank ℝ (LinearMap.ker ω) = 2) :
    ∃ α β : Module.Dual ℝ V, LinearIndependent ℝ ![α, β] ∧ ω = wedgeOne α β := by
  have hne : ω ≠ 0 := by
    intro h0; subst h0
    rw [LinearMap.ker_zero, finrank_top, Nat.sub_self] at hcodim
    omega
  obtain ⟨x, y, hxy⟩ : ∃ x y : V, ω x y ≠ 0 := by
    by_contra hall; push Not at hall
    exact hne (LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ hall a b)
  let y' := (ω x y)⁻¹ • y
  have hxy' : ω x y' = 1 := by simp [y', inv_mul_cancel₀ hxy]
  let U : Submodule ℝ V := LinearMap.ker (ω x) ⊓ LinearMap.ker (ω y')
  obtain ⟨hdim, hker⟩ := symp_split_pair hω hxy'
  have hUker : LinearMap.ker (ω.restrict U) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    change Module.finrank ℝ U + 2 = Module.finrank ℝ V at hdim
    change Module.finrank ℝ (LinearMap.ker (ω.restrict U)) =
      Module.finrank ℝ (LinearMap.ker ω) at hker
    have hle : Module.finrank ℝ (LinearMap.ker ω) ≤ Module.finrank ℝ V := Submodule.finrank_le _
    omega
  have hUzero : ∀ u₁ ∈ U, ∀ u₂ ∈ U, ω u₁ u₂ = 0 := by
    intro u₁ hu₁ u₂ hu₂
    have hmem : (⟨u₁, hu₁⟩ : U) ∈ LinearMap.ker (ω.restrict U) := by rw [hUker]; trivial
    exact LinearMap.congr_fun hmem ⟨u₂, hu₂⟩
  let α : Module.Dual ℝ V := -(ω y')
  let β : Module.Dual ℝ V := ω x
  have hli : LinearIndependent ℝ ![α, β] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h1 := LinearMap.congr_fun hc x
    have h2 := LinearMap.congr_fun hc y'
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply, α, β, LinearMap.neg_apply,
      hω.self_eq_zero, hxy', isAlt_swap hω y' x] at h1 h2
    have hc0 : c 0 = 0 := by linarith
    have hc1 : c 1 = 0 := by linarith
    intro i; fin_cases i <;> simp [hc0, hc1]
  refine ⟨α, β, hli, LinearMap.ext fun z₁ ↦ LinearMap.ext fun z₂ ↦ ?_⟩
  let u₁ := z₁ + (ω y' z₁) • x - (ω x z₁) • y'
  let u₂ := z₂ + (ω y' z₂) • x - (ω x z₂) • y'
  have hu₁ : u₁ ∈ U := ⟨by change ω x u₁ = 0; simp [u₁, hω.self_eq_zero, hxy'],
    by change ω y' u₁ = 0; simp [u₁, hω.self_eq_zero, isAlt_swap hω y' x, hxy']⟩
  have hu₂ : u₂ ∈ U := ⟨by change ω x u₂ = 0; simp [u₂, hω.self_eq_zero, hxy'],
    by change ω y' u₂ = 0; simp [u₂, hω.self_eq_zero, isAlt_swap hω y' x, hxy']⟩
  have hz₁ : z₁ = u₁ - (ω y' z₁) • x + (ω x z₁) • y' := by simp only [u₁]; abel
  have hz₂ : z₂ = u₂ - (ω y' z₂) • x + (ω x z₂) • y' := by simp only [u₂]; abel
  have hu1x : ω u₁ x = 0 := by rw [isAlt_swap hω]; simpa using hu₁.1
  have hu1y : ω u₁ y' = 0 := by rw [isAlt_swap hω]; simpa using hu₁.2
  have hxu2 : ω x u₂ = 0 := hu₂.1
  have hyu2 : ω y' u₂ = 0 := hu₂.2
  have hu12 : ω u₁ u₂ = 0 := hUzero u₁ hu₁ u₂ hu₂
  conv_lhs => rw [hz₁, hz₂]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, hu12, hu1x, hu1y, hxu2, hyu2, hω.self_eq_zero,
    hxy', isAlt_swap hω y' x, wedgeOne_apply, α, β, LinearMap.neg_apply]
  ring

/-- **Rank-$2$ alternating pencil lemma**: if $\omega_1, \omega_2$ are linearly independent
alternating $2$-forms on a finite-dimensional real vector space such that every nonzero linear
combination $\mu_1 \omega_1 + \mu_2 \omega_2$ has rank $\le 2$, then there exist linearly
independent $1$-forms $\zeta_1, \zeta_2, \zeta_3$ with
$\omega_1 = \zeta_1 \wedge \zeta_3$ and $\omega_2 = \zeta_2 \wedge \zeta_3$. -/
theorem exists_common_factor_of_rank_two_pencil {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {ω₁ ω₂ : BilinForm ℝ V} (hω₁ : ω₁.IsAlt) (hω₂ : ω₂.IsAlt)
    (hli : LinearIndependent ℝ ![ω₁, ω₂])
    (hrank : ∀ μ₁ μ₂ : ℝ, (μ₁, μ₂) ≠ (0, 0) →
      Module.finrank ℝ V - Module.finrank ℝ (LinearMap.ker (μ₁ • ω₁ + μ₂ • ω₂)) ≤ 2) :
    ∃ ζ₁ ζ₂ ζ₃ : Module.Dual ℝ V,
      LinearIndependent ℝ ![ζ₁, ζ₂, ζ₃] ∧ ω₁ = wedgeOne ζ₁ ζ₃ ∧ ω₂ = wedgeOne ζ₂ ζ₃ := by
  have hcodim_eq_two : ∀ {ω : BilinForm ℝ V}, ω.IsAlt → ω ≠ 0 →
      Module.finrank ℝ V - Module.finrank ℝ (LinearMap.ker ω) ≤ 2 →
      Module.finrank ℝ V - Module.finrank ℝ (LinearMap.ker ω) = 2 := by
    intro ω hω hne hle
    have hev := even_codim_ker_of_isAlt hω
    have hlt : Module.finrank ℝ (LinearMap.ker ω) < Module.finrank ℝ V := by
      have hkt : LinearMap.ker ω ≠ ⊤ := fun htop ↦
        hne (LinearMap.ext fun x ↦ LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top))
      exact lt_of_le_of_ne (Submodule.finrank_le _) fun heq ↦
        hkt (Submodule.eq_top_of_finrank_eq heq)
    rcases hev with ⟨k, hk⟩
    omega
  have h1ne : ω₁ ≠ 0 := by simpa using hli.ne_zero 0
  have h2ne : ω₂ ≠ 0 := by simpa using hli.ne_zero 1
  have h1rk : Module.finrank ℝ V - Module.finrank ℝ (LinearMap.ker ω₁) = 2 := by
    have hb := hrank 1 0 (by simp)
    rw [one_smul, zero_smul, add_zero] at hb
    exact hcodim_eq_two hω₁ h1ne hb
  have h2rk : Module.finrank ℝ V - Module.finrank ℝ (LinearMap.ker ω₂) = 2 := by
    have hb := hrank 0 1 (by simp)
    rw [zero_smul, one_smul, zero_add] at hb
    exact hcodim_eq_two hω₂ h2ne hb
  obtain ⟨α, β, hαβ, rfl⟩ := exists_wedge_of_codim_ker_eq_two hω₁ h1rk
  obtain ⟨γ, δ, hγδ, rfl⟩ := exists_wedge_of_codim_ker_eq_two hω₂ h2rk
  have hinf_ne : Submodule.span ℝ ({α, β} : Set (Module.Dual ℝ V)) ⊓
      Submodule.span ℝ ({γ, δ} : Set (Module.Dual ℝ V)) ≠ ⊥ := by
    intro hbot
    have hli4 : LinearIndependent ℝ ![α, β, γ, δ] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have heq : c 0 • α + c 1 • β = -(c 2 • γ + c 3 • δ) := by
        rw [Fin.sum_univ_four] at hc
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
        rw [eq_neg_iff_add_eq_zero]
        simpa [add_assoc] using hc
      have hmem : c 0 • α + c 1 • β ∈ Submodule.span ℝ ({α, β} : Set (Module.Dual ℝ V)) ⊓
          Submodule.span ℝ ({γ, δ} : Set (Module.Dual ℝ V)) := by
        refine ⟨Submodule.mem_span_pair.mpr ⟨c 0, c 1, rfl⟩, ?_⟩
        rw [heq]
        exact Submodule.neg_mem _ (Submodule.mem_span_pair.mpr ⟨c 2, c 3, rfl⟩)
      rw [hbot, Submodule.mem_bot] at hmem
      have h12 := Fintype.linearIndependent_iff.mp hαβ ![c 0, c 1] (by
        simpa [Fin.sum_univ_two] using hmem)
      have h34 := Fintype.linearIndependent_iff.mp hγδ ![c 2, c 3] (by
        have : c 2 • γ + c 3 • δ = 0 := by rw [← neg_eq_zero, ← heq, hmem]
        simpa [Fin.sum_univ_two] using this)
      have hc0 : c 0 = 0 := h12 0
      have hc1 : c 1 = 0 := h12 1
      have hc2 : c 2 = 0 := h34 0
      have hc3 : c 3 = 0 := h34 1
      intro i; fin_cases i <;> simp [hc0, hc1, hc2, hc3]
    obtain ⟨v, hv⟩ := exists_dual_vectors_of_linearIndependent hli4
    let Φ : V →ₗ[ℝ] (Fin 4 → ℝ) :=
      { toFun := fun x i ↦ ![α, β, γ, δ] i x
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp }
    have hsurj : Function.Surjective Φ := by
      intro w
      refine ⟨∑ j : Fin 4, w j • v j, ?_⟩
      ext i
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, hv, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
    have hker_le : LinearMap.ker (wedgeOne α β + wedgeOne γ δ) ≤ LinearMap.ker Φ := by
      intro x hx
      rw [LinearMap.mem_ker] at hx ⊢
      ext i
      have h0 := LinearMap.congr_fun hx (v 0)
      have h1 := LinearMap.congr_fun hx (v 1)
      have h2 := LinearMap.congr_fun hx (v 2)
      have h3 := LinearMap.congr_fun hx (v 3)
      simp only [LinearMap.add_apply, wedgeOne_apply, LinearMap.zero_apply] at h0 h1 h2 h3
      have ha0 : α (v 0) = 1 := by simpa using hv 0 0
      have hb0 : β (v 0) = 0 := by simpa using hv 1 0
      have hc0 : γ (v 0) = 0 := by simpa using hv 2 0
      have hd0 : δ (v 0) = 0 := by simpa using hv 3 0
      have ha1 : α (v 1) = 0 := by simpa using hv 0 1
      have hb1 : β (v 1) = 1 := by simpa using hv 1 1
      have hc1 : γ (v 1) = 0 := by simpa using hv 2 1
      have hd1 : δ (v 1) = 0 := by simpa using hv 3 1
      have ha2 : α (v 2) = 0 := by simpa using hv 0 2
      have hb2 : β (v 2) = 0 := by simpa using hv 1 2
      have hc2 : γ (v 2) = 1 := by simpa using hv 2 2
      have hd2 : δ (v 2) = 0 := by simpa using hv 3 2
      have ha3 : α (v 3) = 0 := by simpa using hv 0 3
      have hb3 : β (v 3) = 0 := by simpa using hv 1 3
      have hc3 : γ (v 3) = 0 := by simpa using hv 2 3
      have hd3 : δ (v 3) = 1 := by simpa using hv 3 3
      rw [ha0, hb0, hc0, hd0] at h0
      rw [ha1, hb1, hc1, hd1] at h1
      rw [ha2, hb2, hc2, hd2] at h2
      rw [ha3, hb3, hc3, hd3] at h3
      have ha : α x = 0 := by linarith
      have hb : β x = 0 := by linarith
      have hc' : γ x = 0 := by linarith
      have hd : δ x = 0 := by linarith
      fin_cases i <;> simp [Φ, ha, hb, hc', hd]
    have hrn := LinearMap.finrank_range_add_finrank_ker Φ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun] at hrn
    have hmono := Submodule.finrank_mono hker_le
    have hbound := hrank 1 1 (by simp)
    rw [one_smul, one_smul] at hbound
    omega
  obtain ⟨ζ₃, hζ₃_mem, hζ₃_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
  have factor_of_mem : ∀ {φ ψ : Module.Dual ℝ V},
      ζ₃ ∈ Submodule.span ℝ ({φ, ψ} : Set (Module.Dual ℝ V)) →
      ∃ ζ : Module.Dual ℝ V, wedgeOne φ ψ = wedgeOne ζ ζ₃ := by
    intro φ ψ hmem
    rcases Submodule.mem_span_pair.mp hmem with ⟨a, b, hab⟩
    by_cases hb : b = 0
    · have ha : a ≠ 0 := by
        intro ha0; apply hζ₃_ne; rw [← hab, ha0, hb]; simp
      refine ⟨(-a⁻¹) • ψ, LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_⟩
      simp only [wedgeOne_apply, ← hab, hb, zero_smul, add_zero, LinearMap.smul_apply, smul_eq_mul]
      field_simp [ha]
      ring
    · refine ⟨b⁻¹ • φ, LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_⟩
      simp only [wedgeOne_apply, ← hab, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      field_simp [hb]
      ring
  obtain ⟨ζ₁, hζ₁⟩ := factor_of_mem hζ₃_mem.1
  obtain ⟨ζ₂, hζ₂⟩ := factor_of_mem hζ₃_mem.2
  refine ⟨ζ₁, ζ₂, ζ₃, ?_, hζ₁, hζ₂⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hcomb : c 0 • wedgeOne α β + c 1 • wedgeOne γ δ = 0 := by
    ext x y
    have hcx := LinearMap.congr_fun hc x
    have hcy := LinearMap.congr_fun hc y
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at hcx hcy
    simp only [LinearMap.add_apply, LinearMap.smul_apply, hζ₁, hζ₂, wedgeOne_apply,
      LinearMap.zero_apply, smul_eq_mul]
    linear_combination ζ₃ y * hcx - ζ₃ x * hcy
  have hc01 := Fintype.linearIndependent_iff.mp hli ![c 0, c 1] (by
    simpa [Fin.sum_univ_two] using hcomb)
  have hc0 : c 0 = 0 := hc01 0
  have hc1 : c 1 = 0 := hc01 1
  have hc2 : c 2 = 0 := by
    rw [Fin.sum_univ_three] at hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hc0, hc1, zero_smul,
      zero_add] at hc
    exact (smul_eq_zero.mp hc).resolve_right hζ₃_ne
  intro i; fin_cases i <;> simp [hc0, hc1, hc2]

/-- If $\zeta_1, \zeta_2, \zeta_3$ are linearly independent $1$-forms and
$(\zeta_1 \wedge \zeta_3) \wedge \xi + (\zeta_2 \wedge \zeta_3) \wedge \eta = 0$, then
$\ker \zeta_1 \cap \ker \zeta_2 \cap \ker \zeta_3 \le \ker \xi \cap \ker \eta$. -/
theorem ker_inf_le_ker_of_wedge_common_factor {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ζ₁ ζ₂ ζ₃ ξ η : Module.Dual ℝ V} (hli : LinearIndependent ℝ ![ζ₁, ζ₂, ζ₃])
    (h : ∀ x y z : V,
      (wedgeOne ζ₁ ζ₃ x y * ξ z + wedgeOne ζ₁ ζ₃ y z * ξ x + wedgeOne ζ₁ ζ₃ z x * ξ y) +
        (wedgeOne ζ₂ ζ₃ x y * η z + wedgeOne ζ₂ ζ₃ y z * η x + wedgeOne ζ₂ ζ₃ z x * η y) = 0) :
    LinearMap.ker ζ₁ ⊓ LinearMap.ker ζ₂ ⊓ LinearMap.ker ζ₃ ≤
      LinearMap.ker ξ ⊓ LinearMap.ker η := by
  obtain ⟨v, hv⟩ := exists_dual_vectors_of_linearIndependent hli
  intro x ⟨⟨hx1, hx2⟩, hx3⟩
  change ζ₁ x = 0 at hx1
  change ζ₂ x = 0 at hx2
  change ζ₃ x = 0 at hx3
  have hv00 : ζ₁ (v 0) = 1 := by simpa using hv 0 0
  have hv10 : ζ₂ (v 0) = 0 := by simpa using hv 1 0
  have hv20 : ζ₃ (v 0) = 0 := by simpa using hv 2 0
  have hv01 : ζ₁ (v 1) = 0 := by simpa using hv 0 1
  have hv11 : ζ₂ (v 1) = 1 := by simpa using hv 1 1
  have hv21 : ζ₃ (v 1) = 0 := by simpa using hv 2 1
  have hv02 : ζ₁ (v 2) = 0 := by simpa using hv 0 2
  have hv12 : ζ₂ (v 2) = 0 := by simpa using hv 1 2
  have hv22 : ζ₃ (v 2) = 1 := by simpa using hv 2 2
  refine ⟨?_, ?_⟩
  · have := h x (v 0) (v 2)
    simp only [wedgeOne_apply, hx1, hx2, hx3, hv00, hv10, hv20, hv02, hv12, hv22] at this
    change ξ x = 0
    linarith
  · have := h x (v 1) (v 2)
    simp only [wedgeOne_apply, hx1, hx2, hx3, hv01, hv11, hv21, hv02, hv12, hv22] at this
    change η x = 0
    linarith

end RankTwoPencil

/-! ### Rank-1 linear map pencil lemma -/

section LinearMapPencil

/-- **Rank-$1$ linear map pencil lemma**: if $F_1, F_2 : V \to W$ are real linear maps such that
$F_1(x)$ and $F_2(x)$ are linearly dependent for every $x \in V$, then either $F_1$ and $F_2$ are
linearly dependent, or their images both lie in a single $1$-dimensional subspace $\mathbb{R} w$. -/
theorem linearMap_rank_le_one_pencil {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (F₁ F₂ : V →ₗ[ℝ] W)
    (hdep : ∀ x : V, ∃ c₁ c₂ : ℝ, (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧ c₁ • F₁ x + c₂ • F₂ x = 0) :
    (∃ c₁ c₂ : ℝ, (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧ c₁ • F₁ + c₂ • F₂ = 0) ∨
      (∃ w : W, w ≠ 0 ∧ ∃ μ₁ μ₂ : Module.Dual ℝ V,
        (∀ x, F₁ x = μ₁ x • w) ∧ (∀ x, F₂ x = μ₂ x • w)) := by
  by_cases hF₁ : F₁ = 0
  · exact Or.inl ⟨1, 0, Or.inl one_ne_zero, by simp [hF₁]⟩
  have hcol : ∀ x : V, F₁ x ≠ 0 → ∃ a : ℝ, F₂ x = a • F₁ x := by
    intro x hx
    obtain ⟨c₁, c₂, hc, heq⟩ := hdep x
    have hc₂ : c₂ ≠ 0 := by
      intro h0; rw [h0, zero_smul, add_zero] at heq
      have hc₁ : c₁ ≠ 0 := hc.resolve_right (fun hne ↦ hne h0)
      exact hx ((smul_eq_zero.mp heq).resolve_left hc₁)
    refine ⟨-c₁ / c₂, ?_⟩
    have h1 : c₂ • F₂ x = (-c₁) • F₁ x := by
      rw [neg_smul, eq_neg_iff_add_eq_zero, add_comm]; exact heq
    have h2 : F₂ x = c₂⁻¹ • (c₂ • F₂ x) := by rw [inv_smul_smul₀ hc₂]
    rw [h2, h1, smul_smul, div_eq_inv_mul]
  by_cases h2 : ∃ x₀ y₀ : V, LinearIndependent ℝ ![F₁ x₀, F₁ y₀]
  · left
    obtain ⟨x₀, y₀, hxy⟩ := h2
    have hx₀ : F₁ x₀ ≠ 0 := by simpa using hxy.ne_zero 0
    obtain ⟨a₀, ha₀⟩ := hcol x₀ hx₀
    have hsame : ∀ z : V, LinearIndependent ℝ ![F₁ x₀, F₁ z] → F₂ z = a₀ • F₁ z := by
      intro z hxz
      have hz : F₁ z ≠ 0 := by simpa using hxz.ne_zero 1
      obtain ⟨b, hb⟩ := hcol z hz
      have hsum_ne : F₁ (x₀ + z) ≠ 0 := by
        intro h0
        have := Fintype.linearIndependent_iff.mp hxz ![1, 1] (by
          simpa [Fin.sum_univ_two, map_add] using h0) 0
        norm_num at this
      obtain ⟨c, hc⟩ := hcol (x₀ + z) hsum_ne
      have hlin : (a₀ - c) • F₁ x₀ + (b - c) • F₁ z = 0 := by
        have h1 : F₂ x₀ + F₂ z = c • (F₁ x₀ + F₁ z) := by simpa [map_add] using hc
        rw [ha₀, hb, smul_add] at h1
        rw [sub_smul, sub_smul]
        calc
          a₀ • F₁ x₀ - c • F₁ x₀ + (b • F₁ z - c • F₁ z)
              = (a₀ • F₁ x₀ + b • F₁ z) - (c • F₁ x₀ + c • F₁ z) := by abel
          _ = 0 := sub_eq_zero.mpr h1
      have hcoeffs := Fintype.linearIndependent_iff.mp hxz ![a₀ - c, b - c] (by
        simpa [Fin.sum_univ_two] using hlin)
      have ha_c : a₀ - c = 0 := hcoeffs 0
      have hb_c : b - c = 0 := hcoeffs 1
      rw [hb, show b = a₀ by linarith]
    have hy₀_eq : F₂ y₀ = a₀ • F₁ y₀ := hsame y₀ hxy
    refine ⟨a₀, -1, Or.inr (by norm_num), LinearMap.ext fun z ↦ ?_⟩
    simp only [LinearMap.add_apply, LinearMap.smul_apply, neg_smul, one_smul, LinearMap.zero_apply]
    have hFz : F₂ z = a₀ • F₁ z := by
      by_cases hdepz : ∃ t : ℝ, F₁ z = t • F₁ x₀
      · rcases hdepz with ⟨t, ht⟩
        have hli_zy : LinearIndependent ℝ ![F₁ x₀, F₁ (z + y₀)] := by
          rw [Fintype.linearIndependent_iff]
          intro c hc
          rw [Fin.sum_univ_two] at hc
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_add, ht, smul_add,
            smul_smul] at hc
          have hcomb : (c 0 + c 1 * t) • F₁ x₀ + c 1 • F₁ y₀ = 0 := by
            rw [add_smul]; abel_nf at hc ⊢; exact hc
          have hc' := Fintype.linearIndependent_iff.mp hxy ![c 0 + c 1 * t, c 1] (by
            simpa [Fin.sum_univ_two] using hcomb)
          have hc1 : c 1 = 0 := hc' 1
          have hc0 : c 0 = 0 := by have := hc' 0; rw [hc1, zero_mul, add_zero] at this; exact this
          intro i; fin_cases i <;> simp [hc0, hc1]
        have hzy := hsame (z + y₀) hli_zy
        simp only [map_add, smul_add, hy₀_eq] at hzy
        exact add_right_cancel hzy
      · have hli_xz : LinearIndependent ℝ ![F₁ x₀, F₁ z] := by
          rw [Fintype.linearIndependent_iff]
          intro c hc
          rw [Fin.sum_univ_two] at hc
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
          have hc1 : c 1 = 0 := by
            by_contra h1
            apply hdepz
            refine ⟨-c 0 / c 1, ?_⟩
            have hmul : c 1 • F₁ z = (-c 0) • F₁ x₀ := by
              rw [neg_smul, eq_neg_iff_add_eq_zero, add_comm]; exact hc
            calc
              F₁ z = (c 1)⁻¹ • (c 1 • F₁ z) := (inv_smul_smul₀ h1 _).symm
              _ = (-c 0 / c 1) • F₁ x₀ := by rw [hmul, smul_smul, div_eq_inv_mul]
          have hc0 : c 0 = 0 := by
            rw [hc1, zero_smul, add_zero] at hc
            exact (smul_eq_zero.mp hc).resolve_right hx₀
          intro i; fin_cases i <;> simp [hc0, hc1]
        exact hsame z hli_xz
    simp only [LinearMap.neg_apply, hFz, add_neg_cancel]
  · right
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : V, F₁ x₀ ≠ 0 := by
      by_contra h0; push Not at h0; exact hF₁ (LinearMap.ext h0)
    let w := F₁ x₀
    have hF1_mem : ∀ x : V, ∃ t : ℝ, F₁ x = t • w := by
      intro x
      by_contra hnot
      apply h2
      refine ⟨x₀, x, ?_⟩
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_two] at hc
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
      have hc1 : c 1 = 0 := by
        by_contra h1
        apply hnot
        refine ⟨-c 0 / c 1, ?_⟩
        have hmul : c 1 • F₁ x = (-c 0) • w := by
          rw [neg_smul, eq_neg_iff_add_eq_zero, add_comm]; exact hc
        calc
          F₁ x = (c 1)⁻¹ • (c 1 • F₁ x) := (inv_smul_smul₀ h1 _).symm
          _ = (-c 0 / c 1) • w := by rw [hmul, smul_smul, div_eq_inv_mul]
      have hc0 : c 0 = 0 := by
        rw [hc1, zero_smul, add_zero] at hc
        exact (smul_eq_zero.mp hc).resolve_right hx₀
      intro i; fin_cases i <;> simp [hc0, hc1]
    choose g₁ hg₁ using hF1_mem
    have hF2_mem : ∀ x : V, ∃ t : ℝ, F₂ x = t • w := by
      intro x
      by_cases h1 : g₁ x ≠ 0
      · have hfx : F₁ x ≠ 0 := by rw [hg₁ x]; exact smul_ne_zero h1 hx₀
        obtain ⟨a, ha⟩ := hcol x hfx
        exact ⟨a * g₁ x, by rw [ha, hg₁ x, smul_smul]⟩
      · push Not at h1
        have hfx : F₁ x = 0 := by rw [hg₁ x, h1, zero_smul]
        obtain ⟨a, ha⟩ := hcol x₀ hx₀
        have hsum_ne : F₁ (x₀ + x) ≠ 0 := by rw [map_add, hfx, add_zero]; exact hx₀
        obtain ⟨c, hc⟩ := hcol (x₀ + x) hsum_ne
        rw [map_add, map_add, hfx, add_zero, ha] at hc
        refine ⟨c - a, ?_⟩
        rw [sub_smul]
        exact eq_sub_of_add_eq' hc
    choose g₂ hg₂ using hF2_mem
    have mk_dual : ∀ (F : V →ₗ[ℝ] W) (g : V → ℝ), (∀ x, F x = g x • w) →
        ∃ l : Module.Dual ℝ V, ∀ x, F x = l x • w := by
      intro F g hg
      have hinj : ∀ a b : ℝ, a • w = b • w → a = b := fun a b h ↦
        sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, h, sub_self])).resolve_right hx₀)
      refine ⟨{ toFun := g
                map_add' := fun x y ↦ hinj _ _ (by rw [← hg, map_add, hg, hg, add_smul])
                map_smul' := fun r x ↦ hinj _ _ (by
                  simp only [RingHom.id_apply, smul_eq_mul, ← smul_smul, ← hg, map_smul]) }, hg⟩
    obtain ⟨μ₁, hμ₁⟩ := mk_dual F₁ g₁ hg₁
    obtain ⟨μ₂, hμ₂⟩ := mk_dual F₂ g₂ hg₂
    exact ⟨w, hx₀, μ₁, μ₂, hμ₁, hμ₂⟩

end LinearMapPencil

end Papers.arxiv_2307_07937
