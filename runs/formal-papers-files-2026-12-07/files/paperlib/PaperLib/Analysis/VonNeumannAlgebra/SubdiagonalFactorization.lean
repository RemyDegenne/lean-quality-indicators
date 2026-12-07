module

public import PaperLib.Analysis.VonNeumannAlgebra.SubdiagonalEnvelope

import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Projection
import Mathlib.Analysis.CStarAlgebra.Unitary.Span

/-!
# Arveson's Subdiagonal Factorization Theorem and Sharpness Witnesses

This module proves **under standard Lean axioms** Arveson's exact factorization theorem $x = a^* a$
with
$a \in \mathcal{A}^{-1}$ for every strictly positive element $x \in M$ when $\mathcal{A}$ is a
maximal finite subdiagonal algebra (Arveson, *Analyticity in operator algebras*, Amer. J. Math.
**89** (1967), 578–642, Section 4.2, Theorem 4.2.1), together with positive witnesses and
non-commutative hypothesis-sharpness witnesses on $\mathcal{B}(\mathbb{C}^2)$.

## Main declarations

* `VonNeumannAlgebra.hasFactorization_subdiagonalEnvelopeSubalgebra`:
  for any finite subdiagonal algebra `(M, Φ, τ, A)`, Arveson's canonical envelope
  `M.subdiagonalEnvelopeSubalgebra hfin` satisfies exact factorization.
* `VonNeumannAlgebra.hasFactorization_of_isFiniteSubdiagonalAlgebra_of_isMaximalSubdiagonalAlgebra`:
  every maximal finite subdiagonal algebra `(M, Φ, τ, A)` satisfies
  `CStarAlgebra.HasFactorization (A : Set M)`.
* `VonNeumannAlgebra.isLogmodular_of_isFiniteSubdiagonalAlgebra_of_isMaximalSubdiagonalAlgebra`:
  every maximal finite subdiagonal algebra is logmodular in `M`.
* `VonNeumannAlgebra.isFaithfulNormalProjection_id`,
  `VonNeumannAlgebra.isMaximalSubdiagonalAlgebra_top`,
  `VonNeumannAlgebra.isFiniteSubdiagonalAlgebra_top`:
  positive witnesses for faithful normal projections and finite maximal subdiagonal algebras.
* `VonNeumannAlgebra.diagTwoExpectation`, `VonNeumannAlgebra.normTraceTwo`,
  `VonNeumannAlgebra.not_isSubdiagonalAlgebra_diagTwoExpectation_bot`,
  `VonNeumannAlgebra.not_isSubdiagonalAlgebra_bot_fin2`:
  explicit diagonal conditional expectation and normalized trace on $\mathcal{B}(\mathbb{C}^2)$
  showing that $\mathbb{C} \cdot 1$ satisfies diagonal invariance and multiplicativity yet fails
  ultraweak density.
-/

@[expose] public section

open Filter Topology TauCeti
open scoped InnerProductSpace InnerProduct ComplexOrder ENNReal NNReal Pointwise Ring

namespace VonNeumannAlgebra

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Arveson's Exact Factorization Theorem for Maximal Finite Subdiagonal Algebras -/

section SubdiagonalFactorization

/-- If a bounded operator `T` and its adjoint `T.adjoint` both map a closed submodule `S` into
itself, then `T` commutes with `S.starProjection`. -/
private lemma commute_starProjection_of_mapsTo_sub {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (S : Submodule ℂ K) [S.HasOrthogonalProjection]
    (T : K →L[ℂ] K) (hT : ∀ ξ ∈ S, T ξ ∈ S) (hT_adj : ∀ ξ ∈ S, T.adjoint ξ ∈ S) :
    Commute T S.starProjection := by
  ext ξ
  change T (S.starProjection ξ) = S.starProjection (T ξ)
  have h₁ : T (S.starProjection ξ) ∈ S := hT _ (Submodule.starProjection_apply_mem S ξ)
  have h₂ : T (ξ - S.starProjection ξ) ∈ Sᗮ := by
    rw [Submodule.mem_orthogonal]
    intro s hs
    rw [← ContinuousLinearMap.adjoint_inner_left]
    exact Submodule.inner_right_of_mem_orthogonal (hT_adj s hs)
      (Submodule.sub_starProjection_mem_orthogonal ξ)
  have hsplit : T ξ = T (S.starProjection ξ) + T (ξ - S.starProjection ξ) := by
    rw [← map_add, add_sub_cancel]
  rw [hsplit, map_add, Submodule.starProjection_eq_self_iff.mpr h₁,
    (Submodule.starProjection_apply_eq_zero_iff S).mpr h₂, add_zero]

section StandardRightRepHelpers

variable {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
  {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private lemma stdRep_L_inj (hfaith : τ.IsFaithful) (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K)
    (hinner : ∀ a b : M, ⟪L a Ω, L b Ω⟫_ℂ = τ (star a * b)) : Function.Injective L :=
  fun x y hxy ↦ by
    have hdiff : L (x - y) Ω = 0 := by rw [map_sub, sub_apply, hxy, sub_self]
    exact sub_eq_zero.mp (hfaith (x - y) (by rw [← hinner, hdiff, inner_zero_left]))

private lemma stdRep_J_involutive (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (J : K →ₗᵢ⋆[ℂ] K) (Ω : K)
    (hdense : DenseRange (fun a : M ↦ L a Ω)) (hJ_L : ∀ a : M, J (L a Ω) = L (star a) Ω)
    (ξ : K) : J (J ξ) = ξ := by
  refine hdense.induction ?_ (isClosed_eq (J.continuous.comp J.continuous) continuous_id) ξ
  rintro _ ⟨a, rfl⟩; rw [hJ_L, hJ_L, star_star]

private lemma stdRep_J_inner (htr : τ.IsTracialState) (L : M →⋆ₐ[ℂ] (K →L[ℂ] K))
    (J : K →ₗᵢ⋆[ℂ] K) (Ω : K) (hinner : ∀ a b : M, ⟪L a Ω, L b Ω⟫_ℂ = τ (star a * b))
    (hdense : DenseRange (fun a : M ↦ L a Ω)) (hJ_L : ∀ a : M, J (L a Ω) = L (star a) Ω)
    (ξ η : K) : ⟪J ξ, J η⟫_ℂ = ⟪η, ξ⟫_ℂ := by
  refine hdense.induction ?_
    (isClosed_eq (J.continuous.inner continuous_const) (continuous_const.inner continuous_id)) ξ
  rintro _ ⟨a, rfl⟩
  refine hdense.induction ?_
    (isClosed_eq (continuous_const.inner J.continuous) (continuous_id.inner continuous_const)) η
  rintro _ ⟨b, rfl⟩; rw [hJ_L, hJ_L, hinner, hinner, star_star, htr.map_mul_comm]

private lemma stdRep_R_L (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (J : K →ₗᵢ⋆[ℂ] K) (R : M → (K →L[ℂ] K))
    (Ω : K) (hJ_L : ∀ a : M, J (L a Ω) = L (star a) Ω)
    (hR_def : ∀ (a : M) (ξ : K), R a ξ = J (L (star a) (J ξ))) (m b : M) :
    R m (L b Ω) = L (b * m) Ω := by
  rw [hR_def, hJ_L, ← mul_apply_eq_comp, ← map_mul, hJ_L, star_mul, star_star, star_star]

private lemma stdRep_R_one (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (J : K →ₗᵢ⋆[ℂ] K) (R : M → (K →L[ℂ] K))
    (Ω : K) (hdense : DenseRange (fun a : M ↦ L a Ω)) (hJ_L : ∀ a : M, J (L a Ω) = L (star a) Ω)
    (hR_def : ∀ (a : M) (ξ : K), R a ξ = J (L (star a) (J ξ))) : R 1 = 1 := by
  refine ContinuousLinearMap.ext fun ξ ↦
    hdense.induction ?_ (isClosed_eq (R 1).continuous continuous_id) ξ
  rintro _ ⟨b, rfl⟩; simp [stdRep_R_L L J R Ω hJ_L hR_def]

private lemma stdRep_R_add (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (J : K →ₗᵢ⋆[ℂ] K) (R : M → (K →L[ℂ] K))
    (Ω : K) (hdense : DenseRange (fun a : M ↦ L a Ω)) (hJ_L : ∀ a : M, J (L a Ω) = L (star a) Ω)
    (hR_def : ∀ (a : M) (ξ : K), R a ξ = J (L (star a) (J ξ))) (m₁ m₂ : M) :
    R (m₁ + m₂) = R m₁ + R m₂ := by
  refine ContinuousLinearMap.ext fun ξ ↦
    hdense.induction ?_ (isClosed_eq (R (m₁ + m₂)).continuous (R m₁ + R m₂).continuous) ξ
  rintro _ ⟨b, rfl⟩; simp [stdRep_R_L L J R Ω hJ_L hR_def, mul_add, map_add]

private lemma stdRep_R_smul (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (J : K →ₗᵢ⋆[ℂ] K) (R : M → (K →L[ℂ] K))
    (Ω : K) (hdense : DenseRange (fun a : M ↦ L a Ω)) (hJ_L : ∀ a : M, J (L a Ω) = L (star a) Ω)
    (hR_def : ∀ (a : M) (ξ : K), R a ξ = J (L (star a) (J ξ))) (c : ℂ) (m : M) :
    R (c • m) = c • R m := by
  refine ContinuousLinearMap.ext fun ξ ↦
    hdense.induction ?_ (isClosed_eq (R (c • m)).continuous (c • R m).continuous) ξ
  rintro _ ⟨b, rfl⟩; simp [stdRep_R_L L J R Ω hJ_L hR_def, map_smul]

private lemma stdRep_R_mul (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (J : K →ₗᵢ⋆[ℂ] K) (R : M → (K →L[ℂ] K))
    (Ω : K) (hdense : DenseRange (fun a : M ↦ L a Ω)) (hJ_L : ∀ a : M, J (L a Ω) = L (star a) Ω)
    (hR_def : ∀ (a : M) (ξ : K), R a ξ = J (L (star a) (J ξ))) (m₁ m₂ : M) :
    R (m₁ * m₂) = R m₂ * R m₁ := by
  refine ContinuousLinearMap.ext fun ξ ↦
    hdense.induction ?_ (isClosed_eq (R (m₁ * m₂)).continuous (R m₂ * R m₁).continuous) ξ
  rintro _ ⟨b, rfl⟩
  have hRL := stdRep_R_L L J R Ω hJ_L hR_def
  change R (m₁ * m₂) (L b Ω) = R m₂ (R m₁ (L b Ω))
  rw [hRL, hRL, hRL, mul_assoc]

private lemma stdRep_R_star (htr : τ.IsTracialState) (L : M →⋆ₐ[ℂ] (K →L[ℂ] K))
    (J : K →ₗᵢ⋆[ℂ] K) (R : M → (K →L[ℂ] K)) (Ω : K)
    (hinner : ∀ a b : M, ⟪L a Ω, L b Ω⟫_ℂ = τ (star a * b))
    (hdense : DenseRange (fun a : M ↦ L a Ω)) (hJ_L : ∀ a : M, J (L a Ω) = L (star a) Ω)
    (hR_def : ∀ (a : M) (ξ : K), R a ξ = J (L (star a) (J ξ))) (m : M) :
    R (star m) = (R m).adjoint := by
  have hJ_inv := stdRep_J_involutive L J Ω hdense hJ_L
  have hJ_in := stdRep_J_inner htr L J Ω hinner hdense hJ_L
  refine ContinuousLinearMap.ext fun ξ ↦ ext_inner_right ℂ fun η ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, hR_def, hR_def]
  calc ⟪J (L (star (star m)) (J ξ)), η⟫_ℂ
      = ⟪J (L m (J ξ)), J (J η)⟫_ℂ := by rw [star_star, hJ_inv]
    _ = ⟪J η, L m (J ξ)⟫_ℂ := hJ_in _ _
    _ = ⟪L (star m) (J η), J ξ⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
            ← map_star]
    _ = ⟪J (J (L (star m) (J η))), J ξ⟫_ℂ := by rw [hJ_inv]
    _ = ⟪ξ, J (L (star m) (J η))⟫_ℂ := hJ_in _ _

private lemma stdRep_R_comm_L (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (J : K →ₗᵢ⋆[ℂ] K)
    (R : M → (K →L[ℂ] K)) (Ω : K) (hdense : DenseRange (fun a : M ↦ L a Ω))
    (hJ_L : ∀ a : M, J (L a Ω) = L (star a) Ω)
    (hR_def : ∀ (a : M) (ξ : K), R a ξ = J (L (star a) (J ξ))) (m₁ m₂ : M) :
    Commute (R m₁) (L m₂) := by
  have hRL := stdRep_R_L L J R Ω hJ_L hR_def
  refine ContinuousLinearMap.ext fun ξ ↦
    hdense.induction ?_ (isClosed_eq (R m₁ * L m₂).continuous (L m₂ * R m₁).continuous) ξ
  rintro _ ⟨b, rfl⟩
  change R m₁ (L m₂ (L b Ω)) = L m₂ (R m₁ (L b Ω))
  have hLb : ∀ x y : M, L x (L y Ω) = L (x * y) Ω := fun x y ↦ by rw [map_mul, mul_apply_eq_comp]
  rw [hLb, hRL, hRL, hLb, mul_assoc]

private lemma stdRep_R_inner (htr : τ.IsTracialState) (L : M →⋆ₐ[ℂ] (K →L[ℂ] K))
    (J : K →ₗᵢ⋆[ℂ] K) (R : M → (K →L[ℂ] K)) (Ω : K)
    (hinner : ∀ a b : M, ⟪L a Ω, L b Ω⟫_ℂ = τ (star a * b))
    (hdense : DenseRange (fun a : M ↦ L a Ω)) (hJ_L : ∀ a : M, J (L a Ω) = L (star a) Ω)
    (hR_def : ∀ (a : M) (ξ : K), R a ξ = J (L (star a) (J ξ))) (x : M) (η : K) :
    ⟪η, R x η⟫_ℂ = ⟪J η, L x (J η)⟫_ℂ := by
  have hJ_inv := stdRep_J_involutive L J Ω hdense hJ_L
  have hJ_in := stdRep_J_inner htr L J Ω hinner hdense hJ_L
  calc ⟪η, R x η⟫_ℂ = ⟪J (J η), J (L (star x) (J η))⟫_ℂ := by rw [hJ_inv, hR_def]
    _ = ⟪L (star x) (J η), J η⟫_ℂ := hJ_in _ _
    _ = ⟪J η, L x (J η)⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
            ← map_star, star_star]

private lemma stdRep_right_mapsTo_subdiagonal {Φ : M →ₚ[ℂ] M} {B : Subalgebra ℂ M}
    (hB : M.IsSubdiagonalAlgebra Φ B) (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (J : K →ₗᵢ⋆[ℂ] K)
    (R : M → (K →L[ℂ] K)) (Ω : K) (hJ_L : ∀ a : M, J (L a Ω) = L (star a) Ω)
    (hR_def : ∀ (a : M) (ξ : K), R a ξ = J (L (star a) (J ξ))) :
    (∀ a ∈ B, ∀ ξ ∈ M.gnsHardySpace L Ω B, R a ξ ∈ M.gnsHardySpace L Ω B) ∧
    (∀ y ∈ M.subdiagonalZero Φ B, ∀ ξ ∈ M.gnsHardySpace L Ω B,
      R y ξ ∈ M.gnsHardyZeroSpace Φ L Ω B) ∧
    (∀ d ∈ M.subdiagonalDiag B, ∀ ξ ∈ M.gnsHardyZeroSpace Φ L Ω B,
      R d ξ ∈ M.gnsHardyZeroSpace Φ L Ω B) ∧
    (∀ d ∈ M.subdiagonalDiag B, ∀ ξ ∈ M.gnsDiagSpace L Ω B,
      R d ξ ∈ M.gnsDiagSpace L Ω B) := by
  have hRL := stdRep_R_L L J R Ω hJ_L hR_def
  refine ⟨fun a ha ξ hξ ↦ ?_, fun y hy ξ hξ ↦ ?_, fun d hd ξ hξ ↦ ?_, fun d hd ξ hξ ↦ ?_⟩
  · refine Submodule.topologicalClosure_minimal
      (t := (M.gnsHardySpace L Ω B).comap (R a).toLinearMap) _ ?_
      ((isClosed_gnsHardySpace L Ω B).preimage (R a).continuous) hξ
    rintro _ ⟨b, hb, rfl⟩; change R a (L b Ω) ∈ M.gnsHardySpace L Ω B
    rw [hRL]; exact orbit_mem_gnsHardySpace L Ω (mul_mem hb ha)
  · refine Submodule.topologicalClosure_minimal
      (t := (M.gnsHardyZeroSpace Φ L Ω B).comap (R y).toLinearMap) _ ?_
      ((isClosed_gnsHardyZeroSpace Φ L Ω B).preimage (R y).continuous) hξ
    rintro _ ⟨b, hb, rfl⟩; change R y (L b Ω) ∈ M.gnsHardyZeroSpace Φ L Ω B
    rw [hRL]; exact orbit_mem_gnsHardyZeroSpace Φ L Ω (hB.mul_mem_subdiagonalZero_left hb hy)
  · refine Submodule.topologicalClosure_minimal
      (t := (M.gnsHardyZeroSpace Φ L Ω B).comap (R d).toLinearMap) _ ?_
      ((isClosed_gnsHardyZeroSpace Φ L Ω B).preimage (R d).continuous) hξ
    rintro _ ⟨y, hy, rfl⟩; change R d (L y Ω) ∈ M.gnsHardyZeroSpace Φ L Ω B
    rw [hRL]; exact orbit_mem_gnsHardyZeroSpace Φ L Ω (hB.mul_mem_subdiagonalZero_right hy hd.1)
  · refine Submodule.topologicalClosure_minimal
      (t := (M.gnsDiagSpace L Ω B).comap (R d).toLinearMap) _ ?_
      ((isClosed_gnsDiagSpace L Ω B).preimage (R d).continuous) hξ
    rintro _ ⟨d', hd', rfl⟩; change R d (L d' Ω) ∈ M.gnsDiagSpace L Ω B
    rw [hRL]; exact orbit_mem_gnsDiagSpace L Ω (mul_mem hd' hd)

end StandardRightRepHelpers

/-- Kernel and range calculation for the compressed operator `P_N ∘L L g ∘L P_D` and its polar
partial isometry `V₀`. -/
private lemma polar_wandering_ker_and_range {M : VonNeumannAlgebra H} {Φ : M →ₚ[ℂ] M}
    {τ : M →ₚ[ℂ] ℂ} {B : Subalgebra ℂ M} (hfin : M.IsFiniteSubdiagonalAlgebra Φ τ B)
    {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K) (hinner : ∀ a b : M, ⟪L a Ω, L b Ω⟫_ℂ = τ (star a * b))
    (hdense : DenseRange (fun a : M ↦ L a Ω)) (g g_inv : M) (hg_sa : IsSelfAdjoint g)
    (hg_mul_inv : g * g_inv = 1) (hinv_mul_g : g_inv * g = 1)
    (W W₀ N_sub : ClosedSubmodule ℂ K)
    (hW : W.toSubmodule = (M.gnsHardySpace L Ω B).comap (L g_inv).toLinearMap)
    (hW₀ : W₀.toSubmodule = (M.gnsHardyZeroSpace Φ L Ω B).comap (L g_inv).toLinearMap)
    (hN_sub : N_sub.toSubmodule = W.toSubmodule ⊓ W₀.toSubmoduleᗮ) :
    let X : K →L[ℂ] K :=
      N_sub.toSubmodule.starProjection ∘L L g ∘L (M.gnsDiagSpace L Ω B).starProjection
    X.polarFactor.adjoint ∘L X.polarFactor = (M.gnsDiagSpace L Ω B).starProjection ∧
      X.polarFactor.range = N_sub.toSubmodule := by
  let H2 := M.gnsHardySpace L Ω B
  let D2 := M.gnsDiagSpace L Ω B
  let H2₀ := M.gnsHardyZeroSpace Φ L Ω B
  let H2n := M.gnsHardyZeroConjSpace Φ L Ω B
  let P_D := D2.starProjection; let P_N := N_sub.toSubmodule.starProjection
  let X : K →L[ℂ] K := P_N ∘L L g ∘L P_D
  have hLg_sa : (L g).adjoint = L g := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, hg_sa.star_eq]
  have hLg_left : ∀ ξ : K, L g_inv (L g ξ) = ξ := fun ξ ↦ by
    rw [← mul_apply_eq_comp, ← map_mul, hinv_mul_g, map_one, one_apply_eq_self]
  have hLg_right : ∀ ξ : K, L g (L g_inv ξ) = ξ := fun ξ ↦ by
    rw [← mul_apply_eq_comp, ← map_mul, hg_mul_inv, map_one, one_apply_eq_self]
  have hW₀_le_W : W₀.toSubmodule ≤ W.toSubmodule := by
    rw [hW₀, hW]; exact fun _ hξ ↦ gnsHardyZeroSpace_le_gnsHardySpace Φ L Ω B hξ
  have hLg_W : ∀ ξ ∈ H2, L g ξ ∈ W.toSubmodule := fun ξ hξ ↦ by
    rw [hW]; change L g_inv (L g ξ) ∈ H2; rwa [hLg_left]
  have hLg_W₀ : ∀ ξ ∈ H2₀, L g ξ ∈ W₀.toSubmodule := fun ξ hξ ↦ by
    rw [hW₀]; change L g_inv (L g ξ) ∈ H2₀; rwa [hLg_left]
  have hX_ker : X.ker = D2ᗮ := by
    refine le_antisymm (fun ξ hξ ↦ ?_) fun ξ hξ ↦ by
      change P_N (L g (P_D ξ)) = 0
      rw [(Submodule.starProjection_apply_eq_zero_iff D2).mpr hξ, map_zero, map_zero]
    change P_N (L g (P_D ξ)) = 0 at hξ
    set δ := P_D ξ
    have hδ_D2 : δ ∈ D2 := D2.starProjection_apply_mem ξ
    have hz_W : L g δ ∈ W.toSubmodule := hLg_W δ (gnsDiagSpace_le_gnsHardySpace L Ω B hδ_D2)
    have hz_orth : L g δ ∈ N_sub.toSubmoduleᗮ :=
      (Submodule.starProjection_apply_eq_zero_iff N_sub.toSubmodule).mp hξ
    have hrem_N : L g δ - W₀.toSubmodule.starProjection (L g δ) ∈ N_sub.toSubmodule := by
      rw [hN_sub]
      exact ⟨sub_mem hz_W (hW₀_le_W (W₀.toSubmodule.starProjection_apply_mem _)),
        W₀.toSubmodule.sub_starProjection_mem_orthogonal _⟩
    have hPW₀_orth : W₀.toSubmodule.starProjection (L g δ) ∈ N_sub.toSubmoduleᗮ :=
      (Submodule.mem_orthogonal _ _).mpr fun n hn ↦
        Submodule.inner_left_of_mem_orthogonal (W₀.toSubmodule.starProjection_apply_mem _)
          ((hN_sub ▸ hn).2)
    have hrem_zero : L g δ - W₀.toSubmodule.starProjection (L g δ) = 0 :=
      N_sub.toSubmodule.orthogonal_disjoint.eq_bot.le ⟨hrem_N, sub_mem hz_orth hPW₀_orth⟩
    have hz_W₀ : L g δ ∈ W₀.toSubmodule := by
      rw [sub_eq_zero.mp hrem_zero]; exact W₀.toSubmodule.starProjection_apply_mem _
    have hδ_H2₀ : δ ∈ H2₀ := by
      rw [hW₀] at hz_W₀; change L g_inv (L g δ) ∈ H2₀ at hz_W₀; rwa [hLg_left] at hz_W₀
    have hδ_zero : δ = 0 := H2₀.orthogonal_disjoint.eq_bot.le
      ⟨hδ_H2₀, gnsDiagSpace_le_orthogonal_gnsHardyZeroSpace hfin L Ω hinner hδ_D2⟩
    exact (Submodule.starProjection_apply_eq_zero_iff D2).mp hδ_zero
  refine ⟨?_, ?_⟩
  · change X.polarFactor.adjoint ∘L X.polarFactor = P_D
    rw [X.adjoint_polarFactor_comp_polarFactor]
    have hker_orth : X.kerᗮ = D2 := by rw [hX_ker, D2.orthogonal_orthogonal]
    ext ξ
    have h1 : X.kerᗮ.starProjection ξ ∈ D2 := hker_orth ▸ X.kerᗮ.starProjection_apply_mem ξ
    have h2 : ξ - X.kerᗮ.starProjection ξ ∈ D2ᗮ :=
      hker_orth ▸ X.kerᗮ.sub_starProjection_mem_orthogonal ξ
    conv_rhs => rw [show ξ = X.kerᗮ.starProjection ξ + (ξ - X.kerᗮ.starProjection ξ) by abel]
    rw [map_add, (Submodule.starProjection_eq_self_iff (K := D2)).mpr h1,
      (Submodule.starProjection_apply_eq_zero_iff D2).mpr h2, add_zero]
  · change X.polarFactor.range = N_sub.toSubmodule
    rw [X.range_polarFactor]
    have hle : X.range.topologicalClosure ≤ N_sub.toSubmodule :=
      Submodule.topologicalClosure_minimal _
        (by rintro _ ⟨ξ, rfl⟩; exact N_sub.toSubmodule.starProjection_apply_mem _) N_sub.isClosed
    have horth_le : X.range.topologicalClosureᗮ ≤ N_sub.toSubmoduleᗮ := by
      rw [Submodule.orthogonal_closure]
      intro ζ hζ
      set ν := P_N ζ
      have hν_N : ν ∈ N_sub.toSubmodule := N_sub.toSubmodule.starProjection_apply_mem ζ
      have hν_N' : ν ∈ W.toSubmodule ∧ ν ∈ W₀.toSubmoduleᗮ := by
        rwa [hN_sub, Submodule.mem_inf] at hν_N
      have hLgν_D2 : L g ν ∈ D2ᗮ := (Submodule.mem_orthogonal _ _).mpr fun δ hδ ↦ by
        have hXδ : X δ = P_N (L g δ) := by
          change P_N (L g (P_D δ)) = P_N (L g δ)
          rw [Submodule.starProjection_eq_self_iff.mpr hδ]
        have h0 := Submodule.inner_right_of_mem_orthogonal (⟨δ, rfl⟩ : X δ ∈ X.range) hζ
        rwa [hXδ, N_sub.toSubmodule.inner_starProjection_left_eq_right, ← hLg_sa,
          ContinuousLinearMap.adjoint_inner_left] at h0
      have hLgν_H2₀ : L g ν ∈ H2₀ᗮ := (Submodule.mem_orthogonal _ _).mpr fun η₀ hη₀ ↦ by
        have h0 := Submodule.inner_right_of_mem_orthogonal (hLg_W₀ η₀ hη₀) hν_N'.2
        rwa [← hLg_sa, ContinuousLinearMap.adjoint_inner_left] at h0
      have hLgν_H2 : L g ν ∈ H2ᗮ := by
        dsimp only [H2]
        rw [gnsHardySpace_eq_orthogonal_gnsHardyZeroConjSpace hfin L Ω hinner hdense,
          H2n.orthogonal_orthogonal]
        have hsum_ν := congrArg (fun T : K →L[ℂ] K ↦ T (L g ν))
          (starProjection_gnsDiagSpace_add_eq_one hfin L Ω hinner hdense)
        simp only [add_apply, one_apply_eq_self] at hsum_ν
        rw [(Submodule.starProjection_apply_eq_zero_iff _).mpr hLgν_D2,
          (Submodule.starProjection_apply_eq_zero_iff _).mpr hLgν_H2₀, zero_add, zero_add] at hsum_ν
        rw [← hsum_ν]; exact H2n.starProjection_apply_mem _
      have hξ_H2 : L g_inv ν ∈ H2 := by have h := hν_N'.1; rwa [hW] at h
      have hnorm0 := Submodule.inner_right_of_mem_orthogonal hξ_H2 hLgν_H2
      rw [← hLg_sa, ContinuousLinearMap.adjoint_inner_right, hLg_right,
        inner_self_eq_zero] at hnorm0
      exact (Submodule.starProjection_apply_eq_zero_iff N_sub.toSubmodule).mp hnorm0
    have heq_orth : X.range.topologicalClosureᗮ = N_sub.toSubmoduleᗮ :=
      le_antisymm horth_le (Submodule.orthogonal_le hle)
    let clX : ClosedSubmodule ℂ K :=
      ⟨X.range.topologicalClosure, Submodule.isClosed_topologicalClosure _⟩
    change clX.toSubmodule = N_sub.toSubmodule
    rw [← clX.toSubmodule.orthogonal_orthogonal, ← N_sub.toSubmodule.orthogonal_orthogonal,
      heq_orth]

/-- Right-diagonal equivariance `Commute (R d) X.polarFactor` for every `d` in a norm-closed
diagonal `M.subdiagonalDiag B`. -/
private lemma exists_polar_wandering_isometry {M : VonNeumannAlgebra H} {Φ : M →ₚ[ℂ] M}
    {τ : M →ₚ[ℂ] ℂ} {B : Subalgebra ℂ M} (hfin : M.IsFiniteSubdiagonalAlgebra Φ τ B)
    [IsClosed (M.subdiagonalDiag B : Set M)]
    {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (J : K →ₗᵢ⋆[ℂ] K) (R : M → (K →L[ℂ] K)) (Ω : K)
    (hinner : ∀ a b : M, ⟪L a Ω, L b Ω⟫_ℂ = τ (star a * b))
    (hdense : DenseRange (fun a : M ↦ L a Ω)) (hJ_L : ∀ a : M, J (L a Ω) = L (star a) Ω)
    (hR_def : ∀ (a : M) (ξ : K), R a ξ = J (L (star a) (J ξ)))
    (g g_inv : M) (hg_sa : IsSelfAdjoint g) (hg_mul_inv : g * g_inv = 1)
    (hinv_mul_g : g_inv * g = 1) (W W₀ N_sub : ClosedSubmodule ℂ K)
    (hW : W.toSubmodule = (M.gnsHardySpace L Ω B).comap (L g_inv).toLinearMap)
    (hW₀ : W₀.toSubmodule = (M.gnsHardyZeroSpace Φ L Ω B).comap (L g_inv).toLinearMap)
    (hN_sub : N_sub.toSubmodule = W.toSubmodule ⊓ W₀.toSubmoduleᗮ) :
    ∃ V₀ : K →L[ℂ] K,
      V₀.adjoint ∘L V₀ = (M.gnsDiagSpace L Ω B).starProjection ∧
      V₀.range = N_sub.toSubmodule ∧
      ∀ d ∈ M.subdiagonalDiag B, Commute (R d) V₀ := by
  let D_max := M.subdiagonalDiag B
  let D2 := M.gnsDiagSpace L Ω B
  let P_D := D2.starProjection; let P_N := N_sub.toSubmodule.starProjection
  let X : K →L[ℂ] K := P_N ∘L L g ∘L P_D
  let V₀ : K →L[ℂ] K := X.polarFactor
  obtain ⟨hV₀_init, hV₀_range⟩ :=
    polar_wandering_ker_and_range hfin L Ω hinner hdense g g_inv hg_sa hg_mul_inv hinv_mul_g
      W W₀ N_sub hW hW₀ hN_sub
  obtain ⟨hR_B_H2, _, hR_D_H2₀, hR_D_D2⟩ :=
    stdRep_right_mapsTo_subdiagonal hfin.1 L J R Ω hJ_L hR_def
  have hR_comm_L := stdRep_R_comm_L L J R Ω hdense hJ_L hR_def
  have hR_star := stdRep_R_star hfin.2.1 L J R Ω hinner hdense hJ_L hR_def
  have hR_mul := stdRep_R_mul L J R Ω hdense hJ_L hR_def
  have hR_one := stdRep_R_one L J R Ω hdense hJ_L hR_def
  have hR_add := stdRep_R_add L J R Ω hdense hJ_L hR_def
  have hR_smul := stdRep_R_smul L J R Ω hdense hJ_L hR_def
  have hR_D_W : ∀ d ∈ D_max, ∀ w ∈ W.toSubmodule, R d w ∈ W.toSubmodule := fun d hd w hw ↦ by
    rw [hW] at hw ⊢; change L g_inv (R d w) ∈ M.gnsHardySpace L Ω B
    have hcomm : L g_inv (R d w) = R d (L g_inv w) :=
      congrArg (fun T : K →L[ℂ] K ↦ T w) (hR_comm_L d g_inv).symm
    rw [hcomm]; exact hR_B_H2 d hd.1 _ hw
  have hR_D_W₀ : ∀ d ∈ D_max, ∀ w ∈ W₀.toSubmodule, R d w ∈ W₀.toSubmodule := fun d hd w hw ↦ by
    rw [hW₀] at hw ⊢; change L g_inv (R d w) ∈ M.gnsHardyZeroSpace Φ L Ω B
    have hcomm : L g_inv (R d w) = R d (L g_inv w) :=
      congrArg (fun T : K →L[ℂ] K ↦ T w) (hR_comm_L d g_inv).symm
    rw [hcomm]; exact hR_D_H2₀ d hd _ hw
  have hR_D_N : ∀ d ∈ D_max, ∀ n ∈ N_sub.toSubmodule, R d n ∈ N_sub.toSubmodule :=
    fun d hd n hn ↦ by
      rw [hN_sub, Submodule.mem_inf] at hn ⊢
      refine ⟨hR_D_W d hd n hn.1, (Submodule.mem_orthogonal _ _).mpr fun w₀ hw₀ ↦ ?_⟩
      rw [← ContinuousLinearMap.adjoint_inner_left, ← hR_star]
      exact Submodule.inner_right_of_mem_orthogonal (hR_D_W₀ (star d) (star_mem hd) w₀ hw₀) hn.2
  have hR_D_comm_X : ∀ d ∈ D_max, Commute (R d) X := fun d hd ↦ by
    have c1 : R d ∘L P_N = P_N ∘L R d :=
      commute_starProjection_of_mapsTo_sub N_sub.toSubmodule (R d) (hR_D_N d hd) fun ξ hξ ↦ by
        rw [← hR_star]; exact hR_D_N (star d) (star_mem hd) ξ hξ
    have c2 : R d ∘L L g = L g ∘L R d := hR_comm_L d g
    have c3 : R d ∘L P_D = P_D ∘L R d :=
      commute_starProjection_of_mapsTo_sub D2 (R d) (hR_D_D2 d hd) fun ξ hξ ↦ by
        rw [← hR_star]; exact hR_D_D2 (star d) (star_mem hd) ξ hξ
    change R d ∘L (P_N ∘L L g ∘L P_D) = (P_N ∘L L g ∘L P_D) ∘L R d
    calc R d ∘L (P_N ∘L L g ∘L P_D) = (R d ∘L P_N) ∘L L g ∘L P_D := rfl
      _ = P_N ∘L (R d ∘L L g) ∘L P_D := by rw [c1]; rfl
      _ = P_N ∘L L g ∘L (R d ∘L P_D) := by rw [c2]; rfl
      _ = (P_N ∘L L g ∘L P_D) ∘L R d := by rw [c3]; rfl
  have hR_unitary_comm_V₀ : ∀ u₀ : unitary D_max, Commute (R (u₀ : D_max)) V₀ := fun u₀ ↦ by
    set u_val : M := ((u₀ : D_max) : M)
    have hu_left : star u_val * u_val = 1 :=
      congrArg (Subtype.val : D_max → M) (Unitary.mem_iff.mp u₀.2).1
    have hu_right : u_val * star u_val = 1 :=
      congrArg (Subtype.val : D_max → M) (Unitary.mem_iff.mp u₀.2).2
    have hRu_left : star (R u_val) * R u_val = 1 := by
      rw [ContinuousLinearMap.star_eq_adjoint, ← hR_star, ← hR_mul, hu_right, hR_one]
    have hRu_right : R u_val * star (R u_val) = 1 := by
      rw [ContinuousLinearMap.star_eq_adjoint, ← hR_star, ← hR_mul, hu_left, hR_one]
    let eu : K ≃ₗᵢ[ℂ] K := unitaryCLMToLIE ⟨R u_val, Unitary.mem_iff.mpr ⟨hRu_left, hRu_right⟩⟩
    have heu_coe : (eu : K →L[ℂ] K) = R u_val := by ext ξ; rfl
    have heu_symm : (eu.symm : K →L[ℂ] K) = star (R u_val) := by ext ξ; rfl
    have hconj_X : (eu : K →L[ℂ] K) ∘L X ∘L (eu.symm : K →L[ℂ] K) = X := by
      rw [heu_coe, heu_symm]; change (R u_val * X) * star (R u_val) = X
      rw [(hR_D_comm_X u_val (u₀ : D_max).2).eq, mul_assoc, hRu_right, mul_one]
    have hconj_V₀ := ContinuousLinearMap.polarFactor_conj eu eu X
    rw [hconj_X] at hconj_V₀
    change R u_val * V₀ = V₀ * R u_val
    calc R u_val * V₀ = (R u_val * V₀ * star (R u_val)) * R u_val := by
            rw [mul_assoc (R u_val * V₀), hRu_left, mul_one]
      _ = ((eu : K →L[ℂ] K) ∘L V₀ ∘L (eu.symm : K →L[ℂ] K)) * R u_val := by
            rw [heu_coe, heu_symm]; rfl
      _ = V₀ * R u_val := by rw [← hconj_V₀]
  refine ⟨V₀, hV₀_init, hV₀_range, fun d hd ↦ ?_⟩
  obtain ⟨u, c, hsum, -⟩ := CStarAlgebra.exists_sum_four_unitary (⟨d, hd⟩ : D_max)
  have hd_sum : d = c 0 • ((u 0 : D_max) : M) + c 1 • ((u 1 : D_max) : M) +
      c 2 • ((u 2 : D_max) : M) + c 3 • ((u 3 : D_max) : M) := by
    rw [Fin.sum_univ_four] at hsum
    have hval := congrArg (Subtype.val : D_max → M) hsum
    simp only [AddMemClass.coe_add, SetLike.val_smul] at hval; simpa [add_assoc] using hval
  have hR_sum : R d = c 0 • R ((u 0 : D_max) : M) + c 1 • R ((u 1 : D_max) : M) +
      c 2 • R ((u 2 : D_max) : M) + c 3 • R ((u 3 : D_max) : M) := by
    rw [hd_sum, hR_add, hR_add, hR_add, hR_smul, hR_smul, hR_smul, hR_smul]
  rw [hR_sum]
  exact (((hR_unitary_comm_V₀ (u 0)).smul_left (c 0)).add_left
    ((hR_unitary_comm_V₀ (u 1)).smul_left (c 1))).add_left
    ((hR_unitary_comm_V₀ (u 2)).smul_left (c 2)) |>.add_left
    ((hR_unitary_comm_V₀ (u 3)).smul_left (c 3))

/-- Construction of the wandering unitary `u ∈ unitary M` with `L u (L m Ω) = R m (V₀ Ω)` via
tracial state invariance, isometric extension, and Tomita's commutation theorem. -/
private lemma exists_wandering_unitary {M : VonNeumannAlgebra H} {Φ : M →ₚ[ℂ] M}
    {τ : M →ₚ[ℂ] ℂ} {B : Subalgebra ℂ M} (hfin : M.IsFiniteSubdiagonalAlgebra Φ τ B)
    {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (J : K →ₗᵢ⋆[ℂ] K) (R : M → (K →L[ℂ] K)) (Ω : K)
    (hinner : ∀ a b : M, ⟪L a Ω, L b Ω⟫_ℂ = τ (star a * b))
    (hdense : DenseRange (fun a : M ↦ L a Ω)) (hJ_L : ∀ a : M, J (L a Ω) = L (star a) Ω)
    (hR_def : ∀ (a : M) (ξ : K), R a ξ = J (L (star a) (J ξ)))
    (g_inv : M) (W W₀ N_sub : Submodule ℂ K)
    (hW : W = (M.gnsHardySpace L Ω B).comap (L g_inv).toLinearMap)
    (hW₀ : W₀ = (M.gnsHardyZeroSpace Φ L Ω B).comap (L g_inv).toLinearMap)
    (hN_sub : N_sub = W ⊓ W₀ᗮ)
    (V₀ : K →L[ℂ] K) (hV₀_init : V₀.adjoint ∘L V₀ = (M.gnsDiagSpace L Ω B).starProjection)
    (hV₀_range : V₀.range = N_sub) (hR_D_comm_V₀ : ∀ d ∈ M.subdiagonalDiag B, Commute (R d) V₀) :
    ∃ u : M, u ∈ unitary M ∧ ∀ m : M, L u (L m Ω) = R m (V₀ Ω) := by
  let η₀ : K := V₀ Ω
  have hη₀_mem : η₀ ∈ N_sub := hV₀_range ▸ ⟨Ω, rfl⟩
  have hη₀_N : η₀ ∈ W ∧ η₀ ∈ W₀ᗮ := by rwa [hN_sub, Submodule.mem_inf] at hη₀_mem
  obtain ⟨_, hR_B₀_H2, _, _⟩ := stdRep_right_mapsTo_subdiagonal hfin.1 L J R Ω hJ_L hR_def
  have hRL := stdRep_R_L L J R Ω hJ_L hR_def
  have hR_add := stdRep_R_add L J R Ω hdense hJ_L hR_def
  have hR_smul := stdRep_R_smul L J R Ω hdense hJ_L hR_def
  have hR_mul := stdRep_R_mul L J R Ω hdense hJ_L hR_def
  have hR_star := stdRep_R_star hfin.2.1 L J R Ω hinner hdense hJ_L hR_def
  have hR_comm_L := stdRep_R_comm_L L J R Ω hdense hJ_L hR_def
  have hR_in := stdRep_R_inner hfin.2.1 L J R Ω hinner hdense hJ_L hR_def
  have hRa₀_W₀ : ∀ a₀ ∈ M.subdiagonalZero Φ B, ∀ w ∈ W, R a₀ w ∈ W₀ := fun a₀ ha₀ w hw ↦ by
    rw [hW] at hw; rw [hW₀]; change L g_inv (R a₀ w) ∈ M.gnsHardyZeroSpace Φ L Ω B
    have hcomm : L g_inv (R a₀ w) = R a₀ (L g_inv w) :=
      congrArg (fun T : K →L[ℂ] K ↦ T w) (hR_comm_L a₀ g_inv).symm
    rw [hcomm]; exact hR_B₀_H2 a₀ ha₀ _ hw
  have hη₀_trace_D : ∀ d ∈ M.subdiagonalDiag B, ⟪η₀, R d η₀⟫_ℂ = τ d := fun d hd ↦ by
    have hcomm : R d η₀ = V₀ (R d Ω) := congrArg (fun T : K →L[ℂ] K ↦ T Ω) (hR_D_comm_V₀ d hd)
    have hPdΩ : (M.gnsDiagSpace L Ω B).starProjection Ω = Ω :=
      Submodule.starProjection_eq_self_iff.mpr (one_mem_gnsDiagSpace L Ω B)
    have hRΩ : R d Ω = L d Ω := by simpa [map_one] using hRL d 1
    calc ⟪η₀, R d η₀⟫_ℂ = ⟪(V₀.adjoint ∘L V₀) Ω, R d Ω⟫_ℂ := by
            rw [hcomm]; exact (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
      _ = ⟪L 1 Ω, L d Ω⟫_ℂ := by rw [hV₀_init, hPdΩ, hRΩ, map_one, one_apply_eq_self]
      _ = τ d := by rw [hinner, star_one, one_mul]
  have hη₀_trace_0 : ∀ y ∈ M.subdiagonalZero Φ B, ⟪η₀, R y η₀⟫_ℂ = 0 := fun y hy ↦
    Submodule.inner_left_of_mem_orthogonal (hRa₀_W₀ y hy η₀ hη₀_N.1) hη₀_N.2
  have hη₀_trace : ∀ y : M, ⟪η₀, R y η₀⟫_ℂ = τ y := fun y ↦ by
    have hcont_lhs : Continuous (fun u : Ultraweak M ↦ ⟪η₀, R u.toElem η₀⟫_ℂ) := by
      rw [show (fun u : Ultraweak M ↦ ⟪η₀, R u.toElem η₀⟫_ℂ) =
        (fun u : Ultraweak M ↦ ⟪J η₀, L u.toElem (J η₀)⟫_ℂ) from funext fun u ↦ hR_in u.toElem η₀]
      exact continuous_ultraweak_inner_rep τ hfin.2.2.2.1 L Ω hinner hdense (J η₀) (J η₀)
    refine hfin.1.2.1.induction (P := fun u ↦ ⟪η₀, R u.toElem η₀⟫_ℂ = τ u.toElem) ?_
      (isClosed_eq hcont_lhs hfin.2.2.2.1) (Ultraweak.ofElem y)
    rintro u ⟨a, ha, b, hb, hab⟩; rw [← hab]
    have ha0 := hfin.1.sub_apply_mem_subdiagonalZero ha
    have hb0 := hfin.1.sub_apply_mem_subdiagonalZero hb
    have htr_a0 : τ (a - Φ a) = 0 := by rw [← hfin.2.2.2.2, ha0.2, map_zero]
    have htr_b0 : τ (star (b - Φ b)) = 0 := by
      rw [τ.map_star_cstar, ← hfin.2.2.2.2, hb0.2, map_zero, star_zero]
    have hin_b0 : ⟪η₀, R (star (b - Φ b)) η₀⟫_ℂ = 0 := by
      rw [hR_star, ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm,
        hη₀_trace_0 _ hb0, map_zero]
    rw [show a + star b = Φ a + (a - Φ a) + star (Φ b) + star (b - Φ b) by rw [star_sub]; abel,
      hR_add, hR_add, hR_add, add_apply, add_apply, add_apply,
      inner_add_right, inner_add_right, inner_add_right, map_add τ, map_add τ, map_add τ,
      hη₀_trace_D _ (hfin.1.map_mem_subdiagonalDiag ha), hη₀_trace_0 _ ha0,
      hη₀_trace_D _ (star_mem (hfin.1.map_mem_subdiagonalDiag hb)), hin_b0, htr_a0, htr_b0]
  have hnorm_eq : ∀ m : M, ‖R m η₀‖ = ‖L m Ω‖ := fun m ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]; congr 1
    calc ⟪R m η₀, R m η₀⟫_ℂ = ⟪η₀, (R m).adjoint (R m η₀)⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
      _ = ⟪η₀, R (m * star m) η₀⟫_ℂ := by rw [← hR_star, ← mul_apply_eq_comp, ← hR_mul]
      _ = τ (star m * m) := (hη₀_trace _).trans (hfin.2.1.map_mul_comm m (star m))
      _ = ⟪L m Ω, L m Ω⟫_ℂ := (hinner m m).symm
  let orbitMap : M →ₗ[ℂ] K := (ContinuousLinearMap.apply ℂ K Ω).toLinearMap.comp L.toLinearMap
  let rightOrbitMap : M →ₗ[ℂ] K :=
    { toFun := fun m ↦ R m η₀
      map_add' := fun m₁ m₂ ↦ by rw [hR_add, add_apply]
      map_smul' := fun c m ↦ by rw [hR_smul, smul_apply]; rfl }
  let U_iso : K →ₗᵢ[ℂ] K := rightOrbitMap.extendOfIsometry (e := orbitMap) hdense hnorm_eq
  let U : K →L[ℂ] K := U_iso.toContinuousLinearMap
  have hU_apply : ∀ m : M, U (L m Ω) = R m η₀ := fun m ↦
    LinearMap.extendOfIsometry_eq rightOrbitMap (e := orbitMap) hdense hnorm_eq m
  have hU_comm : ∀ b : M, Commute U (R b) := fun b ↦ by
    refine ContinuousLinearMap.ext fun ξ ↦
      hdense.induction ?_ (isClosed_eq (U * R b).continuous (R b * U).continuous) ξ
    rintro _ ⟨m, rfl⟩; change U (R b (L m Ω)) = R b (U (L m Ω))
    rw [hRL, hU_apply, hU_apply, hR_mul, mul_apply_eq_comp]
  obtain ⟨u, huL, -⟩ :=
    mem_range_of_commute_rightRep_of_isUltraweakContinuousFunctional hfin.2.1 hfin.2.2.1
      hfin.2.2.2.1 L J R Ω hinner hdense hJ_L hR_def hU_comm
  have hu_iso : star u * u = 1 := by
    apply stdRep_L_inj hfin.2.2.1 L Ω hinner
    refine ContinuousLinearMap.ext fun ξ ↦ ext_inner_right ℂ fun ζ ↦ ?_
    rw [map_mul, map_star, ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
      ContinuousLinearMap.adjoint_inner_left, huL, map_one, one_apply_eq_self]
    exact U_iso.inner_map_map ξ ζ
  exact ⟨u, unitary_of_star_mul_self_eq_one_of_isTracialState hfin.2.1 hfin.2.2.1 hu_iso,
    fun m ↦ by rw [huL]; exact hU_apply m⟩

/-- Norm-closedness of the diagonal of Arveson's canonical subdiagonal envelope. -/
instance isClosed_subdiagonalDiag_subdiagonalEnvelopeSubalgebra {M : VonNeumannAlgebra H}
    {Φ : M →ₚ[ℂ] M} {τ : M →ₚ[ℂ] ℂ} {A : Subalgebra ℂ M}
    (hfin : M.IsFiniteSubdiagonalAlgebra Φ τ A) :
    IsClosed (M.subdiagonalDiag (M.subdiagonalEnvelopeSubalgebra hfin) : Set M) :=
  isClosed_subdiagonalDiag (isClosed_subdiagonalEnvelopeSubalgebra hfin)

private lemma wandering_unitary_subspace_mapsTo {M : VonNeumannAlgebra H} {Φ : M →ₚ[ℂ] M}
    {τ : M →ₚ[ℂ] ℂ} {B : Subalgebra ℂ M} (hfinB : M.IsFiniteSubdiagonalAlgebra Φ τ B)
    {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (J : K →ₗᵢ⋆[ℂ] K) (R : M → (K →L[ℂ] K)) (Ω : K)
    (hinner : ∀ a b : M, ⟪L a Ω, L b Ω⟫_ℂ = τ (star a * b))
    (hdense : DenseRange (fun a : M ↦ L a Ω)) (hJ_L : ∀ a : M, J (L a Ω) = L (star a) Ω)
    (hR_def : ∀ (a : M) (ξ : K), R a ξ = J (L (star a) (J ξ)))
    (g_inv : M) (Wc W₀c Nc : ClosedSubmodule ℂ K)
    (hW : Wc.toSubmodule = (M.gnsHardySpace L Ω B).comap (L g_inv).toLinearMap)
    (hW₀ : W₀c.toSubmodule = (M.gnsHardyZeroSpace Φ L Ω B).comap (L g_inv).toLinearMap)
    (hN : Nc.toSubmodule = Wc.toSubmodule ⊓ W₀c.toSubmoduleᗮ)
    (V₀ : K →L[ℂ] K) (hV₀_range : V₀.range = Nc.toSubmodule)
    (hR_D_comm_V₀ : ∀ d ∈ M.subdiagonalDiag B, Commute (R d) V₀)
    (u : M) (hLu_apply : ∀ m : M, L u (L m Ω) = R m (V₀ Ω)) :
    (∀ ξ ∈ M.gnsHardySpace L Ω B, L u ξ ∈ Wc.toSubmodule) ∧
    (∀ ξ ∈ M.gnsHardyZeroSpace Φ L Ω B, L u ξ ∈ W₀c.toSubmodule) ∧
    (∀ w ∈ Wc.toSubmodule, L (star u) w ∈ M.gnsHardySpace L Ω B) ∧
    (∀ w₀ ∈ W₀c.toSubmodule, L (star u) w₀ ∈ M.gnsHardyZeroSpace Φ L Ω B) := by
  obtain ⟨hR_B_H2, hR_B₀_H2, _, _⟩ :=
    stdRep_right_mapsTo_subdiagonal hfinB.1 L J R Ω hJ_L hR_def
  have hR_comm_L := stdRep_R_comm_L L J R Ω hdense hJ_L hR_def
  have hR_star := stdRep_R_star hfinB.2.1 L J R Ω hinner hdense hJ_L hR_def
  let H2 := M.gnsHardySpace L Ω B
  let D2 := M.gnsDiagSpace L Ω B
  let H2₀ := M.gnsHardyZeroSpace Φ L Ω B
  let H2n := M.gnsHardyZeroConjSpace Φ L Ω B
  let η₀ : K := V₀ Ω
  have hη₀_mem : η₀ ∈ Nc.toSubmodule := hV₀_range ▸ ⟨Ω, rfl⟩
  have hη₀_N : η₀ ∈ Wc.toSubmodule ∧ η₀ ∈ W₀c.toSubmoduleᗮ := by
    rw [hN] at hη₀_mem; exact ⟨hη₀_mem.1, hη₀_mem.2⟩
  have hRa₀_W₀ : ∀ y ∈ M.subdiagonalZero Φ B, ∀ w ∈ Wc.toSubmodule, R y w ∈ W₀c.toSubmodule :=
    fun y hy w hw ↦ by
      rw [hW₀, Submodule.mem_comap]
      change L g_inv (R y w) ∈ H2₀
      have hcomm : L g_inv (R y w) = R y (L g_inv w) :=
        congrArg (fun T : K →L[ℂ] K ↦ T w) (hR_comm_L y g_inv).symm
      rw [hcomm]; exact hR_B₀_H2 y hy _ (by rw [hW] at hw; exact hw)
  have hLu_H2 : ∀ ξ ∈ H2, L u ξ ∈ Wc.toSubmodule := fun ξ hξ ↦ by
    refine Submodule.topologicalClosure_minimal
      (t := Wc.toSubmodule.comap (L u).toLinearMap) _ ?_ (Wc.isClosed.preimage (L u).continuous) hξ
    rintro _ ⟨b, hb, rfl⟩
    rw [Submodule.mem_comap, hW, Submodule.mem_comap]
    change L g_inv (L u (L b Ω)) ∈ H2
    have hη₀_W : L g_inv η₀ ∈ H2 := by
      have h := hη₀_N.1; rwa [hW, Submodule.mem_comap] at h
    have hcomm : L g_inv (R b η₀) = R b (L g_inv η₀) :=
      congrArg (fun T : K →L[ℂ] K ↦ T η₀) (hR_comm_L b g_inv).symm
    rw [hLu_apply b, hcomm]; exact hR_B_H2 b hb _ hη₀_W
  have hLu_neg : ∀ ζ ∈ H2n, L u ζ ∈ Wc.toSubmoduleᗮ := fun ζ hζ ↦ by
    refine Submodule.topologicalClosure_minimal
      (t := Wc.toSubmoduleᗮ.comap (L u).toLinearMap) _ ?_
      ((Submodule.isClosed_orthogonal _).preimage (L u).continuous) hζ
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [Submodule.mem_comap]; refine (Submodule.mem_orthogonal _ _).mpr fun w hw ↦ ?_
    change ⟪w, L u (L (star y) Ω)⟫_ℂ = 0
    rw [hLu_apply (star y), hR_star, ContinuousLinearMap.adjoint_inner_right]
    exact Submodule.inner_right_of_mem_orthogonal (hRa₀_W₀ y hy w hw) hη₀_N.2
  have hLsu_W : ∀ w ∈ Wc.toSubmodule, L (star u) w ∈ H2 := fun w hw ↦ by
    dsimp only [H2]
    rw [gnsHardySpace_eq_orthogonal_gnsHardyZeroConjSpace hfinB L Ω hinner hdense,
      Submodule.mem_orthogonal]
    intro ζ hζ
    rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    exact Submodule.inner_left_of_mem_orthogonal hw (hLu_neg ζ hζ)
  have hLu_H2₀ : ∀ ξ ∈ H2₀, L u ξ ∈ W₀c.toSubmodule := fun ξ hξ ↦ by
    refine Submodule.topologicalClosure_minimal
      (t := W₀c.toSubmodule.comap (L u).toLinearMap) _ ?_
      (W₀c.isClosed.preimage (L u).continuous) hξ
    rintro _ ⟨y, hy, rfl⟩; change L u (L y Ω) ∈ W₀c.toSubmodule
    rw [hLu_apply y]; exact hRa₀_W₀ y hy η₀ hη₀_N.1
  have hLu_D2 : ∀ δ ∈ D2, L u δ ∈ W₀c.toSubmoduleᗮ := fun δ hδ ↦ by
    refine Submodule.topologicalClosure_minimal
      (t := W₀c.toSubmoduleᗮ.comap (L u).toLinearMap) _ ?_
      ((Submodule.isClosed_orthogonal _).preimage (L u).continuous) hδ
    rintro _ ⟨d, hd, rfl⟩; change L u (L d Ω) ∈ W₀c.toSubmoduleᗮ
    have hcomm : R d (V₀ Ω) = V₀ (R d Ω) :=
      congrArg (fun T : K →L[ℂ] K ↦ T Ω) (hR_D_comm_V₀ d hd)
    rw [hLu_apply d, hcomm]
    have hm : V₀ (R d Ω) ∈ Nc.toSubmodule := hV₀_range ▸ ⟨R d Ω, rfl⟩
    rw [hN] at hm; exact hm.2
  have hLsu_W₀ : ∀ w₀ ∈ W₀c.toSubmodule, L (star u) w₀ ∈ H2₀ := fun w₀ hw₀ ↦ by
    rw [← H2₀.orthogonal_orthogonal, Submodule.mem_orthogonal]
    intro ξ hξ
    have hsum_ξ := congrArg (fun T : K →L[ℂ] K ↦ T ξ)
      (starProjection_gnsDiagSpace_add_eq_one hfinB L Ω hinner hdense)
    simp only [add_apply, one_apply_eq_self] at hsum_ξ
    rw [(Submodule.starProjection_apply_eq_zero_iff _).mpr hξ, add_zero] at hsum_ξ
    have hW₀_le_W : W₀c.toSubmodule ≤ Wc.toSubmodule := by
      rw [hW₀, hW]
      exact fun _ hz ↦ gnsHardyZeroSpace_le_gnsHardySpace Φ L Ω B hz
    have hLu_ξ : L u ξ ∈ W₀c.toSubmoduleᗮ := by
      rw [← hsum_ξ, map_add]
      exact add_mem (hLu_D2 _ (Submodule.starProjection_apply_mem _ _))
        (Submodule.orthogonal_le hW₀_le_W (hLu_neg _ (Submodule.starProjection_apply_mem _ _)))
    rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    exact Submodule.inner_left_of_mem_orthogonal hw₀ hLu_ξ
  exact ⟨hLu_H2, hLu_H2₀, hLsu_W, hLsu_W₀⟩

/-- For every finite subdiagonal algebra `(M, Φ, τ, A)`, Arveson's canonical envelope
`M.subdiagonalEnvelopeSubalgebra hfin` satisfies exact factorization in `M`. -/
theorem hasFactorization_subdiagonalEnvelopeSubalgebra {M : VonNeumannAlgebra H} {Φ : M →ₚ[ℂ] M}
    {τ : M →ₚ[ℂ] ℂ} {A : Subalgebra ℂ M} (hfin : M.IsFiniteSubdiagonalAlgebra Φ τ A) :
    CStarAlgebra.HasFactorization (M.subdiagonalEnvelopeSubalgebra hfin : Set M) := by
  let B := M.subdiagonalEnvelopeSubalgebra hfin
  have hfinB : M.IsFiniteSubdiagonalAlgebra Φ τ B :=
    isFiniteSubdiagonalAlgebra_subdiagonalEnvelopeSubalgebra hfin
  have hmaxB : M.IsMaximalSubdiagonalAlgebra Φ B :=
    isMaximalSubdiagonalAlgebra_subdiagonalEnvelopeSubalgebra hfin
  have hB_env : (B : Set M) = M.subdiagonalEnvelope Φ B :=
    (isMaximalSubdiagonalAlgebra_iff_eq_subdiagonalEnvelope hfinB).mp hmaxB
  obtain ⟨K, _, _, _, L, J, R, Ω, hinner, hdense, hJ_L, hR_def⟩ :=
    exists_standardRep_of_isTracialState hfinB.2.1
  let H2 := M.gnsHardySpace L Ω B
  let H2₀ := M.gnsHardyZeroSpace Φ L Ω B
  intro x hx
  let g : M := CFC.sqrt x
  have hg_pos : IsStrictlyPositive g := hx.sqrt
  obtain ⟨ug, hug⟩ := hg_pos.isUnit
  let g_inv : M := ↑ug⁻¹
  have hg_sa : IsSelfAdjoint g := IsSelfAdjoint.of_nonneg hg_pos.nonneg
  have hg_mul_inv : g * g_inv = 1 := by simp [g_inv, ← hug]
  have hinv_mul_g : g_inv * g = 1 := by simp [g_inv, ← hug]
  have hLg_left : ∀ ξ : K, L g_inv (L g ξ) = ξ := fun ξ ↦ by
    rw [← mul_apply_eq_comp, ← map_mul, hinv_mul_g, map_one, one_apply_eq_self]
  let Wc : ClosedSubmodule ℂ K :=
    ⟨H2.comap (L g_inv).toLinearMap, (isClosed_gnsHardySpace L Ω B).preimage (L g_inv).continuous⟩
  let W₀c : ClosedSubmodule ℂ K :=
    ⟨H2₀.comap (L g_inv).toLinearMap,
      (isClosed_gnsHardyZeroSpace Φ L Ω B).preimage (L g_inv).continuous⟩
  let Nc : ClosedSubmodule ℂ K :=
    ⟨Wc.toSubmodule ⊓ W₀c.toSubmoduleᗮ, Wc.isClosed.inter (Submodule.isClosed_orthogonal _)⟩
  obtain ⟨V₀, hV₀_init, hV₀_range, hR_D_comm_V₀⟩ :=
    exists_polar_wandering_isometry hfinB L J R Ω hinner hdense hJ_L hR_def g g_inv hg_sa
      hg_mul_inv hinv_mul_g Wc W₀c Nc rfl rfl rfl
  obtain ⟨u, hu_unitary, hLu_apply⟩ :=
    exists_wandering_unitary hfinB L J R Ω hinner hdense hJ_L hR_def g_inv
      Wc.toSubmodule W₀c.toSubmodule Nc.toSubmodule rfl rfl rfl V₀ hV₀_init hV₀_range hR_D_comm_V₀
  obtain ⟨hLu_H2, hLu_H2₀, hLsu_W, hLsu_W₀⟩ :=
    wandering_unitary_subspace_mapsTo hfinB L J R Ω hinner hdense hJ_L hR_def g_inv Wc W₀c Nc
      rfl rfl rfl V₀ hV₀_range hR_D_comm_V₀ u hLu_apply
  obtain ⟨hu_iso, hu_coiso⟩ := Unitary.mem_iff.mp hu_unitary
  have ha_mem : star u * g ∈ (B : Set M) := by
    rw [hB_env, mem_subdiagonalEnvelope_iff_gns_mapsTo hfinB L Ω hinner hdense]
    refine ⟨fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_⟩
    · rw [map_mul, mul_apply_eq_comp]
      exact hLsu_W _ (by change L g_inv (L g ξ) ∈ H2; rwa [hLg_left])
    · rw [map_mul, mul_apply_eq_comp]
      exact hLsu_W₀ _ (by change L g_inv (L g ξ) ∈ H2₀; rwa [hLg_left])
  have hb_mem : g_inv * u ∈ (B : Set M) := by
    rw [hB_env, mem_subdiagonalEnvelope_iff_gns_mapsTo hfinB L Ω hinner hdense]
    exact ⟨fun ξ hξ ↦ by rw [map_mul, mul_apply_eq_comp]; exact hLu_H2 ξ hξ,
      fun ξ hξ ↦ by rw [map_mul, mul_apply_eq_comp]; exact hLu_H2₀ ξ hξ⟩
  refine ⟨star u * g, ⟨ha_mem, g_inv * u, hb_mem, ?_, ?_⟩, ?_⟩
  · calc (star u * g) * (g_inv * u) = star u * (g * g_inv) * u := by simp only [mul_assoc]
      _ = 1 := by rw [hg_mul_inv, mul_one, hu_iso]
  · calc (g_inv * u) * (star u * g) = g_inv * (u * star u) * g := by simp only [mul_assoc]
      _ = 1 := by rw [hu_coiso, mul_one, hinv_mul_g]
  · calc star (star u * g) * (star u * g) = g * (u * star u) * g := by
            rw [star_mul, star_star, hg_sa.star_eq]; simp only [mul_assoc]
      _ = x := by rw [hu_coiso, mul_one, CFC.sqrt_mul_sqrt_self x hx.nonneg]

/-- **Arveson's Subdiagonal Factorization Theorem**: every maximal finite subdiagonal algebra
`(M, Φ, τ, A)` has exact factorization `CStarAlgebra.HasFactorization (A : Set M)` in `M`. -/
theorem hasFactorization_of_isFiniteSubdiagonalAlgebra_of_isMaximalSubdiagonalAlgebra
    {M : VonNeumannAlgebra H} {Φ : M →ₚ[ℂ] M} {τ : M →ₚ[ℂ] ℂ} {A : Subalgebra ℂ M}
    (hfin : M.IsFiniteSubdiagonalAlgebra Φ τ A) (hmax : M.IsMaximalSubdiagonalAlgebra Φ A) :
    CStarAlgebra.HasFactorization (A : Set M) := by
  rw [(isMaximalSubdiagonalAlgebra_iff_eq_subdiagonalEnvelope hfin).mp hmax,
    ← coe_subdiagonalEnvelopeSubalgebra hfin]
  exact hasFactorization_subdiagonalEnvelopeSubalgebra hfin

/-- Every maximal finite subdiagonal algebra `(M, Φ, τ, A)` is logmodular in `M`. -/
theorem isLogmodular_of_isFiniteSubdiagonalAlgebra_of_isMaximalSubdiagonalAlgebra
    {M : VonNeumannAlgebra H} {Φ : M →ₚ[ℂ] M} {τ : M →ₚ[ℂ] ℂ} {A : Subalgebra ℂ M}
    (hfin : M.IsFiniteSubdiagonalAlgebra Φ τ A) (hmax : M.IsMaximalSubdiagonalAlgebra Φ A) :
    CStarAlgebra.IsLogmodular (A : Set M) :=
  (hasFactorization_of_isFiniteSubdiagonalAlgebra_of_isMaximalSubdiagonalAlgebra hfin hmax
    ).isLogmodular

end SubdiagonalFactorization

/-! ### Positive and Sharpness Witnesses for Finite Subdiagonal Algebras -/

section Witnesses

/-- Positive witness: `PositiveLinearMap.id ℂ M` is a faithful normal projection on any von Neumann
algebra `M`. -/
theorem isFaithfulNormalProjection_id (M : VonNeumannAlgebra H) :
    M.IsFaithfulNormalProjection (.id ℂ M) := by
  refine ⟨rfl, fun _ ↦ rfl, fun x hx ↦ ?_, continuous_id⟩
  change star x * x = 0 at hx
  have h0 : ‖star x * x‖ = 0 := by rw [hx, norm_zero]
  rw [CStarRing.norm_star_mul_self, mul_eq_zero, norm_eq_zero] at h0
  exact h0.elim id id

/-- Positive witness: `⊤ : Subalgebra ℂ M` is a maximal subdiagonal algebra in `M` with respect to
`PositiveLinearMap.id ℂ M`. -/
theorem isMaximalSubdiagonalAlgebra_top (M : VonNeumannAlgebra H) :
    M.IsMaximalSubdiagonalAlgebra (.id ℂ M) ⊤ := by
  refine ⟨⟨M.isFaithfulNormalProjection_id, ?_, fun _ _ _ _ ↦ rfl, fun _ _ ↦ ⟨trivial, trivial⟩⟩,
    fun _ _ hB ↦ top_unique hB⟩
  rw [isUltraweakDense_iff, dense_iff_closure_eq]
  exact Set.eq_univ_of_forall fun u ↦ subset_closure ⟨u.toElem, trivial, 0, trivial, by simp⟩

/-- Positive witness: for any faithful ultraweakly continuous tracial state `τ` on `M`,
`(M, PositiveLinearMap.id ℂ M, τ, ⊤)` is a finite subdiagonal algebra (maximal by
`isMaximalSubdiagonalAlgebra_top`). -/
theorem isFiniteSubdiagonalAlgebra_top {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (htr : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (hcont : M.IsUltraweakContinuousFunctional τ) :
    M.IsFiniteSubdiagonalAlgebra (.id ℂ M) τ ⊤ :=
  ⟨(M.isMaximalSubdiagonalAlgebra_top).1, htr, hfaith, hcont, fun _ ↦ rfl⟩

/-- Every vector matrix coefficient `m ↦ ⟪x, (m : H →L[ℂ] H) y⟫_ℂ` is ultraweakly continuous on
any concrete von Neumann algebra `M : VonNeumannAlgebra H`. -/
theorem continuous_ultraweak_inner_apply (M : VonNeumannAlgebra H) (x y : H) :
    M.IsUltraweakContinuousFunctional (fun m ↦ ⟪x, (m : H →L[ℂ] H) y⟫_ℂ) := by
  let ξ : lp (fun _ : ℕ ↦ H) 2 := lp.single 2 0 y
  let η : lp (fun _ : ℕ ↦ H) 2 := lp.single 2 0 x
  have hcont : Continuous (fun u : Ultraweak M ↦
      ⟪η, lp.ampliation ℕ 2 (u.toElem : H →L[ℂ] H) ξ⟫_ℂ) :=
    (ContinuousLinearMapUltraweak.continuous_inner_ampliation_apply ξ η).comp
      (Ultraweak.isInducing_toUltraweakCLM (M := M)).continuous
  exact hcont.congr fun _ ↦ by simp [η, ξ, lp.inner_single_left]

private lemma finTwo_expand_single (v : EuclideanSpace ℂ (Fin 2)) :
    v = v 0 • EuclideanSpace.single 0 (1 : ℂ) + v 1 • EuclideanSpace.single 1 (1 : ℂ) := by
  ext i; fin_cases i <;> simp

/-- Explicit diagonal conditional expectation
$\Phi(\bigl(\begin{smallmatrix} a & b \\ c & d \end{smallmatrix}\bigr)) = \mathrm{diag}(a, d)$ on
`⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))`. -/
noncomputable def diagTwoExpectation :
    (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) →ₚ[ℂ]
      (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) :=
  PositiveLinearMap.mk₀
    { toFun := fun T ↦
        ⟨diagTwoStarAlgHom (fun i ↦
          ⟪EuclideanSpace.single i (1 : ℂ), T.1 (EuclideanSpace.single i (1 : ℂ))⟫_ℂ), mem_top⟩
      map_add' := fun T S ↦ Subtype.ext <| by
        change diagTwoStarAlgHom _ = diagTwoStarAlgHom _ + diagTwoStarAlgHom _
        rw [← map_add]; congr 1; ext i; simp [add_apply]
      map_smul' := fun c T ↦ Subtype.ext <| by
        change diagTwoStarAlgHom _ = c • diagTwoStarAlgHom _
        rw [← map_smul]; congr 1; ext i; simp [smul_apply] }
    fun T hT ↦ Subtype.coe_le_coe.mp (map_nonneg diagTwoStarAlgHom fun i ↦
      (ContinuousLinearMap.nonneg_iff_isPositive.mp
        (Subtype.coe_le_coe.mpr hT)).inner_nonneg_right _)

theorem diagTwoExpectation_def (T : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))) :
    (diagTwoExpectation T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      diagTwoStarAlgHom (fun i ↦
        ⟪EuclideanSpace.single i (1 : ℂ), T.1 (EuclideanSpace.single i (1 : ℂ))⟫_ℂ) := rfl

@[simp, grind =]
theorem coe_diagTwoExpectation_apply (T : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))) :
    (diagTwoExpectation T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      diagTwoStarAlgHom (fun i ↦
        ⟪EuclideanSpace.single i (1 : ℂ), T.1 (EuclideanSpace.single i (1 : ℂ))⟫_ℂ) := rfl

/-- `diagTwoExpectation` is a faithful normal projection on
`⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))`. -/
theorem isFaithfulNormalProjection_diagTwoExpectation :
    (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))).IsFaithfulNormalProjection
      diagTwoExpectation := by
  let M2 : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)) := ⊤
  let e : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun i ↦ EuclideanSpace.single i (1 : ℂ)
  refine ⟨?_, fun T ↦ ?_, fun T hT ↦ ?_, ?_⟩
  · refine Subtype.ext ?_
    change diagTwoStarAlgHom (fun i ↦ ⟪e i, e i⟫_ℂ) = 1
    rw [show (fun i : Fin 2 ↦ ⟪e i, e i⟫_ℂ) = 1 by ext i; simp [e], map_one]
  · refine Subtype.ext ?_
    change diagTwoStarAlgHom _ = diagTwoStarAlgHom _
    congr 1; ext i
    have hdiag : diagTwoStarAlgHom (fun j ↦ ⟪e j, T.1 (e j)⟫_ℂ) (e i) =
        ⟪e i, T.1 (e i)⟫_ℂ • e i := by
      ext k; fin_cases i <;> fin_cases k <;> simp [e, diagTwoStarAlgHom_apply]
    change ⟪e i, diagTwoStarAlgHom (fun j ↦ ⟪e j, T.1 (e j)⟫_ℂ) (e i)⟫_ℂ = ⟪e i, T.1 (e i)⟫_ℂ
    rw [hdiag, inner_smul_right]; simp [e]
  · have hzero : ∀ i : Fin 2, T.1 (e i) = 0 := fun i ↦ by
      have hval := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w i)
        (DFunLike.congr_fun (congrArg Subtype.val hT) (e i))
      have he_i : (e i) i = 1 := by simp [e]
      change ⟪e i, (star T.1 * T.1) (e i)⟫_ℂ * (e i) i = 0 at hval
      rw [he_i, mul_one, ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
        ContinuousLinearMap.adjoint_inner_right, inner_self_eq_zero] at hval
      exact hval
    refine Subtype.ext (ContinuousLinearMap.ext fun v ↦ ?_)
    rw [finTwo_expand_single v, map_add, map_smul, map_smul, hzero 0, hzero 1,
      smul_zero, smul_zero, add_zero]; rfl
  · let p₀ : M2 := ⟨diagTwoStarAlgHom ![1, 0], mem_top⟩
    let p₁ : M2 := ⟨diagTwoStarAlgHom ![0, 1], mem_top⟩
    have hcongr : (fun u : Ultraweak M2 ↦ Ultraweak.ofElem (diagTwoExpectation u.toElem)) =
        fun u : Ultraweak M2 ↦
          ⟪e 0, u.toElem.1 (e 0)⟫_ℂ • Ultraweak.ofElem p₀ +
            ⟪e 1, u.toElem.1 (e 1)⟫_ℂ • Ultraweak.ofElem p₁ := by
      ext u : 1; apply Ultraweak.ext
      simp only [Ultraweak.toElem_add, Ultraweak.toElem_smul]; apply Subtype.ext
      ext v i; fin_cases i <;> simp [p₀, p₁, e, diagTwoStarAlgHom_apply]
    rw [hcongr]
    exact ((continuous_ultraweak_inner_apply M2 (e 0) (e 0)).smul continuous_const).add
      ((continuous_ultraweak_inner_apply M2 (e 1) (e 1)).smul continuous_const)

/-- Normalized trace $\tau(T) = \tfrac{1}{2}(\langle e_0, T e_0\rangle + \langle e_1, T e_1\rangle)$
on `⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))`. -/
noncomputable def normTraceTwo :
    (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀
    { toFun := fun T ↦ (2⁻¹ : ℂ) *
        (⟪EuclideanSpace.single 0 (1 : ℂ), T.1 (EuclideanSpace.single 0 (1 : ℂ))⟫_ℂ +
          ⟪EuclideanSpace.single 1 (1 : ℂ), T.1 (EuclideanSpace.single 1 (1 : ℂ))⟫_ℂ)
      map_add' := fun T S ↦ by
        change (2⁻¹ : ℂ) *
          (⟪EuclideanSpace.single 0 (1 : ℂ), (T.1 + S.1) (EuclideanSpace.single 0 (1 : ℂ))⟫_ℂ +
            ⟪EuclideanSpace.single 1 (1 : ℂ), (T.1 + S.1) (EuclideanSpace.single 1 (1 : ℂ))⟫_ℂ) = _
        simp only [add_apply, inner_add_right]; ring
      map_smul' := fun c T ↦ by
        change (2⁻¹ : ℂ) *
          (⟪EuclideanSpace.single 0 (1 : ℂ), (c • T.1) (EuclideanSpace.single 0 (1 : ℂ))⟫_ℂ +
            ⟪EuclideanSpace.single 1 (1 : ℂ), (c • T.1) (EuclideanSpace.single 1 (1 : ℂ))⟫_ℂ) = _
        simp only [smul_apply, inner_smul_right, RingHom.id_apply, smul_eq_mul]; ring }
    fun T hT ↦ by
      have hpos := ContinuousLinearMap.nonneg_iff_isPositive.mp (Subtype.coe_le_coe.mpr hT)
      exact mul_nonneg (by simp)
        (add_nonneg (hpos.inner_nonneg_right _) (hpos.inner_nonneg_right _))

theorem normTraceTwo_def (T : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))) :
    normTraceTwo T = (2⁻¹ : ℂ) *
      (⟪EuclideanSpace.single 0 (1 : ℂ), T.1 (EuclideanSpace.single 0 (1 : ℂ))⟫_ℂ +
        ⟪EuclideanSpace.single 1 (1 : ℂ), T.1 (EuclideanSpace.single 1 (1 : ℂ))⟫_ℂ) := rfl

@[simp, grind =]
theorem normTraceTwo_apply (T : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))) :
    normTraceTwo T = (2⁻¹ : ℂ) *
      (⟪EuclideanSpace.single 0 (1 : ℂ), T.1 (EuclideanSpace.single 0 (1 : ℂ))⟫_ℂ +
        ⟪EuclideanSpace.single 1 (1 : ℂ), T.1 (EuclideanSpace.single 1 (1 : ℂ))⟫_ℂ) := rfl

/-- `normTraceTwo` is a tracial state on `⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))`. -/
theorem isTracialState_normTraceTwo : normTraceTwo.IsTracialState := by
  let e : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun i ↦ EuclideanSpace.single i (1 : ℂ)
  rw [PositiveLinearMap.isTracialState_iff]
  refine ⟨?_, fun x y ↦ ?_⟩
  · rw [normTraceTwo_apply]
    change (2⁻¹ : ℂ) * (⟪e 0, e 0⟫_ℂ + ⟪e 1, e 1⟫_ℂ) = 1
    have he0 : ⟪e 0, e 0⟫_ℂ = 1 := by simp [e]
    have he1 : ⟪e 1, e 1⟫_ℂ = 1 := by simp [e]
    rw [he0, he1]; norm_num
  have hcomp : ∀ (A B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (i : Fin 2),
      ⟪e i, (A * B) (e i)⟫_ℂ = ⟪e i, A (e 0)⟫_ℂ * ⟪e 0, B (e i)⟫_ℂ +
        ⟪e i, A (e 1)⟫_ℂ * ⟪e 1, B (e i)⟫_ℂ := fun A B i ↦ by
    rw [mul_apply_eq_comp]
    conv_lhs => rw [finTwo_expand_single (B (e i))]
    simp only [map_add, map_smul, inner_add_right, inner_smul_right]
    have hcoord : ∀ j : Fin 2, (B (e i)) j = ⟪e j, B (e i)⟫_ℂ := fun j ↦ by
      dsimp only [e]; rw [EuclideanSpace.inner_single_left]; simp
    rw [hcoord 0, hcoord 1]; ring
  change (2⁻¹ : ℂ) * (⟪e 0, (x.1 * y.1) (e 0)⟫_ℂ + ⟪e 1, (x.1 * y.1) (e 1)⟫_ℂ) =
    (2⁻¹ : ℂ) * (⟪e 0, (y.1 * x.1) (e 0)⟫_ℂ + ⟪e 1, (y.1 * x.1) (e 1)⟫_ℂ)
  rw [hcomp x.1 y.1 0, hcomp x.1 y.1 1, hcomp y.1 x.1 0, hcomp y.1 x.1 1]; ring

/-- `normTraceTwo` is faithful on `⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))`. -/
theorem isFaithful_normTraceTwo : normTraceTwo.IsFaithful := by
  let e : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun i ↦ EuclideanSpace.single i (1 : ℂ)
  intro T hT
  have hsum : ⟪T.1 (e 0), T.1 (e 0)⟫_ℂ + ⟪T.1 (e 1), T.1 (e 1)⟫_ℂ = 0 := by
    have h := mul_eq_zero.mp hT
    rcases h with h2 | h0
    · norm_num at h2
    · simpa [ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
        ContinuousLinearMap.adjoint_inner_right, e] using h0
  have hre := congrArg Complex.re hsum
  simp only [Complex.add_re, Complex.zero_re] at hre
  have hre0 : (⟪T.1 (e 0), T.1 (e 0)⟫_ℂ).re = ‖T.1 (e 0)‖ ^ 2 := by
    simpa [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) (T.1 (e 0))
  have hre1 : (⟪T.1 (e 1), T.1 (e 1)⟫_ℂ).re = ‖T.1 (e 1)‖ ^ 2 := by
    simpa [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) (T.1 (e 1))
  rw [hre0, hre1] at hre
  have h0 : T.1 (e 0) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (by linarith [sq_nonneg ‖T.1 (e 1)‖]) (sq_nonneg _)))
  have h1 : T.1 (e 1) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (by linarith [sq_nonneg ‖T.1 (e 0)‖]) (sq_nonneg _)))
  refine Subtype.ext (ContinuousLinearMap.ext fun v ↦ ?_)
  rw [finTwo_expand_single v, map_add, map_smul, map_smul, h0, h1,
    smul_zero, smul_zero, add_zero]; rfl

/-- `normTraceTwo` is ultraweakly continuous on
`⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))`. -/
theorem isUltraweakContinuousFunctional_normTraceTwo :
    (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))).IsUltraweakContinuousFunctional
      normTraceTwo :=
  continuous_const.mul
    ((continuous_ultraweak_inner_apply _ _ _).add (continuous_ultraweak_inner_apply _ _ _))

/-- `normTraceTwo` is invariant under `diagTwoExpectation`. -/
@[grind =]
theorem normTraceTwo_diagTwoExpectation
    (T : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))) :
    normTraceTwo (diagTwoExpectation T) = normTraceTwo T := by
  let e : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun i ↦ EuclideanSpace.single i (1 : ℂ)
  have h0 : diagTwoStarAlgHom (fun j ↦ ⟪e j, T.1 (e j)⟫_ℂ) (e 0) = ⟪e 0, T.1 (e 0)⟫_ℂ • e 0 := by
    ext k; fin_cases k <;> simp [e, diagTwoStarAlgHom_apply]
  have h1 : diagTwoStarAlgHom (fun j ↦ ⟪e j, T.1 (e j)⟫_ℂ) (e 1) = ⟪e 1, T.1 (e 1)⟫_ℂ • e 1 := by
    ext k; fin_cases k <;> simp [e, diagTwoStarAlgHom_apply]
  simp only [normTraceTwo_apply, coe_diagTwoExpectation_apply]
  change (2⁻¹ : ℂ) * (⟪e 0, diagTwoStarAlgHom (fun j ↦ ⟪e j, T.1 (e j)⟫_ℂ) (e 0)⟫_ℂ +
    ⟪e 1, diagTwoStarAlgHom (fun j ↦ ⟪e j, T.1 (e j)⟫_ℂ) (e 1)⟫_ℂ) = _
  rw [h0, h1, inner_smul_right, inner_smul_right]; simp [e]

/-- Sharpness witness on `⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))`: the scalar subalgebra
`⊥` fails the subdiagonal ultraweak-density axiom for every `Φ`. -/
theorem not_isSubdiagonalAlgebra_bot_fin2
    (Φ : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) →ₚ[ℂ]
      (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))) :
    ¬ (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))).IsSubdiagonalAlgebra Φ ⊥ := by
  rintro ⟨-, hdense, -, -⟩
  let M2 : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)) := ⊤
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let T : M2 := ⟨diagTwoStarAlgHom ![1, 0], mem_top⟩
  have heq : ⟪e₀, (T : _ →L[ℂ] _) e₀⟫_ℂ = ⟪e₁, (T : _ →L[ℂ] _) e₁⟫_ℂ := by
    refine hdense.induction
      (P := fun u ↦ ⟪e₀, (u.toElem : _ →L[ℂ] _) e₀⟫_ℂ = ⟪e₁, (u.toElem : _ →L[ℂ] _) e₁⟫_ℂ) ?_
      (isClosed_eq (continuous_ultraweak_inner_apply M2 e₀ e₀)
        (continuous_ultraweak_inner_apply M2 e₁ e₁)) (Ultraweak.ofElem T)
    rintro u ⟨a, ha, b, hb, hab⟩
    obtain ⟨ca, rfl⟩ := Algebra.mem_bot.mp ha; obtain ⟨cb, rfl⟩ := Algebra.mem_bot.mp hb
    rw [← hab, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, star_smul, star_one]
    simp [e₀, e₁]
  have hT₀ : (T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) e₀ = e₀ := by
    ext i; fin_cases i <;> simp [T, e₀, diagTwoStarAlgHom_apply]
  have hT₁ : (T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) e₁ = 0 := by
    ext i; fin_cases i <;> simp [T, e₁, diagTwoStarAlgHom_apply]
  rw [hT₀, hT₁, inner_zero_right] at heq
  simp [e₀] at heq

/-- Complete non-commutative sharpness witness on `⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))`
with explicit `diagTwoExpectation` and `normTraceTwo`: the scalar subalgebra `⊥` satisfies
`diagTwoExpectation(⊥) ⊆ ⊥ ∩ star ⊥` and multiplicativity of `diagTwoExpectation` on `⊥`, yet is
not a subdiagonal algebra because `⊥ + star ⊥ = ⊥` is not ultraweakly dense in $M_2(\mathbb{C})$. -/
theorem not_isSubdiagonalAlgebra_diagTwoExpectation_bot :
    (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))).IsFaithfulNormalProjection
      diagTwoExpectation ∧
    normTraceTwo.IsTracialState ∧
    normTraceTwo.IsFaithful ∧
    (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))).IsUltraweakContinuousFunctional
      normTraceTwo ∧
    (∀ T, normTraceTwo (diagTwoExpectation T) = normTraceTwo T) ∧
    (∀ a ∈ (⊥ : Subalgebra ℂ (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))),
      diagTwoExpectation a ∈ (⊥ : Subalgebra ℂ _) ∧
        star (diagTwoExpectation a) ∈ (⊥ : Subalgebra ℂ _)) ∧
    (∀ a ∈ (⊥ : Subalgebra ℂ (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))),
      ∀ b ∈ (⊥ : Subalgebra ℂ _),
        diagTwoExpectation (a * b) = diagTwoExpectation a * diagTwoExpectation b) ∧
    ¬ (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))).IsSubdiagonalAlgebra
        diagTwoExpectation ⊥ := by
  have hΦ1 := isFaithfulNormalProjection_diagTwoExpectation.1
  have hfix : ∀ a ∈ (⊥ : Subalgebra ℂ (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))),
      diagTwoExpectation a = a := by
    intro a ha; obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp ha
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hΦ1]
  refine ⟨isFaithfulNormalProjection_diagTwoExpectation, isTracialState_normTraceTwo,
    isFaithful_normTraceTwo, isUltraweakContinuousFunctional_normTraceTwo,
    normTraceTwo_diagTwoExpectation, fun a ha ↦ ?_, fun a ha b hb ↦ ?_,
    not_isSubdiagonalAlgebra_bot_fin2 diagTwoExpectation⟩
  · rw [hfix a ha]; obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp ha
    refine ⟨(⊥ : Subalgebra ℂ _).algebraMap_mem c, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one, ← Algebra.algebraMap_eq_smul_one]
    exact (⊥ : Subalgebra ℂ _).algebraMap_mem (star c)
  · rw [hfix (a * b) (mul_mem ha hb), hfix a ha, hfix b hb]

end Witnesses

end VonNeumannAlgebra
