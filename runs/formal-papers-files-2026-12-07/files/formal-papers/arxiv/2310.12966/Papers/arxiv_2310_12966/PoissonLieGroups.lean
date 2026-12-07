module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amine Bahayou, "Bialgebra Structures on
   Flat Lie Algebras and Their Poisson-Lie Groups", arXiv:2310.12966v2,
   https://arxiv.org/abs/2310.12966. Original paper copyright (c) 2023 Amine Bahayou, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12966.FlatLieGroup
public import Papers.arxiv_2310_12966.CocycleNormalForm
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Flat Poisson–Lie Groups and Explicit Integration of Cocycles

This module formalizes the explicit integration theorems and examples of Section 7 of Amine
Bahayou, *Bialgebra Structures on Flat Lie Algebras and Their Poisson-Lie Groups*
(`arXiv:2310.12966v2`, lines 782–864), building on the simply connected flat Lie group
`FlatLieGroup` from `FlatLieGroup.lean` and the normal-form predicates from
`CocycleNormalForm.lean`, under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2310_12966.sklyaninCocycle`: Sklyanin group `1`-cocycle `Π_r(g) = Ad_g r - r`.
* `Papers.arxiv_2310_12966.aWedgePlane`, `Papers.arxiv_2310_12966.aWedgeUSubspace`,
  `Papers.arxiv_2310_12966.IsPlaneNormalizedCocycle`: plane-normalization condition for
  explicit integration of Lie algebra `1`-cocycles.
* `Papers.arxiv_2310_12966.integratedNormalizedCocycle`,
  `Papers.arxiv_2310_12966.totalPoissonCocycle`: explicit group `1`-cocycles `Π_R` and
  `Π = Π_r + Π_R`.
* `Papers.arxiv_2310_12966.nilCoord`, `Papers.arxiv_2310_12966.nilBasisVec`: nilradical
  exponential coordinates and basis vectors for `N ≅ ℝ^{l₀} × (ℝ²)^m`.
* `Papers.arxiv_2310_12966.e2Λ`, `Papers.arxiv_2310_12966.e2Cocycle`: `3`-dimensional
  Euclidean Lie algebra `e(2)` and its normalized cocycle `R(x) = s ∧ x`.

## Main results

* `Papers.arxiv_2310_12966.prop_sklyanin`: **Proposition 7.1** (`prop:sklyanin`).
* `Papers.arxiv_2310_12966.IsNormalizedCocycle.isPlaneNormalizedCocycle`,
  `Papers.arxiv_2310_12966.IsJNormalizedCocycle.isPlaneNormalizedCocycle`: bridge lemmas
  connecting Theorem 4.1 (`CocycleNormalForm.lean`) directly to Theorem 7.2.
* `Papers.arxiv_2310_12966.thm_explicit_integration`,
  `Papers.arxiv_2310_12966.totalPoissonCocycle_integrates`: **Theorem 7.2**
  (`thm:explicit-integration`).
* `Papers.arxiv_2310_12966.cor_polynomial`, `Papers.arxiv_2310_12966.cor_polynomial_coords`:
  **Corollary 7.3** (`cor:polynomial`).
* `Papers.arxiv_2310_12966.ex_E2_explicit_integration`,
  `Papers.arxiv_2310_12966.ex_E2_sign_typo_counterexample`: **Example 7.4** (`ex:E2`) with the
  corrected `+(1/2)(u₁² + u₂²) d₁ ∧ d₂` coefficient and counterexample to `manuscript.tex:855`.

## References

* Amine Bahayou, *Bialgebra Structures on Flat Lie Algebras and Their Poisson-Lie Groups*,
  `arXiv:2310.12966v2`, Section 7.
-/

public section

namespace Papers.arxiv_2310_12966

private lemma flat_add_apply {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}
    (x y : FlatLieAlgebra k₀ l₀ m Λ) (idx : FlatLieIndex k₀ l₀ m) :
    (x + y) idx = x idx + y idx := rfl

private lemma flat_sum_apply {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ} {ι : Type}
    (s : Finset ι) (f : ι → FlatLieAlgebra k₀ l₀ m Λ) (idx : FlatLieIndex k₀ l₀ m) :
    (∑ i ∈ s, f i) idx = ∑ i ∈ s, f i idx := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, flat_add_apply, ih]

/-! ### 1. Coboundary Integration — Proposition 7.1 (Sklyanin) -/

section Sklyanin

variable {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}

/-- The Sklyanin group `1`-cocycle `Π_r(g) = Ad_g r - r` (`eq:Pi-r`). -/
noncomputable def sklyaninCocycle (r : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ))
    (g : FlatLieGroup k₀ l₀ m Λ) : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ) :=
  adWedge2Group g r - r

/-- **Proposition 7.1** (`prop:sklyanin`, `eq:Pi-r`): `Π_r(g) = Ad_g r - r` is the unique group
`1`-cocycle integrating the coboundary `ad r`. -/
theorem prop_sklyanin (r : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)) :
    IsGroupOneCocycle (sklyaninCocycle r) ∧
      HasInfinitesimalCocycle (sklyaninCocycle r) (adCoboundary (R := ℝ) r) ∧
      ∀ P : FlatLieGroup k₀ l₀ m Λ → ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ),
        IsGroupOneCocycle P → HasInfinitesimalCocycle P (adCoboundary (R := ℝ) r) →
          P = sklyaninCocycle r := by
  have hcoc : IsGroupOneCocycle (sklyaninCocycle r) := isGroupOneCocycle_iff.mpr fun g h ↦ by
    simp only [sklyaninCocycle, adWedge2Group_mul_apply, map_sub]; abel
  have hinf : HasInfinitesimalCocycle (sklyaninCocycle r) (adCoboundary (R := ℝ) r) := by
    refine hasInfinitesimalCocycle_iff.mpr ⟨fun s α β ↦ ?_, fun n α β ↦ ?_⟩
    · convert (hasDerivAt_pairWedge2_adWedge2Group_expS α β s r 0).fun_sub
          (hasDerivAt_const 0 (pairWedge2 α β r)) using 1
      · ext t; simp [sklyaninCocycle, map_sub]
      · simp
    · convert (hasDerivAt_pairWedge2_adWedge2Group_expN α β n r 0).fun_sub
          (hasDerivAt_const 0 (pairWedge2 α β r)) using 1
      · ext t; simp [sklyaninCocycle, map_sub]
      · simp
  exact ⟨hcoc, hinf, fun P hP hdP ↦ groupOneCocycle_unique hP hdP hcoc hinf⟩

end Sklyanin

/-! ### 2. Integration of Normalized Cocycles — Theorem 7.2 -/

section ExplicitIntegration

variable {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}

variable (k₀ l₀ m Λ) in
/-- Subspace `(s ∧ P_ℓ) ⊕ (z ∧ P_ℓ) = a ∧ P_ℓ` spanned by `x ∧ v` with `x ∈ a` and `v ∈ P_ℓ`. -/
noncomputable def aWedgePlane (ℓ : Fin m) : Submodule ℝ (⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)) :=
  Submodule.span ℝ
    {r | ∃ x ∈ aSubspace k₀ l₀ m Λ, ∃ v ∈ weightPlane k₀ l₀ m Λ ℓ, r = wedge2 (R := ℝ) x v}

variable (k₀ l₀ m Λ) in
/-- Subspace `a ∧ u` spanned by bivectors `x ∧ v` with `x ∈ a` and `v ∈ u`. -/
noncomputable def aWedgeUSubspace : Submodule ℝ (⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)) :=
  Submodule.span ℝ
    {r | ∃ x ∈ aSubspace k₀ l₀ m Λ, ∃ v ∈ uSubspace k₀ l₀ m Λ, r = wedge2 (R := ℝ) x v}

/-- A `1`-cocycle `R : g → ⋀^2 g` is *plane-normalized* (`thm:cocycle-normal-form`) if
`R(s ⊕ z) ⊆ (⋀^2 g)^g` and `R(P_ℓ) ⊆ (s ∧ P_ℓ) ⊕ (z ∧ P_ℓ)` for every weight plane `P_ℓ`. -/
def IsPlaneNormalizedCocycle
    (R : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)) : Prop :=
  IsLieOneCocycleWedge2 R ∧
    (∀ a ∈ aSubspace k₀ l₀ m Λ, R a ∈ invariantWedge2 ℝ (FlatLieAlgebra k₀ l₀ m Λ)) ∧
    (∀ ℓ : Fin m, ∀ v ∈ weightPlane k₀ l₀ m Λ ℓ, R v ∈ aWedgePlane k₀ l₀ m Λ ℓ)

/-- Every normal-form `1`-cocycle from Theorem 4.1 (`IsNormalizedCocycle`) satisfies the
plane-normalization condition `IsPlaneNormalizedCocycle` required by Theorem 7.2. -/
theorem IsNormalizedCocycle.isPlaneNormalizedCocycle
    {R : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)}
    (hR : IsNormalizedCocycle R) : IsPlaneNormalizedCocycle R := by
  refine ⟨hR.isLieOneCocycle, fun a ha ↦ hR.map_aSubspace_mem ha, fun ℓ v hv ↦ ?_⟩
  obtain ⟨X, Y, Z, W, hX, hY, hZ, hW, hEq⟩ := hR.on_weightPlane ℓ
  rw [hEq v hv]
  have hJv : planeComplexStruct k₀ l₀ m Λ ℓ v ∈ weightPlane k₀ l₀ m Λ ℓ := by
    rw [planeComplexStruct_apply]
    exact Submodule.sub_mem _
      (Submodule.smul_mem _ _ (dEven_mem_weightPlane ℓ))
      (Submodule.smul_mem _ _ (dOdd_mem_weightPlane ℓ))
  exact Submodule.add_mem _
    (Submodule.add_mem _
      (Submodule.add_mem _
        (Submodule.subset_span ⟨X, mem_aSubspace_iff.mpr (Submodule.mem_sup_left hX), v, hv, rfl⟩)
        (Submodule.subset_span ⟨Y, mem_aSubspace_iff.mpr (Submodule.mem_sup_left hY),
          planeComplexStruct k₀ l₀ m Λ ℓ v, hJv, rfl⟩))
      (Submodule.subset_span ⟨Z, mem_aSubspace_iff.mpr (Submodule.mem_sup_right hZ), v, hv, rfl⟩))
    (Submodule.subset_span ⟨W, mem_aSubspace_iff.mpr (Submodule.mem_sup_right hW),
      planeComplexStruct k₀ l₀ m Λ ℓ v, hJv, rfl⟩)

/-- Every `J_ℓ`-normalized `1`-cocycle from Theorem 4.1 (`IsJNormalizedCocycle`) satisfies the
plane-normalization condition `IsPlaneNormalizedCocycle` required by Theorem 7.2. -/
theorem IsJNormalizedCocycle.isPlaneNormalizedCocycle {hkm : k₀ ≤ m}
    {R : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)}
    (hR : IsJNormalizedCocycle hkm R) : IsPlaneNormalizedCocycle R :=
  hR.isNormalizedCocycle.isPlaneNormalizedCocycle

private lemma bracket_nToAlg_of_mem_uSubspace (n : (Fin l₀ → ℝ) × (Fin m → ℝ × ℝ))
    {v : FlatLieAlgebra k₀ l₀ m Λ} (hv : v ∈ uSubspace k₀ l₀ m Λ) :
    ⁅nToAlg (Λ := Λ) n, v⁆ = 0 := by
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [lie_add, ha, hb, add_zero])
    (fun _ _ _ ha ↦ by rw [lie_smul, ha, smul_zero]) hv
  rintro _ (⟨ℓ, rfl⟩ | ⟨ℓ, rfl⟩) <;>
    (ext idx; rw [flatLieAlgebra_bracket]; rcases idx with i | j | ⟨k, p⟩
     · exact flatLieBracket_inl ..
     · exact flatLieBracket_inr_inl ..
     · match p with
       | ⟨0, _⟩ => change flatLieBracket k₀ l₀ m Λ _ _ (Sum.inr (Sum.inr (k, 0))) = 0; simp
       | ⟨1, _⟩ => change flatLieBracket k₀ l₀ m Λ _ _ (Sum.inr (Sum.inr (k, 1))) = 0; simp)

private lemma adWedge2_adWedge2_normalized_nToAlg
    {R : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)}
    (hR : IsPlaneNormalizedCocycle R) (n₁ n₂ n₃ : (Fin l₀ → ℝ) × (Fin m → ℝ × ℝ)) :
    adWedge2 (R := ℝ) (nToAlg n₁) (adWedge2 (R := ℝ) (nToAlg n₂) (R (nToAlg n₃))) = 0 := by
  have hmem := nToAlg_mem_zSubspace_sup_uSubspace (Λ := Λ) n₃
  rw [Submodule.mem_sup] at hmem
  rcases hmem with ⟨z, hz, u, hu, hzu⟩
  rw [← hzu, map_add, map_add, map_add]
  have hz_inv := mem_invariantWedge2_iff.mp
    (hR.2.1 z (mem_aSubspace_iff.mpr (Submodule.mem_sup_right hz))) (nToAlg n₂)
  rw [hz_inv, map_zero, zero_add]
  have hu_mem : R u ∈ aWedgeUSubspace k₀ l₀ m Λ := by
    have hle : Submodule.map R (uSubspace k₀ l₀ m Λ) ≤ aWedgeUSubspace k₀ l₀ m Λ := by
      rw [uSubspace_eq_iSup_weightPlane, Submodule.map_iSup]
      refine iSup_le fun ℓ ↦ Submodule.map_le_iff_le_comap.mpr fun x hx ↦ ?_
      have hsub : aWedgePlane k₀ l₀ m Λ ℓ ≤ aWedgeUSubspace k₀ l₀ m Λ :=
        Submodule.span_le.mpr fun _ ⟨a, ha, v, hv, hr⟩ ↦
          Submodule.subset_span ⟨a, ha, v, weightPlane_le_uSubspace ℓ hv, hr⟩
      exact hsub (hR.2.2 ℓ x hx)
    exact hle (Submodule.mem_map_of_mem hu)
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add, map_add, ha, hb, add_zero])
    (fun _ _ _ ha ↦ by rw [map_smul, map_smul, ha, smul_zero]) hu_mem
  rintro _ ⟨x, _, v, hv, rfl⟩
  rw [adWedge2_wedge2, bracket_nToAlg_of_mem_uSubspace n₂ hv, wedge2_zero_right, add_zero,
    adWedge2_wedge2, bracket_nToAlg_bracket, bracket_nToAlg_of_mem_uSubspace n₁ hv,
    wedge2_zero_left, wedge2_zero_right, add_zero]

private lemma linear_eval_eq_sum (L : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ℝ)
    (x : FlatLieAlgebra k₀ l₀ m Λ) :
    L x = ∑ idx : FlatLieIndex k₀ l₀ m, x idx * L (flatLieBasis k₀ l₀ m Λ idx) :=
  dual_eval_eq_sum L x

private lemma normalized_adS_equivariant
    {R : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)}
    (hR : IsPlaneNormalizedCocycle R) (s : Fin k₀ → ℝ) (x : FlatLieAlgebra k₀ l₀ m Λ) :
    adWedge2Group (expS s) (R x) = R (adS s x) := by
  have hcomm_lie : ∀ y : FlatLieAlgebra k₀ l₀ m Λ,
      R ⁅sToAlg (l₀ := l₀) (Λ := Λ) s, y⁆ =
        adWedge2 (R := ℝ) (sToAlg (l₀ := l₀) (Λ := Λ) s) (R y) := fun y ↦ by
    have hinv := mem_invariantWedge2_iff.mp
      (hR.2.1 (sToAlg s) (mem_aSubspace_iff.mpr (Submodule.mem_sup_left (sToAlg_mem_sSubspace s))))
      y
    rw [(isLieOneCocycleWedge2_def R).mp hR.1 (sToAlg s) y, hinv, sub_zero]
  suffices h : adWedge2Group (expS (-s)) (R (adS s x)) = R x by
    have := congrArg (adWedge2Group (expS s)) h
    simpa [← adWedge2Group_mul_apply, ← expS_add] using this.symm
  apply wedge2_ext_pairWedge2; intro α β
  let φ : ℝ → ℝ := fun t ↦ pairWedge2 α β (adWedge2Group (expS (-(t • s))) (R (adS (t • s) x)))
  have hφ : ∀ t₀ : ℝ, HasDerivAt φ 0 t₀ := fun t₀ ↦ by
    have hsum := HasDerivAt.fun_sum fun idx (_ : idx ∈ Finset.univ) ↦
      (hasDerivAt_adS_coord s x idx t₀).fun_mul
        (hasDerivAt_pairWedge2_adWedge2Group_expS α β (-s) (R (flatLieBasis k₀ l₀ m Λ idx)) t₀)
    have hzero :
        (∑ idx : FlatLieIndex k₀ l₀ m,
          (⁅sToAlg (l₀ := l₀) (Λ := Λ) s, adS (Λ := Λ) (t₀ • s) x⁆ idx *
              pairWedge2 α β (adWedge2Group (expS (t₀ • (-s))) (R (flatLieBasis k₀ l₀ m Λ idx))) +
            adS (Λ := Λ) (t₀ • s) x idx *
              pairWedge2 α β (adWedge2 (R := ℝ) (sToAlg (-s))
                (adWedge2Group (expS (t₀ • (-s))) (R (flatLieBasis k₀ l₀ m Λ idx)))))) = 0 := by
      rw [Finset.sum_add_distrib]
      let L₁ : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ℝ :=
        (pairWedge2 α β ∘ₗ adWedge2Group (expS (t₀ • (-s)))) ∘ₗ R
      let L₂ : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ℝ :=
        (pairWedge2 α β ∘ₗ adWedge2 (R := ℝ) (sToAlg (-s)) ∘ₗ
          adWedge2Group (expS (t₀ • (-s)))) ∘ₗ R
      change (∑ idx, ⁅sToAlg (l₀ := l₀) (Λ := Λ) s, adS (t₀ • s) x⁆ idx *
            L₁ (flatLieBasis k₀ l₀ m Λ idx)) +
          (∑ idx, adS (t₀ • s) x idx * L₂ (flatLieBasis k₀ l₀ m Λ idx)) = 0
      rw [← linear_eval_eq_sum L₁, ← linear_eval_eq_sum L₂]
      simp only [L₁, L₂, LinearMap.comp_apply, hcomm_lie, adWedge2Group_comm_adWedge2]
      have hfix : AdGroup (expS (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ) (t₀ • (-s)))
          (sToAlg (l₀ := l₀) (Λ := Λ) s) = sToAlg (l₀ := l₀) (Λ := Λ) s := by simp
      have hneg : adWedge2 (R := ℝ) (sToAlg (l₀ := l₀) (Λ := Λ) (-s))
          (adWedge2Group (expS (t₀ • (-s))) (R (adS (t₀ • s) x))) =
          -adWedge2 (R := ℝ) (sToAlg (l₀ := l₀) (Λ := Λ) s)
            (adWedge2Group (expS (t₀ • (-s))) (R (adS (t₀ • s) x))) := by
        rw [← adCoboundary_apply, ← adCoboundary_apply, map_neg, map_neg]
      rw [hfix, hneg, map_neg, add_neg_cancel]
    rw [hzero] at hsum
    convert hsum using 1
    ext t
    let L : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ℝ :=
      (pairWedge2 α β ∘ₗ adWedge2Group (expS (t • (-s)))) ∘ₗ R
    have hneg : -(t • s) = t • (-s) := by rw [smul_neg]
    change pairWedge2 α β (adWedge2Group (expS (-(t • s))) (R (adS (t • s) x))) =
      ∑ idx, adS (Λ := Λ) (t • s) x idx * L (flatLieBasis k₀ l₀ m Λ idx)
    rw [← linear_eval_eq_sum L, hneg]; rfl
  simpa [φ] using is_const_of_deriv_eq_zero (fun t ↦ (hφ t).differentiableAt)
    (fun t ↦ (hφ t).deriv) 1 0

/-- Explicit group `1`-cocycle `Π_R` integrating a normalized Lie algebra `1`-cocycle `R`
(`eq:Pi-R-general`): `Π_R(s · n) = R(s) + Ad_s (R(n) + (1/2) [n, R(n)])`. -/
noncomputable def integratedNormalizedCocycle
    (R : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ))
    (g : FlatLieGroup k₀ l₀ m Λ) : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ) :=
  R (sToAlg g.sPart) +
    adWedge2Group (expS g.sPart)
      (R (nToAlg (g.zPart, g.uPart)) +
        (1 / 2 : ℝ) • adWedge2 (R := ℝ) (nToAlg (g.zPart, g.uPart))
          (R (nToAlg (g.zPart, g.uPart))))

@[simp] theorem integratedNormalizedCocycle_expS
    (R : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)) (s : Fin k₀ → ℝ) :
    integratedNormalizedCocycle R (expS s) = R (sToAlg s) := by
  simp [integratedNormalizedCocycle, show (0, 0) = (0 : (Fin l₀ → ℝ) × (Fin m → ℝ × ℝ)) by rfl]

@[simp] theorem integratedNormalizedCocycle_expN
    (R : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ))
    (n : (Fin l₀ → ℝ) × (Fin m → ℝ × ℝ)) :
    integratedNormalizedCocycle R (expN n) =
      R (nToAlg n) + (1 / 2 : ℝ) • adWedge2 (R := ℝ) (nToAlg n) (R (nToAlg n)) := by
  simp [integratedNormalizedCocycle]

/-- **Theorem 7.2** (`thm:explicit-integration`, `eq:Pi-R-formula`, `eq:Pi-R-general`):
for any plane-normalized `1`-cocycle `R`, `Π_R(s · n) = R(s) + Ad_s (R(n) + (1/2)[n, R(n)])` is
the unique group `1`-cocycle on `G = S ⋉ N` integrating `R`. -/
theorem thm_explicit_integration
    {R : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)}
    (hR : IsPlaneNormalizedCocycle R) :
    IsGroupOneCocycle (integratedNormalizedCocycle R) ∧
      HasInfinitesimalCocycle (integratedNormalizedCocycle R) R ∧
      (∀ s : Fin k₀ → ℝ, integratedNormalizedCocycle R (expS s) = R (sToAlg s)) ∧
      (∀ n : (Fin l₀ → ℝ) × (Fin m → ℝ × ℝ),
        integratedNormalizedCocycle R (expN n) =
          R (nToAlg n) + (1 / 2 : ℝ) • adWedge2 (R := ℝ) (nToAlg n) (R (nToAlg n))) ∧
      (∀ P : FlatLieGroup k₀ l₀ m Λ → ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ),
        IsGroupOneCocycle P → HasInfinitesimalCocycle P R →
          P = integratedNormalizedCocycle R) := by
  have hcoc : IsGroupOneCocycle (integratedNormalizedCocycle R) :=
    isGroupOneCocycle_iff.mpr fun g h ↦ by
      set n₁ : (Fin l₀ → ℝ) × (Fin m → ℝ × ℝ) := (g.zPart, g.uPart)
      set n₂ : (Fin l₀ → ℝ) × (Fin m → ℝ × ℝ) := (h.zPart, h.uPart)
      set n₁' : (Fin l₀ → ℝ) × (Fin m → ℝ × ℝ) := (g.zPart, rotAction Λ (-h.sPart) g.uPart)
      have hn₁'_alg : nToAlg (Λ := Λ) n₁' = adS (-h.sPart) (nToAlg n₁) := (adS_nToAlg _ _ _).symm
      have hRs₂_inv : adWedge2Group g (R (sToAlg h.sPart)) = R (sToAlg h.sPart) :=
        adWedge2Group_eq_self_of_mem_invariantWedge2
          (hR.2.1 _ (mem_aSubspace_iff.mpr (Submodule.mem_sup_left (sToAlg_mem_sSubspace h.sPart))))
          g
      have hsym : adWedge2 (R := ℝ) (nToAlg n₂) (R (nToAlg n₁')) =
          adWedge2 (R := ℝ) (nToAlg n₁') (R (nToAlg n₂)) := by
        have h0 := (isLieOneCocycleWedge2_def R).mp hR.1 (nToAlg n₁') (nToAlg n₂)
        rw [bracket_nToAlg_nToAlg, map_zero] at h0
        exact (sub_eq_zero.mp h0.symm).symm
      have hconj : g * expS h.sPart = expS (g.sPart + h.sPart) * expN n₁' :=
        FlatLieGroup.ext (by simp) (by simp [n₁']) (by simp [n₁'])
      have hAd_n₁' :
          adWedge2Group (expN n₁')
            (R (nToAlg n₂) + (1 / 2 : ℝ) • adWedge2 (R := ℝ) (nToAlg n₂) (R (nToAlg n₂))) =
          R (nToAlg n₂) + (1 / 2 : ℝ) • adWedge2 (R := ℝ) (nToAlg n₂) (R (nToAlg n₂)) +
            adWedge2 (R := ℝ) (nToAlg n₁') (R (nToAlg n₂)) := by
        rw [adWedge2Group_expN_eq]
        simp only [map_add, map_smul, adWedge2_adWedge2_normalized_nToAlg hR, smul_zero, add_zero]
      have hadS_cancel : adS (Λ := Λ) h.sPart (adS (-h.sPart) (nToAlg n₁)) = nToAlg n₁ := by
        change (adS h.sPart ∘ₗ adS (-h.sPart)) (nToAlg n₁) = nToAlg n₁
        rw [← adS_add, add_neg_cancel, adS_zero, LinearMap.id_apply]
      have heq_n₁ : adWedge2Group (expS h.sPart) (R (nToAlg n₁')) = R (nToAlg n₁) := by
        rw [normalized_adS_equivariant hR, hn₁'_alg, hadS_cancel]
      have heq_ad_n₁ :
          adWedge2Group (expS h.sPart) (adWedge2 (R := ℝ) (nToAlg n₁') (R (nToAlg n₁'))) =
          adWedge2 (R := ℝ) (nToAlg n₁) (R (nToAlg n₁)) := by
        rw [adWedge2Group_comm_adWedge2, AdGroup_expS, hn₁'_alg, hadS_cancel,
          normalized_adS_equivariant hR, hadS_cancel]
      have hsplit :
          adWedge2Group (expS (g.sPart + h.sPart)) (R (nToAlg n₁')) +
            (1 / 2 : ℝ) • adWedge2Group (expS (g.sPart + h.sPart))
              (adWedge2 (R := ℝ) (nToAlg n₁') (R (nToAlg n₁'))) =
          adWedge2Group (expS g.sPart) (R (nToAlg n₁)) +
            (1 / 2 : ℝ) • adWedge2Group (expS g.sPart)
              (adWedge2 (R := ℝ) (nToAlg n₁) (R (nToAlg n₁))) := by
        rw [expS_add, adWedge2Group_mul_apply, adWedge2Group_mul_apply, heq_n₁, heq_ad_n₁]
      have hmul_rhs : adWedge2Group g (integratedNormalizedCocycle R h) =
          R (sToAlg h.sPart) +
            adWedge2Group (expS (g.sPart + h.sPart))
              (R (nToAlg n₂) + (1 / 2 : ℝ) • adWedge2 (R := ℝ) (nToAlg n₂) (R (nToAlg n₂)) +
                adWedge2 (R := ℝ) (nToAlg n₁') (R (nToAlg n₂))) := by
        rw [integratedNormalizedCocycle, map_add, hRs₂_inv, ← adWedge2Group_mul_apply, hconj,
          adWedge2Group_mul_apply, hAd_n₁']
      have hsum_n : nToAlg (Λ := Λ) (n₁' + n₂) = nToAlg n₁' + nToAlg n₂ := map_add _ _ _
      have hR_sum : R (nToAlg (n₁' + n₂)) = R (nToAlg n₁') + R (nToAlg n₂) := by
        rw [hsum_n, map_add]
      have had_sum : adWedge2 (R := ℝ) (nToAlg (n₁' + n₂)) (R (nToAlg (n₁' + n₂))) =
          adWedge2 (R := ℝ) (nToAlg n₁') (R (nToAlg n₁')) +
            adWedge2 (R := ℝ) (nToAlg n₂) (R (nToAlg n₂)) +
            (2 : ℝ) • adWedge2 (R := ℝ) (nToAlg n₁') (R (nToAlg n₂)) := by
        rw [hsum_n, map_add, ← adCoboundary_apply, map_add, adCoboundary_apply, adCoboundary_apply,
          map_add, map_add, hsym]
        module
      have hpair_mul : ((g * h).zPart, (g * h).uPart) = n₁' + n₂ := by
        simp only [FlatLieGroup.mul_zPart, FlatLieGroup.mul_uPart]; rfl
      rw [hmul_rhs, integratedNormalizedCocycle, integratedNormalizedCocycle,
        FlatLieGroup.mul_sPart, hpair_mul, had_sum, hR_sum]
      simp only [map_add, map_smul]
      rw [← hsplit]; module
  have hinf : HasInfinitesimalCocycle (integratedNormalizedCocycle R) R := by
    refine hasInfinitesimalCocycle_iff.mpr ⟨fun s α β ↦ ?_, fun n α β ↦ ?_⟩
    · have hfn : (fun t : ℝ ↦ pairWedge2 α β (integratedNormalizedCocycle R (expS (t • s)))) =
          fun t : ℝ ↦ t * pairWedge2 α β (R (sToAlg s)) := by ext t; simp [map_smul]
      rw [hfn]; simpa using (hasDerivAt_id (0 : ℝ)).mul_const (pairWedge2 α β (R (sToAlg s)))
    · have hfn : (fun t : ℝ ↦ pairWedge2 α β (integratedNormalizedCocycle R (expN (t • n)))) =
          fun t : ℝ ↦ t * pairWedge2 α β (R (nToAlg n)) +
            (1 / 2 : ℝ) * (t * t) *
              pairWedge2 α β (adWedge2 (R := ℝ) (nToAlg n) (R (nToAlg n))) := by
        ext t
        have had_smul : adWedge2 (R := ℝ) (nToAlg (t • n)) (R (nToAlg (t • n))) =
            (t * t) • adWedge2 (R := ℝ) (nToAlg n) (R (nToAlg n)) := by
          rw [map_smul, map_smul, map_smul, ← adCoboundary_apply, map_smul, adCoboundary_apply,
            smul_smul]
        rw [integratedNormalizedCocycle_expN, had_smul, map_add, map_smul, map_smul, map_smul,
          map_smul, map_smul]
        simp only [smul_eq_mul]; ring
      rw [hfn]
      have hd1 := (hasDerivAt_id (0 : ℝ)).mul_const (pairWedge2 α β (R (nToAlg n)))
      have hd2 := (((hasDerivAt_id (0 : ℝ)).fun_mul (hasDerivAt_id (0 : ℝ))).const_mul
        (1 / 2 : ℝ)).mul_const (pairWedge2 α β (adWedge2 (R := ℝ) (nToAlg n) (R (nToAlg n))))
      simpa using hd1.fun_add hd2
  exact ⟨hcoc, hinf, integratedNormalizedCocycle_expS R, integratedNormalizedCocycle_expN R,
    fun P hP hdP ↦ groupOneCocycle_unique hP hdP hcoc hinf⟩

/-- Total Poisson–Lie group `1`-cocycle `Π = Π_r + Π_R` integrating `ξ = ad r + R`. -/
noncomputable def totalPoissonCocycle (r : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ))
    (R : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ))
    (g : FlatLieGroup k₀ l₀ m Λ) : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ) :=
  sklyaninCocycle r g + integratedNormalizedCocycle R g

/-- The total cocycle `Π_r + Π_R` integrates `ad r + R`. -/
theorem totalPoissonCocycle_integrates (r : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ))
    {R : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)}
    (hR : IsPlaneNormalizedCocycle R) :
    IsGroupOneCocycle (totalPoissonCocycle r R) ∧
      HasInfinitesimalCocycle (totalPoissonCocycle r R) (adCoboundary (R := ℝ) r + R) :=
  ⟨isGroupOneCocycle_add (prop_sklyanin r).1 (thm_explicit_integration hR).1,
   hasInfinitesimalCocycle_add (prop_sklyanin r).2.1 (thm_explicit_integration hR).2.1⟩

end ExplicitIntegration

/-! ### 3. Polynomial Nature along Nilradical Fibers — Corollary 7.3 -/

section PolynomialNature

variable {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}

/-- **Corollary 7.3** (`cor:polynomial`, univariate polynomial form): along every fiber ray
`t ↦ exp(s) · exp(t n)` in the nilradical `N`, every bivector coordinate of `Π = Π_r + Π_R` is
given by a real polynomial `p : Polynomial ℝ` of degree at most `2`. -/
theorem cor_polynomial (r : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ))
    (R : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ))
    (s : Fin k₀ → ℝ) (n : (Fin l₀ → ℝ) × (Fin m → ℝ × ℝ))
    (α β : Module.Dual ℝ (FlatLieAlgebra k₀ l₀ m Λ)) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ 2 ∧
      ∀ t : ℝ,
        pairWedge2 α β (totalPoissonCocycle r R (expS s * expN (t • n))) = p.eval t := by
  let c₀ : ℝ := pairWedge2 α β (adWedge2Group (expS s) r - r + R (sToAlg s))
  let c₁ : ℝ := pairWedge2 α β
    (adWedge2Group (expS s) (adWedge2 (R := ℝ) (nToAlg n) r + R (nToAlg n)))
  let c₂ : ℝ := (1 / 2 : ℝ) * pairWedge2 α β
    (adWedge2Group (expS s)
      (adWedge2 (R := ℝ) (nToAlg n) (adWedge2 (R := ℝ) (nToAlg n) r) +
        adWedge2 (R := ℝ) (nToAlg n) (R (nToAlg n))))
  refine ⟨Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X + Polynomial.C c₂ * Polynomial.X ^ 2,
    ?_, fun t ↦ ?_⟩
  · have hd0 : (Polynomial.C c₀).natDegree ≤ 2 := by simp
    have hd1 : (Polynomial.C c₁ * Polynomial.X).natDegree ≤ 2 :=
      le_trans (Polynomial.natDegree_C_mul_le c₁ Polynomial.X) (by simp)
    have hd2 : (Polynomial.C c₂ * Polynomial.X ^ 2).natDegree ≤ 2 :=
      le_trans (Polynomial.natDegree_C_mul_le c₂ (Polynomial.X ^ 2)) (by simp)
    exact le_trans (Polynomial.natDegree_add_le _ _)
      (max_le (le_trans (Polynomial.natDegree_add_le _ _) (max_le hd0 hd1)) hd2)
  · have hsmul_ad : ∀ (x : FlatLieAlgebra k₀ l₀ m Λ) (b : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)),
        adWedge2 (R := ℝ) (t • x) b = t • adWedge2 (R := ℝ) x b := fun x b ↦ by
      rw [← adCoboundary_apply, map_smul, adCoboundary_apply]
    have hmul : expS (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ) s * expN (t • n) =
        ⟨s, (t • n).1, (t • n).2⟩ := FlatLieGroup.ext (by simp) (by simp) (by simp)
    have hpair : ((⟨s, (t • n).1, (t • n).2⟩ : FlatLieGroup k₀ l₀ m Λ).zPart,
        (⟨s, (t • n).1, (t • n).2⟩ : FlatLieGroup k₀ l₀ m Λ).uPart) = t • n := Prod.eta (t • n)
    rw [totalPoissonCocycle, sklyaninCocycle, adWedge2Group_mul_apply, adWedge2Group_expN_eq,
      integratedNormalizedCocycle, hmul, hpair]
    simp only [map_add, map_sub, map_smul, hsmul_ad, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow,
      smul_eq_mul, c₀, c₁, c₂]
    ring

/-- Coordinate extraction `Fin l₀ ⊕ (Fin m × Fin 2) → ℝ` on the nilradical
`N ≅ ℝ^{l₀} × (ℝ²)^m`. -/
def nilCoord (n : (Fin l₀ → ℝ) × (Fin m → ℝ × ℝ)) : Fin l₀ ⊕ (Fin m × Fin 2) → ℝ
  | Sum.inl j => n.1 j
  | Sum.inr (ℓ, ⟨0, _⟩) => (n.2 ℓ).1
  | Sum.inr (ℓ, ⟨1, _⟩) => (n.2 ℓ).2

/-- Basis vector of `z ⊕ u` corresponding to a nilradical coordinate index. -/
noncomputable def nilBasisVec (k₀ l₀ m : ℕ) (Λ : Matrix (Fin m) (Fin k₀) ℝ) :
    Fin l₀ ⊕ (Fin m × Fin 2) → FlatLieAlgebra k₀ l₀ m Λ
  | Sum.inl j => zVec k₀ l₀ m Λ j
  | Sum.inr (ℓ, ⟨0, _⟩) => dOdd k₀ l₀ m Λ ℓ
  | Sum.inr (ℓ, ⟨1, _⟩) => dEven k₀ l₀ m Λ ℓ

private lemma nToAlg_eq_sum_nilCoord (n : (Fin l₀ → ℝ) × (Fin m → ℝ × ℝ)) :
    nToAlg (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ) n =
      ∑ p : Fin l₀ ⊕ (Fin m × Fin 2), nilCoord n p • nilBasisVec k₀ l₀ m Λ p := by
  ext idx
  have hbasis : ∀ p : Fin l₀ ⊕ (Fin m × Fin 2),
      nilBasisVec k₀ l₀ m Λ p = flatLieBasis k₀ l₀ m Λ (Sum.inr p) := fun p ↦ by
    rcases p with j | ⟨ℓ, q⟩
    · rfl
    · match q with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  rw [flat_sum_apply]
  simp only [FlatLieAlgebra.smul_apply, hbasis, flatLieBasis_apply]
  rcases idx with i | j | ⟨ℓ, q⟩
  · simp [nToAlg_inl]
  · rw [nToAlg_z, Finset.sum_eq_single (Sum.inl j)]
    · simp [nilCoord]
    · intro p _ hp; simp [hp]
    · intro h; exact absurd (Finset.mem_univ _) h
  · match q with
    | ⟨0, _⟩ =>
        rw [show (⟨0, _⟩ : Fin 2) = 0 from rfl, nToAlg_dOdd,
          Finset.sum_eq_single (Sum.inr (ℓ, 0))]
        · simp [nilCoord]
        · intro p _ hp; simp [hp]
        · intro h; exact absurd (Finset.mem_univ _) h
    | ⟨1, _⟩ =>
        rw [show (⟨1, _⟩ : Fin 2) = 1 from rfl, nToAlg_dEven,
          Finset.sum_eq_single (Sum.inr (ℓ, 1))]
        · simp [nilCoord]
        · intro p _ hp; simp [hp]
        · intro h; exact absurd (Finset.mem_univ _) h

/-- **Corollary 7.3** (`cor:polynomial`, full nilradical coordinate form): for any fixed `s ∈ S`,
every bivector coefficient of `Π = Π_r + Π_R` on the fiber `exp(s) · N` is a multivariate
polynomial of total degree at most `2` in the exponential coordinates `nilCoord n` of `N`. -/
theorem cor_polynomial_coords (r : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ))
    (R : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ))
    (s : Fin k₀ → ℝ) (α β : Module.Dual ℝ (FlatLieAlgebra k₀ l₀ m Λ)) :
    ∃ (c₀ : ℝ) (L : Fin l₀ ⊕ (Fin m × Fin 2) → ℝ)
      (Q : (Fin l₀ ⊕ (Fin m × Fin 2)) → (Fin l₀ ⊕ (Fin m × Fin 2)) → ℝ),
      ∀ n : (Fin l₀ → ℝ) × (Fin m → ℝ × ℝ),
        pairWedge2 α β (totalPoissonCocycle r R (expS s * expN n)) =
          c₀ + ∑ p, L p * nilCoord n p +
            ∑ p, ∑ q, Q p q * nilCoord n p * nilCoord n q := by
  let e := nilBasisVec k₀ l₀ m Λ
  let c₀ : ℝ := pairWedge2 α β (adWedge2Group (expS s) r - r + R (sToAlg s))
  let L : Fin l₀ ⊕ (Fin m × Fin 2) → ℝ := fun p ↦
    pairWedge2 α β (adWedge2Group (expS s) (adWedge2 (R := ℝ) (e p) r + R (e p)))
  let Q : (Fin l₀ ⊕ (Fin m × Fin 2)) → (Fin l₀ ⊕ (Fin m × Fin 2)) → ℝ := fun p q ↦
    (1 / 2 : ℝ) * pairWedge2 α β
      (adWedge2Group (expS s)
        (adWedge2 (R := ℝ) (e p) (adWedge2 (R := ℝ) (e q) r) +
          adWedge2 (R := ℝ) (e p) (R (e q))))
  refine ⟨c₀, L, Q, fun n ↦ ?_⟩
  have hmul : expS (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ) s * expN n = ⟨s, n.1, n.2⟩ :=
    FlatLieGroup.ext (by simp) (by simp) (by simp)
  have hpair : ((⟨s, n.1, n.2⟩ : FlatLieGroup k₀ l₀ m Λ).zPart,
      (⟨s, n.1, n.2⟩ : FlatLieGroup k₀ l₀ m Λ).uPart) = n := Prod.eta n
  have hstep :
      pairWedge2 α β (totalPoissonCocycle r R (expS s * expN n)) =
        c₀ +
        pairWedge2 α β (adWedge2Group (expS s)
          (adCoboundary (R := ℝ) r (nToAlg n) + R (nToAlg n))) +
        (1 / 2 : ℝ) * pairWedge2 α β
          (adWedge2Group (expS s)
            (adCoboundary (R := ℝ)
              (adCoboundary (R := ℝ) r (nToAlg n) + R (nToAlg n)) (nToAlg n))) := by
    rw [totalPoissonCocycle, sklyaninCocycle, adWedge2Group_mul_apply, adWedge2Group_expN_eq,
      integratedNormalizedCocycle, hmul, hpair]
    simp only [adCoboundary_apply, map_add, map_sub, map_smul, smul_eq_mul, c₀]
    ring
  rw [hstep, nToAlg_eq_sum_nilCoord n]
  have hL :
      pairWedge2 α β (adWedge2Group (expS s)
        (adCoboundary (R := ℝ) r (∑ p, nilCoord n p • e p) + R (∑ p, nilCoord n p • e p))) =
      ∑ p, L p * nilCoord n p := by
    rw [map_sum, map_sum, ← Finset.sum_add_distrib, map_sum, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_smul, map_smul, adCoboundary_apply, ← smul_add, map_smul, map_smul, smul_eq_mul,
      mul_comm]
  have hQ :
      (1 / 2 : ℝ) * pairWedge2 α β
        (adWedge2Group (expS s)
          (adCoboundary (R := ℝ)
            (adCoboundary (R := ℝ) r (∑ q, nilCoord n q • e q) + R (∑ q, nilCoord n q • e q))
            (∑ p, nilCoord n p • e p))) =
      ∑ p, ∑ q, Q p q * nilCoord n p * nilCoord n q := by
    rw [map_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_smul, map_smul, map_smul, adCoboundary_apply, smul_eq_mul,
      map_sum, map_sum, ← Finset.sum_add_distrib, map_sum, map_sum, map_sum,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_smul, map_smul, adCoboundary_apply, ← smul_add, map_smul, map_smul, map_smul,
      smul_eq_mul, map_add]
    dsimp only [Q, e]; ring
  rw [hL, hQ]

end PolynomialNature

/-! ### 4. Example 7.4 (`E(2)`) and Sign-Typo Counterexample -/

section ExampleE2

/-- Characteristic matrix `Λ = [[1]]` of the 3D Euclidean Lie algebra `e(2)`. -/
@[expose] def e2Λ : Matrix (Fin 1) (Fin 1) ℝ := !![(1 : ℝ)]

/-- Normalized cocycle `R(x) = s ∧ x` on `e(2)` from Example 7.4 (`ex:E2`), satisfying
`R(s) = 0`, `R(d₁) = s ∧ d₁`, and `R(d₂) = s ∧ d₂`. -/
noncomputable def e2Cocycle :
    FlatLieAlgebra 1 0 1 e2Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra 1 0 1 e2Λ) where
  toFun x := wedge2 (R := ℝ) (sVec 1 0 1 e2Λ 0) x
  map_add' x y := wedge2_add_right _ x y
  map_smul' c x := wedge2_smul_right c _ x

@[simp] theorem e2Cocycle_apply (x : FlatLieAlgebra 1 0 1 e2Λ) :
    e2Cocycle x = wedge2 (R := ℝ) (sVec 1 0 1 e2Λ 0) x := by rfl

theorem e2Cocycle_s : e2Cocycle (sVec 1 0 1 e2Λ 0) = 0 := by simp

private lemma e2_expand (x : FlatLieAlgebra 1 0 1 e2Λ) :
    x = x (Sum.inl 0) • sVec 1 0 1 e2Λ 0 +
        x (Sum.inr (Sum.inr (0, 0))) • dOdd 1 0 1 e2Λ 0 +
        x (Sum.inr (Sum.inr (0, 1))) • dEven 1 0 1 e2Λ 0 := by
  ext idx
  rw [flat_add_apply, flat_add_apply, FlatLieAlgebra.smul_apply, FlatLieAlgebra.smul_apply,
    FlatLieAlgebra.smul_apply]
  rcases idx with i | j | ⟨ℓ, p⟩
  · fin_cases i; simp
  · exact Fin.elim0 j
  · fin_cases ℓ; match p with
    | ⟨0, _⟩ => change x (Sum.inr (Sum.inr (0, 0))) = _ + _ + _; simp
    | ⟨1, _⟩ => change x (Sum.inr (Sum.inr (0, 1))) = _ + _ + _; simp

/-- `e2Cocycle` is a plane-normalized `1`-cocycle (`IsPlaneNormalizedCocycle e2Cocycle`). -/
theorem e2Cocycle_isNormalized : IsPlaneNormalizedCocycle e2Cocycle := by
  refine ⟨(isLieOneCocycleWedge2_def e2Cocycle).mpr fun x y ↦ ?_, fun a ha ↦ ?_, fun ℓ v hv ↦
    Submodule.subset_span ⟨sVec 1 0 1 e2Λ 0, sVec_mem_aSubspace 0, v, hv, rfl⟩⟩
  · have hbr_s : ∀ z : FlatLieAlgebra 1 0 1 e2Λ, ⁅sVec 1 0 1 e2Λ 0, z⁆ =
        z (Sum.inr (Sum.inr (0, 0))) • dEven 1 0 1 e2Λ 0 -
        z (Sum.inr (Sum.inr (0, 1))) • dOdd 1 0 1 e2Λ 0 := fun z ↦ by
      conv_lhs => rw [e2_expand z]
      have h1 : e2Λ 0 0 = 1 := by simp [e2Λ]
      simp only [lie_add, lie_smul, bracket_sVec_sVec, bracket_sVec_dOdd, bracket_sVec_dEven,
        h1, smul_zero, zero_add, one_smul, neg_smul, smul_neg, sub_eq_add_neg]
    have hbr_xy : ⁅x, y⁆ =
        x (Sum.inl 0) • ⁅sVec 1 0 1 e2Λ 0, y⁆ - y (Sum.inl 0) • ⁅sVec 1 0 1 e2Λ 0, x⁆ := by
      ext idx
      have h1 : e2Λ 0 0 = 1 := by simp [e2Λ]
      rw [flatLieAlgebra_bracket, sub_eq_add_neg, flat_add_apply, FlatLieAlgebra.neg_apply,
        FlatLieAlgebra.smul_apply, FlatLieAlgebra.smul_apply, hbr_s, hbr_s, sub_eq_add_neg,
        sub_eq_add_neg, flat_add_apply, flat_add_apply, FlatLieAlgebra.neg_apply,
        FlatLieAlgebra.neg_apply, FlatLieAlgebra.smul_apply, FlatLieAlgebra.smul_apply,
        FlatLieAlgebra.smul_apply, FlatLieAlgebra.smul_apply]
      rcases idx with i | j | ⟨ℓ, p⟩
      · fin_cases i; simp
      · exact Fin.elim0 j
      · fin_cases ℓ; match p with
        | ⟨0, _⟩ =>
            rw [show (⟨0, _⟩ : Fin 2) = 0 from rfl]
            simp [h1]; ring
        | ⟨1, _⟩ =>
            rw [show (⟨1, _⟩ : Fin 2) = 1 from rfl]
            simp [h1]; ring
    have hcancel :
        wedge2 (R := ℝ) ⁅x, sVec 1 0 1 e2Λ 0⁆ y - wedge2 (R := ℝ) ⁅y, sVec 1 0 1 e2Λ 0⁆ x =
          -wedge2 (R := ℝ) (sVec 1 0 1 e2Λ 0) ⁅x, y⁆ := by
      rw [← lie_skew x (sVec 1 0 1 e2Λ 0), ← lie_skew y (sVec 1 0 1 e2Λ 0),
        hbr_s x, hbr_s y, hbr_xy, hbr_s x, hbr_s y]
      conv_lhs => arg 1; arg 2; rw [e2_expand y]
      conv_lhs => arg 2; arg 2; rw [e2_expand x]
      simp only [wedge2_neg_left, sub_eq_add_neg, wedge2_add_left, wedge2_add_right,
        wedge2_smul_left, wedge2_smul_right, wedge2_neg_right, wedge2_self, smul_zero,
        add_zero, zero_add, neg_zero]
      rw [wedge2_swap (R := ℝ) (dEven 1 0 1 e2Λ 0) (sVec 1 0 1 e2Λ 0),
        wedge2_swap (R := ℝ) (dOdd 1 0 1 e2Λ 0) (sVec 1 0 1 e2Λ 0),
        wedge2_swap (R := ℝ) (dEven 1 0 1 e2Λ 0) (dOdd 1 0 1 e2Λ 0)]
      module
    simp only [e2Cocycle_apply, adWedge2_wedge2]
    have hbr_eq :
        wedge2 (R := ℝ) (sVec 1 0 1 e2Λ 0) ⁅x, y⁆ - wedge2 (R := ℝ) (sVec 1 0 1 e2Λ 0) ⁅y, x⁆ =
          (2 : ℝ) • wedge2 (R := ℝ) (sVec 1 0 1 e2Λ 0) ⁅x, y⁆ := by
      rw [← lie_skew y x, wedge2_neg_right, sub_neg_eq_add, two_smul]
    calc wedge2 (R := ℝ) (sVec 1 0 1 e2Λ 0) ⁅x, y⁆
        = -wedge2 (R := ℝ) (sVec 1 0 1 e2Λ 0) ⁅x, y⁆ +
            (2 : ℝ) • wedge2 (R := ℝ) (sVec 1 0 1 e2Λ 0) ⁅x, y⁆ := by module
      _ = (wedge2 (R := ℝ) ⁅x, sVec 1 0 1 e2Λ 0⁆ y - wedge2 (R := ℝ) ⁅y, sVec 1 0 1 e2Λ 0⁆ x) +
            (wedge2 (R := ℝ) (sVec 1 0 1 e2Λ 0) ⁅x, y⁆ -
             wedge2 (R := ℝ) (sVec 1 0 1 e2Λ 0) ⁅y, x⁆) := by rw [hcancel, hbr_eq]
      _ = _ := by abel
  · rw [mem_aSubspace_iff, Submodule.mem_sup] at ha
    rcases ha with ⟨s, hs, z, hz, rfl⟩
    have hz0 : z = 0 := Submodule.span_induction (by rintro _ ⟨j, _⟩; exact Fin.elim0 j) rfl
      (fun _ _ _ _ ha hb ↦ by rw [ha, hb, add_zero]) (fun _ _ _ ha ↦ by rw [ha, smul_zero]) hz
    have hRs0 : e2Cocycle s = 0 := Submodule.span_induction
      (by rintro _ ⟨i, rfl⟩; fin_cases i; simp) (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun _ _ _ ha ↦ by rw [map_smul, ha, smul_zero]) hs
    rw [hz0, add_zero, hRs0]; exact Submodule.zero_mem _

/-- `e2Cocycle` defines a genuine Lie bialgebra structure on `e(2)`. -/
theorem e2Cocycle_isLieBialgebra : IsLieBialgebra e2Cocycle := by
  refine (isLieBialgebra_iff e2Cocycle).mpr
    ⟨e2Cocycle_isNormalized.1, (isDualLieBracket_iff e2Cocycle).mpr fun α β γ ↦ ?_⟩
  ext x
  simp only [LinearMap.add_apply, LinearMap.zero_apply, dualBracketOfCocycle_apply, e2Cocycle_apply,
    pairWedge2_wedge2]
  ring

/-- **Example 7.4** (`ex:E2`, corrected formula): for `u = u₁ d₁ + u₂ d₂ ∈ u ≅ ℝ²`, the integrated
group `1`-cocycle on `N = ℝ²` equals `s ∧ u + (1/2)(u₁² + u₂²) d₁ ∧ d₂`. -/
theorem ex_E2_explicit_integration (u₁ u₂ : ℝ) :
    let s := sVec 1 0 1 e2Λ 0
    let d₁ := dOdd 1 0 1 e2Λ 0
    let d₂ := dEven 1 0 1 e2Λ 0
    let u := u₁ • d₁ + u₂ • d₂
    integratedNormalizedCocycle e2Cocycle (expN (0, fun _ ↦ (u₁, u₂))) =
      wedge2 (R := ℝ) s u + ((1 / 2 : ℝ) * (u₁ ^ 2 + u₂ ^ 2)) • wedge2 (R := ℝ) d₁ d₂ := by
  intro s d₁ d₂ u
  have hn : nToAlg (k₀ := 1) (l₀ := 0) (m := 1) (Λ := e2Λ) (0, fun _ ↦ (u₁, u₂)) = u := by
    ext idx
    dsimp only [u]
    rw [flat_add_apply, FlatLieAlgebra.smul_apply, FlatLieAlgebra.smul_apply]
    rcases idx with i | j | ⟨ℓ, p⟩
    · fin_cases i; simp [d₁, d₂]
    · exact Fin.elim0 j
    · fin_cases ℓ
      match p with
      | ⟨0, _⟩ =>
          rw [show (⟨0, _⟩ : Fin 2) = 0 from rfl]; simp [d₁, d₂]
      | ⟨1, _⟩ =>
          rw [show (⟨1, _⟩ : Fin 2) = 1 from rfl]; simp [d₁, d₂]
  have hbr_su : ⁅s, u⁆ = u₁ • d₂ - u₂ • d₁ := by
    have h1 : e2Λ 0 0 = 1 := by simp [e2Λ]
    simp only [u, s, d₁, d₂, lie_add, lie_smul, bracket_sVec_dOdd, bracket_sVec_dEven, h1,
      one_smul, neg_smul, smul_neg, sub_eq_add_neg]
  have hbr_us : ⁅u, s⁆ = u₂ • d₁ - u₁ • d₂ := by
    rw [← lie_skew, hbr_su, neg_sub]
  rw [integratedNormalizedCocycle_expN, hn, e2Cocycle_apply, adWedge2_wedge2, hbr_us, lie_self,
    wedge2_zero_right, add_zero]
  congr 1
  simp only [u, sub_eq_add_neg, wedge2_add_left, wedge2_add_right, wedge2_smul_left,
    wedge2_smul_right, wedge2_neg_left, wedge2_self, smul_zero, zero_add]
  rw [wedge2_swap (R := ℝ) d₂ d₁]
  module

/-- Case-1 counterexample to the sign typo at `manuscript.tex:855` (`ex:E2`): at `(u₁, u₂) = (1, 0)`
(`u = d₁`), the true group `1`-cocycle `Π_R(exp d₁) = s ∧ d₁ + (1/2) d₁ ∧ d₂` differs from the
printed `-1/2` formula `s ∧ d₁ - (1/2) d₁ ∧ d₂`. -/
theorem ex_E2_sign_typo_counterexample :
    let s := sVec 1 0 1 e2Λ 0
    let d₁ := dOdd 1 0 1 e2Λ 0
    let d₂ := dEven 1 0 1 e2Λ 0
    integratedNormalizedCocycle e2Cocycle (expN (0, fun _ ↦ (1, 0))) ≠
      wedge2 (R := ℝ) s d₁ - (1 / 2 : ℝ) • wedge2 (R := ℝ) d₁ d₂ := by
  intro s d₁ d₂ heq
  have hpair := congrArg (pairWedge2 (dOddDual 1 0 1 e2Λ 0) (dEvenDual 1 0 1 e2Λ 0))
    ((ex_E2_explicit_integration 1 0).symm.trans heq)
  simp [s, d₁, d₂] at hpair
  norm_num at hpair

end ExampleE2

end Papers.arxiv_2310_12966
