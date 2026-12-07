/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.LinearAlgebra.Eigenspace.Comp

/-!
# Generalized Eigenspaces of Reversed Composites, Affine Shifts, and Inverse Endomorphisms

This module develops Flanders's generalized-eigenspace isomorphism for reversed rectangular
composites `g ∘ₗ f` and `f ∘ₗ g` at every unit scalar `μ`, the zero-eigenvalue index-shift
relations and necessity witnesses for `IsUnit μ`, and generalized-eigenspace and
generalized-eigenrange invariance under affine scalar rescalings `a • f + b • 1` (`IsUnit a`) and
inversion in `(Module.End R M)ˣ`:

1. **Truncated resolvent intertwiner**: for `R`-linear maps `f : M →ₗ[R] N` and `g : N →ₗ[R] M`, a
   unit `μ : R`, and `k : ℕ`, `PaperLib.Module.End.compResolventMap f g hμ k` is the finite Neumann
   series `∑ j ∈ Finset.range k, ((↑hμ.unit⁻¹ : R) ^ (j + 1)) • (g ∘ₗ ((μ • 1 - f ∘ₗ g) ^ j))`,
   satisfying exact telescoping identities against `f` on both sides.
2. **Flanders's generalized-eigenspace isomorphism**: at any unit `μ`, `f` and
   `compResolventMap f g hμ k` restrict to mutually inverse `R`-linear equivalences
   `PaperLib.Module.End.genEigenspaceCompNatEquiv` for finite exponents `k : ℕ` (recovering
   `Module.End.eigenspaceCompEquiv` at `k = 1`), extending to
   `PaperLib.Module.End.genEigenspaceCompEquiv` for all `k : ℕ∞` and
   `PaperLib.Module.End.maxGenEigenspaceCompEquiv` at `k = ⊤`. Consequently, uniform generalized
   eigenvalues, cardinal module ranks, `finrank`, chain equalities, and Noetherian stabilization
   indices `maxUnifEigenspaceIndex` coincide for `g ∘ₗ f` and `f ∘ₗ g`.
3. **Zero-eigenvalue shift relations and `[Nontrivial R]` witnesses**: at `μ = 0`, `g` maps
   `genEigenspace (f ∘ₗ g) 0 k` into `genEigenspace (g ∘ₗ f) 0 (k + 1)` and the preimage under
   `f` of `genEigenspace (f ∘ₗ g) 0 k` lies in `genEigenspace (g ∘ₗ f) 0 (k + 1)`. Over any
   nontrivial commutative ring `R`, `f = LinearMap.inl R R R` and `g = LinearMap.fst R R R`
   witness non-isomorphic `0`-eigenspaces alongside nontrivial `1`-eigenspaces.
4. **Affine rescalings and inverse endomorphisms**: over an arbitrary commutative ring `R`,
   `genEigenspace`, `eigenspace`, `maxGenEigenspace`, `genEigenrange`, and `HasUnifEigenvalue` are
   invariant under `f ↦ a • f + b • 1`, `μ ↦ a * μ + b` for `IsUnit a`, and under `u ↦ u⁻¹`,
   `μ ↦ μ⁻¹` for `u : (Module.End R M)ˣ` and `μ : Rˣ` (as well as `e : M ≃ₗ[R] M`).

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Module.End.compResolventMap`: truncated Neumann-series intertwiner for reversed
  composites at a unit scalar `μ`.
* `PaperLib.Module.End.genEigenspaceCompNatEquiv`, `PaperLib.Module.End.genEigenspaceCompEquiv`,
  `PaperLib.Module.End.maxGenEigenspaceCompEquiv`: `R`-linear equivalences between generalized
  eigenspaces of `g ∘ₗ f` and `f ∘ₗ g` at `IsUnit μ` for `k : ℕ`, `k : ℕ∞`, and `k = ⊤`.

## Main results

* `PaperLib.Module.End.compResolventMap_comp_self_apply`,
  `PaperLib.Module.End.comp_compResolventMap_apply`,
  `PaperLib.Module.End.mapsTo_compResolventMap_genEigenspace`: telescoping identities and
  invariant-subspace mapping for `compResolventMap`.
* `PaperLib.Module.End.hasUnifEigenvalue_comp_comm_iff`,
  `PaperLib.Module.End.lift_rank_genEigenspace_comp_comm`,
  `PaperLib.Module.End.rank_genEigenspace_comp_comm`,
  `PaperLib.Module.End.finrank_genEigenspace_comp_comm`,
  `PaperLib.Module.End.genEigenspace_comp_eq_iff`,
  `PaperLib.Module.End.maxUnifEigenspaceIndex_comp_comm`: spectral, rank, chain-equality, and
  Noetherian stabilization-index invariance between `g ∘ₗ f` and `f ∘ₗ g`.
* `PaperLib.Module.End.mapsTo_genEigenspace_zero_succ_of_comp`,
  `PaperLib.Module.End.comap_genEigenspace_zero_le_succ`,
  `PaperLib.Module.End.not_nonempty_eigenspace_comp_inl_fst_zero_equiv`,
  `PaperLib.Module.End.nontrivial_eigenspace_comp_inl_fst_one`: zero-eigenvalue index shift and
  `[Nontrivial R]` negative and positive witnesses.
* `PaperLib.Module.End.genEigenspace_smul_add_smul_one`,
  `PaperLib.Module.End.genEigenrange_smul_add_smul_one`,
  `PaperLib.Module.End.genEigenspace_units_inv`, `PaperLib.Module.End.genEigenrange_units_inv`,
  `PaperLib.Module.End.genEigenspace_symm`: affine rescaling and inversion invariance for
  generalized eigenspaces and generalized eigenranges.

## References

* [H. Flanders, *Elementary divisors of AB and BA*][flanders_1951], Proc. Amer. Math. Soc. **2**
  (1951), 871–874, doi:10.1090/s0002-9939-1951-0044493-x.
* [R. A. Horn and C. R. Johnson, *Matrix Analysis*][horn_johnson_2013], 2nd ed., Cambridge
  University Press, 2013, doi:10.1017/cbo9781139020411.
* [S. Lang, *Algebra*][lang_2002], 3rd ed., Graduate Texts in Mathematics **211**, Springer, New
  York, 2002, doi:10.1007/978-1-4613-0041-0.

## Tags

eigenspace, generalized eigenspace, eigenrange, Flanders theorem, resolvent, affine rescaling
-/

public section

universe u v w

namespace PaperLib.Module.End

open _root_.Module (End)
open _root_.Module.End

section Helpers

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

private lemma ker_smul_of_isUnit {F : M →ₗ[R] N} {a : R} (ha : IsUnit a) :
    LinearMap.ker (a • F) = LinearMap.ker F := by
  ext x
  simp [ha.smul_eq_zero]

private lemma range_smul_of_isUnit {F : M →ₗ[R] N} {a : R} (ha : IsUnit a) :
    LinearMap.range (a • F) = LinearMap.range F := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact ⟨a • x, by simp⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨(↑ha.unit⁻¹ : R) • x, by simp [smul_smul]⟩

private lemma mem_genEigenspace_nat_iff_sub_pow_eq_zero {f : End R M} {μ : R} {k : ℕ} {x : M} :
    x ∈ f.genEigenspace μ k ↔ ((μ • (1 : End R M) - f) ^ k) x = 0 := by
  have hneg : μ • (1 : End R M) - f = (-1 : R) • (f - μ • 1) := by
    rw [neg_one_smul, neg_sub]
  have hu : IsUnit ((-1 : R) ^ k) := (isUnit_one.neg).pow k
  rw [mem_genEigenspace_nat, ← LinearMap.mem_ker, hneg, smul_pow, ker_smul_of_isUnit hu]

private lemma comp_pow_sub_comp (f : M →ₗ[R] N) (g : N →ₗ[R] M) (μ : R) (j : ℕ) :
    f ∘ₗ ((μ • (1 : End R M) - g ∘ₗ f) ^ j) =
      ((μ • (1 : End R N) - f ∘ₗ g) ^ j) ∘ₗ f := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hstep : f ∘ₗ (μ • (1 : End R M) - g ∘ₗ f) = (μ • (1 : End R N) - f ∘ₗ g) ∘ₗ f := by
      ext x
      simp
    rw [pow_succ, mul_eq_comp, ← LinearMap.comp_assoc, ih, LinearMap.comp_assoc, hstep,
      ← LinearMap.comp_assoc, ← mul_eq_comp, ← pow_succ]

end Helpers

/-! ### Truncated resolvent intertwiner and Flanders's generalized-eigenspace isomorphism -/

section FlandersComp

variable {R : Type u} {M : Type v} {N : Type w} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- The order-`k` truncated resolvent intertwiner `N →ₗ[R] M` associated to `R`-linear maps
`f : M →ₗ[R] N` and `g : N →ₗ[R] M` at a unit scalar `μ : R`:
`∑ j ∈ Finset.range k, ((↑hμ.unit⁻¹ : R) ^ (j + 1)) • (g ∘ₗ ((μ • 1 - f ∘ₗ g) ^ j))`. -/
noncomputable def compResolventMap (f : M →ₗ[R] N) (g : N →ₗ[R] M) {μ : R} (hμ : IsUnit μ)
    (k : ℕ) : N →ₗ[R] M :=
  ∑ j ∈ Finset.range k,
    ((↑hμ.unit⁻¹ : R) ^ (j + 1)) • (g ∘ₗ ((μ • (1 : End R N) - f ∘ₗ g) ^ j))

/-- Explicit sum formula for `PaperLib.Module.End.compResolventMap`. -/
theorem compResolventMap_def (f : M →ₗ[R] N) (g : N →ₗ[R] M) {μ : R} (hμ : IsUnit μ) (k : ℕ) :
    compResolventMap f g hμ k =
      ∑ j ∈ Finset.range k,
        ((↑hμ.unit⁻¹ : R) ^ (j + 1)) • (g ∘ₗ ((μ • (1 : End R N) - f ∘ₗ g) ^ j)) := by
  rfl

/-- Pointwise evaluation of `PaperLib.Module.End.compResolventMap`. -/
@[simp, grind =]
theorem compResolventMap_apply (f : M →ₗ[R] N) (g : N →ₗ[R] M) {μ : R} (hμ : IsUnit μ) (k : ℕ)
    (y : N) :
    compResolventMap f g hμ k y =
      ∑ j ∈ Finset.range k,
        ((↑hμ.unit⁻¹ : R) ^ (j + 1)) • g (((μ • (1 : End R N) - f ∘ₗ g) ^ j) y) := by
  simp [compResolventMap_def]

/-- At exponent `0`, `PaperLib.Module.End.compResolventMap` is the zero linear map. -/
@[simp, grind =]
theorem compResolventMap_zero (f : M →ₗ[R] N) (g : N →ₗ[R] M) {μ : R} (hμ : IsUnit μ) :
    compResolventMap f g hμ 0 = 0 := by
  simp [compResolventMap_def]

/-- At exponent `1`, `PaperLib.Module.End.compResolventMap` reduces to `μ⁻¹ • g`. -/
@[simp, grind =]
theorem compResolventMap_one (f : M →ₗ[R] N) (g : N →ₗ[R] M) {μ : R} (hμ : IsUnit μ) :
    compResolventMap f g hμ 1 = (↑hμ.unit⁻¹ : R) • g := by
  ext y
  simp [compResolventMap_def]

/-- One-step recurrence for `PaperLib.Module.End.compResolventMap` at `k + 1`. -/
theorem compResolventMap_succ (f : M →ₗ[R] N) (g : N →ₗ[R] M) {μ : R} (hμ : IsUnit μ) (k : ℕ) :
    compResolventMap f g hμ (k + 1) =
      compResolventMap f g hμ k +
        ((↑hμ.unit⁻¹ : R) ^ (k + 1)) • (g ∘ₗ ((μ • (1 : End R N) - f ∘ₗ g) ^ k)) := by
  rw [compResolventMap_def, Finset.sum_range_succ, ← compResolventMap_def]

/-- Telescoping identity for `compResolventMap f g hμ k (f x)` on arbitrary `x : M`. -/
theorem compResolventMap_comp_self_apply (f : M →ₗ[R] N) (g : N →ₗ[R] M) {μ : R} (hμ : IsUnit μ)
    (k : ℕ) (x : M) :
    compResolventMap f g hμ k (f x) =
      x - ((↑hμ.unit⁻¹ : R) ^ k) • (((μ • (1 : End R M) - g ∘ₗ f) ^ k) x) := by
  let u : R := ↑hμ.unit⁻¹
  have hu : u * μ = 1 := hμ.val_inv_mul
  let φ : ℕ → M := fun j ↦ (u ^ j) • (((μ • (1 : End R M) - g ∘ₗ f) ^ j) x)
  have hterm : ∀ j : ℕ,
      (u ^ (j + 1)) • g (((μ • (1 : End R N) - f ∘ₗ g) ^ j) (f x)) = φ j - φ (j + 1) := by
    intro j
    have hcomm := LinearMap.congr_fun (comp_pow_sub_comp f g μ j).symm x
    simp only [LinearMap.comp_apply] at hcomm
    rw [hcomm]
    set z : M := ((μ • (1 : End R M) - g ∘ₗ f) ^ j) x
    have hgf : g (f z) = μ • z - (μ • (1 : End R M) - g ∘ₗ f) z := by
      simp [sub_sub_cancel]
    have hpow : (μ • (1 : End R M) - g ∘ₗ f) z = ((μ • (1 : End R M) - g ∘ₗ f) ^ (j + 1)) x := by
      rw [pow_succ', mul_apply_eq_comp]
    rw [hgf, smul_sub, pow_succ, mul_smul (u ^ j) u, smul_smul u μ, hu, one_smul, ← pow_succ, hpow]
  calc
    compResolventMap f g hμ k (f x)
      = ∑ j ∈ Finset.range k, (φ j - φ (j + 1)) := by
          rw [compResolventMap_apply]
          exact Finset.sum_congr rfl fun j _ ↦ hterm j
    _ = φ 0 - φ k := Finset.sum_range_sub' φ k
    _ = x - (u ^ k) • (((μ • (1 : End R M) - g ∘ₗ f) ^ k) x) := by simp [φ]

/-- Telescoping identity for `f (compResolventMap f g hμ k y)` on arbitrary `y : N`. -/
theorem comp_compResolventMap_apply (f : M →ₗ[R] N) (g : N →ₗ[R] M) {μ : R} (hμ : IsUnit μ)
    (k : ℕ) (y : N) :
    f (compResolventMap f g hμ k y) =
      y - ((↑hμ.unit⁻¹ : R) ^ k) • (((μ • (1 : End R N) - f ∘ₗ g) ^ k) y) := by
  let u : R := ↑hμ.unit⁻¹
  have hu : u * μ = 1 := hμ.val_inv_mul
  let ψ : ℕ → N := fun j ↦ (u ^ j) • (((μ • (1 : End R N) - f ∘ₗ g) ^ j) y)
  have hterm : ∀ j : ℕ,
      f ((u ^ (j + 1)) • g (((μ • (1 : End R N) - f ∘ₗ g) ^ j) y)) = ψ j - ψ (j + 1) := by
    intro j
    rw [map_smul]
    set w : N := ((μ • (1 : End R N) - f ∘ₗ g) ^ j) y
    have hfg : f (g w) = μ • w - (μ • (1 : End R N) - f ∘ₗ g) w := by
      simp [sub_sub_cancel]
    have hpow : (μ • (1 : End R N) - f ∘ₗ g) w = ((μ • (1 : End R N) - f ∘ₗ g) ^ (j + 1)) y := by
      rw [pow_succ', mul_apply_eq_comp]
    rw [hfg, smul_sub, pow_succ, mul_smul (u ^ j) u, smul_smul u μ, hu, one_smul, ← pow_succ, hpow]
  calc
    f (compResolventMap f g hμ k y)
      = ∑ j ∈ Finset.range k, (ψ j - ψ (j + 1)) := by
          rw [compResolventMap_apply, map_sum]
          exact Finset.sum_congr rfl fun j _ ↦ hterm j
    _ = ψ 0 - ψ k := Finset.sum_range_sub' ψ k
    _ = y - (u ^ k) • (((μ • (1 : End R N) - f ∘ₗ g) ^ k) y) := by simp [ψ]

/-- For every `k : ℕ` and unit `μ`, `compResolventMap f g hμ k` maps `genEigenspace (f ∘ₗ g) μ k`
into `genEigenspace (g ∘ₗ f) μ k`. -/
theorem mapsTo_compResolventMap_genEigenspace (f : M →ₗ[R] N) (g : N →ₗ[R] M) {μ : R}
    (hμ : IsUnit μ) (k : ℕ) :
    Set.MapsTo (compResolventMap f g hμ k)
      (genEigenspace (f ∘ₗ g) μ k) (genEigenspace (g ∘ₗ f) μ k) := by
  intro y hy
  rw [SetLike.mem_coe, compResolventMap_apply]
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
  have hcomm : Commute (f ∘ₗ g) ((μ • (1 : End R N) - f ∘ₗ g) ^ j) := by
    have hsub : Commute (f ∘ₗ g) (μ • (1 : End R N) - f ∘ₗ g) := by
      rw [← Algebra.algebraMap_eq_smul_one]
      exact (Algebra.commute_algebraMap_right μ (f ∘ₗ g)).sub_right (Commute.refl (f ∘ₗ g))
    exact hsub.pow_right j
  exact mapsTo_genEigenspace_of_comp g (LinearMap.comp_assoc g f g) μ k
    (mapsTo_genEigenspace_of_comm hcomm μ k hy)

/-- On `genEigenspace (g ∘ₗ f) μ k`, `compResolventMap f g hμ k` is a left inverse to `f`. -/
theorem compResolventMap_apply_comp_of_mem_genEigenspace (f : M →ₗ[R] N) (g : N →ₗ[R] M) {μ : R}
    (hμ : IsUnit μ) {k : ℕ} {x : M} (hx : x ∈ genEigenspace (g ∘ₗ f) μ k) :
    compResolventMap f g hμ k (f x) = x := by
  rw [compResolventMap_comp_self_apply, mem_genEigenspace_nat_iff_sub_pow_eq_zero.mp hx,
    smul_zero, sub_zero]

/-- On `genEigenspace (f ∘ₗ g) μ k`, `compResolventMap f g hμ k` is a right inverse to `f`. -/
theorem apply_compResolventMap_of_mem_genEigenspace (f : M →ₗ[R] N) (g : N →ₗ[R] M) {μ : R}
    (hμ : IsUnit μ) {k : ℕ} {y : N} (hy : y ∈ genEigenspace (f ∘ₗ g) μ k) :
    f (compResolventMap f g hμ k y) = y := by
  rw [comp_compResolventMap_apply, mem_genEigenspace_nat_iff_sub_pow_eq_zero.mp hy,
    smul_zero, sub_zero]

/-- Flanders's explicit finite-order isomorphism: for a unit `μ` and `k : ℕ`, `f` and
`compResolventMap f g hμ k` restrict to mutually inverse `R`-linear equivalences between
`genEigenspace (g ∘ₗ f) μ k` and `genEigenspace (f ∘ₗ g) μ k`. -/
noncomputable def genEigenspaceCompNatEquiv (f : M →ₗ[R] N) (g : N →ₗ[R] M) {μ : R}
    (hμ : IsUnit μ) (k : ℕ) :
    genEigenspace (g ∘ₗ f) μ k ≃ₗ[R] genEigenspace (f ∘ₗ g) μ k :=
  LinearEquiv.ofLinearMap
    (f.restrict fun _ hx ↦ mapsTo_genEigenspace_of_comp f (LinearMap.comp_assoc f g f) μ k hx)
    ((compResolventMap f g hμ k).restrict fun _ hy ↦
      mapsTo_compResolventMap_genEigenspace f g hμ k hy)
    (by
      ext ⟨y, hy⟩
      exact apply_compResolventMap_of_mem_genEigenspace f g hμ hy)
    (by
      ext ⟨x, hx⟩
      exact compResolventMap_apply_comp_of_mem_genEigenspace f g hμ hx)

/-- Forward evaluation of `PaperLib.Module.End.genEigenspaceCompNatEquiv` applies `f`. -/
@[simp, grind =]
theorem coe_genEigenspaceCompNatEquiv_apply (f : M →ₗ[R] N) (g : N →ₗ[R] M) {μ : R}
    (hμ : IsUnit μ) (k : ℕ) (x : genEigenspace (g ∘ₗ f) μ k) :
    (genEigenspaceCompNatEquiv f g hμ k x : N) = f x := by
  rfl

/-- Inverse evaluation of `PaperLib.Module.End.genEigenspaceCompNatEquiv` applies
`compResolventMap`. -/
@[simp, grind =]
theorem coe_genEigenspaceCompNatEquiv_symm_apply (f : M →ₗ[R] N) (g : N →ₗ[R] M) {μ : R}
    (hμ : IsUnit μ) (k : ℕ) (y : genEigenspace (f ∘ₗ g) μ k) :
    ((genEigenspaceCompNatEquiv f g hμ k).symm y : M) = compResolventMap f g hμ k y := by
  rfl

/-- At `k = 1`, `genEigenspaceCompNatEquiv` coincides with `Module.End.eigenspaceCompEquiv`. -/
theorem genEigenspaceCompNatEquiv_one (f : M →ₗ[R] N) (g : N →ₗ[R] M) {μ : R} (hμ : IsUnit μ) :
    genEigenspaceCompNatEquiv f g hμ 1 = eigenspaceCompEquiv f g hμ := by
  ext x
  rw [coe_genEigenspaceCompNatEquiv_apply]
  exact (coe_eigenspaceCompEquiv_apply f g hμ x).symm

/-- For every `k : ℕ∞` and unit `μ`, `f` maps `genEigenspace (g ∘ₗ f) μ k` surjectively onto
`genEigenspace (f ∘ₗ g) μ k`. -/
theorem map_genEigenspace_comp_eq (f : M →ₗ[R] N) (g : N →ₗ[R] M) {μ : R} (hμ : IsUnit μ)
    (k : ℕ∞) :
    (genEigenspace (g ∘ₗ f) μ k).map f = genEigenspace (f ∘ₗ g) μ k := by
  refine le_antisymm (map_genEigenspace_le f (LinearMap.comp_assoc f g f) μ k) fun y hy ↦ ?_
  obtain ⟨m, hm, hmy⟩ := mem_genEigenspace.mp hy
  have hy' : y ∈ genEigenspace (f ∘ₗ g) μ m := mem_genEigenspace_nat.mpr hmy
  refine ⟨compResolventMap f g hμ m y, ?_, apply_compResolventMap_of_mem_genEigenspace f g hμ hy'⟩
  exact (genEigenspace (g ∘ₗ f) μ).monotone hm
    (mapsTo_compResolventMap_genEigenspace f g hμ m hy')

/-- Flanders's generalized-eigenspace isomorphism at arbitrary order `k : ℕ∞`: for a unit `μ`,
restricting `f` defines an `R`-linear equivalence
`genEigenspace (g ∘ₗ f) μ k ≃ₗ[R] genEigenspace (f ∘ₗ g) μ k`. -/
noncomputable def genEigenspaceCompEquiv (f : M →ₗ[R] N) (g : N →ₗ[R] M) {μ : R} (hμ : IsUnit μ)
    (k : ℕ∞) :
    genEigenspace (g ∘ₗ f) μ k ≃ₗ[R] genEigenspace (f ∘ₗ g) μ k :=
  LinearEquiv.ofBijective
    (f.restrict fun _ hx ↦ mapsTo_genEigenspace_of_comp f (LinearMap.comp_assoc f g f) μ k hx)
    ⟨by
      rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ h
      have hsub : x₁ - x₂ ∈ genEigenspace (g ∘ₗ f) μ k := Submodule.sub_mem _ hx₁ hx₂
      obtain ⟨m, -, hm⟩ := mem_genEigenspace.mp hsub
      have hfx : f (x₁ - x₂) = 0 := by
        simpa [sub_eq_zero] using congrArg Subtype.val h
      have h0 : x₁ - x₂ = 0 := by
        rw [← compResolventMap_apply_comp_of_mem_genEigenspace f g hμ
          (mem_genEigenspace_nat.mpr hm), hfx, map_zero]
      exact Subtype.ext (sub_eq_zero.mp h0),
     by
      rintro ⟨y, hy⟩
      obtain ⟨x, hx, hfx⟩ := map_genEigenspace_comp_eq f g hμ k ▸ hy
      exact ⟨⟨x, hx⟩, Subtype.ext hfx⟩⟩

/-- Forward evaluation of `PaperLib.Module.End.genEigenspaceCompEquiv` applies `f`. -/
@[simp, grind =]
theorem coe_genEigenspaceCompEquiv_apply (f : M →ₗ[R] N) (g : N →ₗ[R] M) {μ : R} (hμ : IsUnit μ)
    (k : ℕ∞) (x : genEigenspace (g ∘ₗ f) μ k) :
    (genEigenspaceCompEquiv f g hμ k x : N) = f x := by
  rfl

/-- At any finite exponent `k : ℕ`, `genEigenspaceCompEquiv` agrees with
`genEigenspaceCompNatEquiv`. -/
@[simp]
theorem genEigenspaceCompEquiv_nat (f : M →ₗ[R] N) (g : N →ₗ[R] M) {μ : R} (hμ : IsUnit μ)
    (k : ℕ) :
    genEigenspaceCompEquiv f g hμ k = genEigenspaceCompNatEquiv f g hμ k := by
  ext x
  rfl

/-- Compatibility of `(genEigenspaceCompEquiv f g hμ k).symm` with `compResolventMap f g hμ m` on
elements belonging to a finite stage `genEigenspace (f ∘ₗ g) μ m` with `m ≤ k`. -/
theorem coe_genEigenspaceCompEquiv_symm_apply_of_mem (f : M →ₗ[R] N) (g : N →ₗ[R] M) {μ : R}
    (hμ : IsUnit μ) {k : ℕ∞} {m : ℕ} (hm : (m : ℕ∞) ≤ k) (y : genEigenspace (f ∘ₗ g) μ k)
    (hy : (y : N) ∈ genEigenspace (f ∘ₗ g) μ m) :
    ((genEigenspaceCompEquiv f g hμ k).symm y : M) = compResolventMap f g hμ m y := by
  have hx : compResolventMap f g hμ m y ∈ genEigenspace (g ∘ₗ f) μ k :=
    (genEigenspace (g ∘ₗ f) μ).monotone hm
      (mapsTo_compResolventMap_genEigenspace f g hμ m hy)
  have heq : (genEigenspaceCompEquiv f g hμ k).symm y = ⟨compResolventMap f g hμ m y, hx⟩ := by
    apply (genEigenspaceCompEquiv f g hμ k).injective
    apply Subtype.ext
    rw [LinearEquiv.apply_symm_apply, coe_genEigenspaceCompEquiv_apply,
      apply_compResolventMap_of_mem_genEigenspace f g hμ hy]
  exact congrArg Subtype.val heq

/-- Flanders's maximal generalized-eigenspace isomorphism (`k = ⊤`) between `g ∘ₗ f` and `f ∘ₗ g`
at a unit scalar `μ`. -/
noncomputable def maxGenEigenspaceCompEquiv (f : M →ₗ[R] N) (g : N →ₗ[R] M) {μ : R}
    (hμ : IsUnit μ) :
    maxGenEigenspace (g ∘ₗ f) μ ≃ₗ[R] maxGenEigenspace (f ∘ₗ g) μ :=
  genEigenspaceCompEquiv f g hμ ⊤

/-- Explicit definition of `PaperLib.Module.End.maxGenEigenspaceCompEquiv`. -/
theorem maxGenEigenspaceCompEquiv_def (f : M →ₗ[R] N) (g : N →ₗ[R] M) {μ : R} (hμ : IsUnit μ) :
    maxGenEigenspaceCompEquiv f g hμ = genEigenspaceCompEquiv f g hμ ⊤ := by
  rfl

/-- Forward evaluation of `PaperLib.Module.End.maxGenEigenspaceCompEquiv` applies `f`. -/
@[simp, grind =]
theorem coe_maxGenEigenspaceCompEquiv_apply (f : M →ₗ[R] N) (g : N →ₗ[R] M) {μ : R}
    (hμ : IsUnit μ) (x : maxGenEigenspace (g ∘ₗ f) μ) :
    (maxGenEigenspaceCompEquiv f g hμ x : N) = f x := by
  rfl

/-- Inverse evaluation of `maxGenEigenspaceCompEquiv` via `compResolventMap` on any finite stage
`genEigenspace (f ∘ₗ g) μ m`. -/
theorem coe_maxGenEigenspaceCompEquiv_symm_apply_of_mem (f : M →ₗ[R] N) (g : N →ₗ[R] M) {μ : R}
    (hμ : IsUnit μ) {m : ℕ} (y : maxGenEigenspace (f ∘ₗ g) μ)
    (hy : (y : N) ∈ genEigenspace (f ∘ₗ g) μ m) :
    ((maxGenEigenspaceCompEquiv f g hμ).symm y : M) = compResolventMap f g hμ m y :=
  coe_genEigenspaceCompEquiv_symm_apply_of_mem f g hμ le_top y hy

/-- At a unit scalar `μ` and any `k : ℕ∞`, `g ∘ₗ f` has `μ` as a uniform generalized eigenvalue at
index `k` if and only if `f ∘ₗ g` does. -/
theorem hasUnifEigenvalue_comp_comm_iff (f : M →ₗ[R] N) (g : N →ₗ[R] M) {μ : R} (hμ : IsUnit μ)
    (k : ℕ∞) :
    HasUnifEigenvalue (g ∘ₗ f) μ k ↔ HasUnifEigenvalue (f ∘ₗ g) μ k := by
  rw [HasUnifEigenvalue, HasUnifEigenvalue, ← Submodule.nontrivial_iff_ne_bot,
    ← Submodule.nontrivial_iff_ne_bot]
  exact (genEigenspaceCompEquiv f g hμ k).toEquiv.nontrivial_congr

/-- At a unit scalar `μ`, `g ∘ₗ f` has `μ` as an eigenvalue if and only if `f ∘ₗ g` does. -/
theorem hasEigenvalue_comp_comm_iff (f : M →ₗ[R] N) (g : N →ₗ[R] M) {μ : R} (hμ : IsUnit μ) :
    HasEigenvalue (g ∘ₗ f) μ ↔ HasEigenvalue (f ∘ₗ g) μ :=
  hasUnifEigenvalue_comp_comm_iff f g hμ 1

/-- At a unit scalar `μ` and any `k : ℕ`, `g ∘ₗ f` has `μ` as an order-`k` generalized eigenvalue
if and only if `f ∘ₗ g` does. -/
theorem hasGenEigenvalue_comp_comm_iff (f : M →ₗ[R] N) (g : N →ₗ[R] M) {μ : R} (hμ : IsUnit μ)
    (k : ℕ) :
    HasGenEigenvalue (g ∘ₗ f) μ k ↔ HasGenEigenvalue (f ∘ₗ g) μ k :=
  hasUnifEigenvalue_comp_comm_iff f g hμ k

/-- Universe-polymorphic cardinal rank equality between `genEigenspace (g ∘ₗ f) μ k` and
`genEigenspace (f ∘ₗ g) μ k` at a unit scalar `μ`. -/
theorem lift_rank_genEigenspace_comp_comm (f : M →ₗ[R] N) (g : N →ₗ[R] M) {μ : R} (hμ : IsUnit μ)
    (k : ℕ∞) :
    Cardinal.lift.{w} (_root_.Module.rank R (genEigenspace (g ∘ₗ f) μ k)) =
      Cardinal.lift.{v} (_root_.Module.rank R (genEigenspace (f ∘ₗ g) μ k)) :=
  (genEigenspaceCompEquiv f g hμ k).lift_rank_eq

/-- Finite-rank (`Module.finrank`) equality between `genEigenspace (g ∘ₗ f) μ k` and
`genEigenspace (f ∘ₗ g) μ k` at a unit scalar `μ`. -/
theorem finrank_genEigenspace_comp_comm (f : M →ₗ[R] N) (g : N →ₗ[R] M) {μ : R} (hμ : IsUnit μ)
    (k : ℕ∞) :
    _root_.Module.finrank R (genEigenspace (g ∘ₗ f) μ k) =
      _root_.Module.finrank R (genEigenspace (f ∘ₗ g) μ k) :=
  (genEigenspaceCompEquiv f g hμ k).finrank_eq

/-- Finite-rank (`Module.finrank`) equality between the maximal generalized eigenspaces of `g ∘ₗ f`
and `f ∘ₗ g` at a unit scalar `μ`. -/
theorem finrank_maxGenEigenspace_comp_comm (f : M →ₗ[R] N) (g : N →ₗ[R] M) {μ : R}
    (hμ : IsUnit μ) :
    _root_.Module.finrank R (maxGenEigenspace (g ∘ₗ f) μ) =
      _root_.Module.finrank R (maxGenEigenspace (f ∘ₗ g) μ) :=
  (maxGenEigenspaceCompEquiv f g hμ).finrank_eq

private lemma genEigenspace_le_of_map_comp_le (f : M →ₗ[R] N) (g : N →ₗ[R] M) {μ : R}
    (hμ : IsUnit μ) {k l : ℕ∞}
    (h : genEigenspace (f ∘ₗ g) μ k ≤ genEigenspace (f ∘ₗ g) μ l) :
    genEigenspace (g ∘ₗ f) μ k ≤ genEigenspace (g ∘ₗ f) μ l := by
  intro x hx
  let r : ℕ∞ := max k l
  have hxr : x ∈ genEigenspace (g ∘ₗ f) μ r :=
    (genEigenspace (g ∘ₗ f) μ).monotone (le_max_left k l) hx
  have hfx : f x ∈ genEigenspace (f ∘ₗ g) μ l := by
    apply h
    rw [← map_genEigenspace_comp_eq f g hμ k]
    exact Submodule.mem_map_of_mem hx
  rw [← map_genEigenspace_comp_eq f g hμ l] at hfx
  obtain ⟨x', hx', hfx'⟩ := hfx
  have hx'r : x' ∈ genEigenspace (g ∘ₗ f) μ r :=
    (genEigenspace (g ∘ₗ f) μ).monotone (le_max_right k l) hx'
  have heq : (⟨x, hxr⟩ : genEigenspace (g ∘ₗ f) μ r) = ⟨x', hx'r⟩ :=
    (genEigenspaceCompEquiv f g hμ r).injective <| Subtype.ext <| by
      rw [coe_genEigenspaceCompEquiv_apply, coe_genEigenspaceCompEquiv_apply, hfx']
  have hxval : x = x' := congrArg Subtype.val heq
  rwa [hxval]

/-- At a unit scalar `μ` and any `k, l : ℕ∞`, the generalized eigenspaces of `g ∘ₗ f` at `k` and
`l` coincide if and only if those of `f ∘ₗ g` at `k` and `l` coincide. -/
theorem genEigenspace_comp_eq_iff (f : M →ₗ[R] N) (g : N →ₗ[R] M) {μ : R} (hμ : IsUnit μ)
    (k l : ℕ∞) :
    genEigenspace (g ∘ₗ f) μ k = genEigenspace (g ∘ₗ f) μ l ↔
      genEigenspace (f ∘ₗ g) μ k = genEigenspace (f ∘ₗ g) μ l := by
  constructor
  · intro h
    rw [← map_genEigenspace_comp_eq f g hμ k, ← map_genEigenspace_comp_eq f g hμ l, h]
  · intro h
    exact le_antisymm (genEigenspace_le_of_map_comp_le f g hμ h.le)
      (genEigenspace_le_of_map_comp_le f g hμ h.ge)

private lemma maxUnifEigenspaceIndex_le_iff_eq_top [IsNoetherian R M] (T : End R M) (μ : R)
    (k : ℕ) :
    maxUnifEigenspaceIndex T μ ≤ k ↔ T.genEigenspace μ k = T.genEigenspace μ ⊤ := by
  constructor
  · intro hk
    rw [genEigenspace_top_eq_maxUnifEigenspaceIndex]
    exact genEigenspace_eq_genEigenspace_maxUnifEigenspaceIndex_of_le T μ hk
  · intro hk
    apply Nat.sInf_le
    intro m hm
    refine le_antisymm ((T.genEigenspace μ).monotone (WithTop.coe_le_coe.mpr hm)) ?_
    calc
      T.genEigenspace μ m ≤ T.genEigenspace μ ⊤ := (T.genEigenspace μ).monotone le_top
      _ = T.genEigenspace μ k := hk.symm

/-- For Noetherian `R`-modules `M` and `N` and a unit scalar `μ`, the stabilization indices
`maxUnifEigenspaceIndex` of `g ∘ₗ f` and `f ∘ₗ g` at `μ` are equal. -/
theorem maxUnifEigenspaceIndex_comp_comm [IsNoetherian R M] [IsNoetherian R N] (f : M →ₗ[R] N)
    (g : N →ₗ[R] M) {μ : R} (hμ : IsUnit μ) :
    maxUnifEigenspaceIndex (g ∘ₗ f) μ = maxUnifEigenspaceIndex (f ∘ₗ g) μ := by
  refine le_antisymm ?_ ?_
  · rw [maxUnifEigenspaceIndex_le_iff_eq_top, genEigenspace_comp_eq_iff f g hμ]
    exact (maxUnifEigenspaceIndex_le_iff_eq_top (f ∘ₗ g) μ _).mp le_rfl
  · rw [maxUnifEigenspaceIndex_le_iff_eq_top, ← genEigenspace_comp_eq_iff f g hμ]
    exact (maxUnifEigenspaceIndex_le_iff_eq_top (g ∘ₗ f) μ _).mp le_rfl

end FlandersComp

section SameUniverseRank

variable {R : Type u} {M N : Type v} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- Same-universe cardinal rank equality between `genEigenspace (g ∘ₗ f) μ k` and
`genEigenspace (f ∘ₗ g) μ k` at a unit scalar `μ`. -/
theorem rank_genEigenspace_comp_comm (f : M →ₗ[R] N) (g : N →ₗ[R] M) {μ : R} (hμ : IsUnit μ)
    (k : ℕ∞) :
    _root_.Module.rank R (genEigenspace (g ∘ₗ f) μ k) =
      _root_.Module.rank R (genEigenspace (f ∘ₗ g) μ k) :=
  (genEigenspaceCompEquiv f g hμ k).rank_eq

end SameUniverseRank

/-! ### Zero-eigenvalue shift relation and `[Nontrivial R]` witnesses -/

section ZeroShiftAndWitnesses

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

private lemma comp_pow_succ_eq (f : M →ₗ[R] N) (g : N →ₗ[R] M) (k : ℕ) :
    (g ∘ₗ f) ^ (k + 1) = g ∘ₗ ((f ∘ₗ g) ^ k) ∘ₗ f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ (g ∘ₗ f) (k + 1), ih, pow_succ (f ∘ₗ g) k]
    ext z
    simp

/-- At `μ = 0` and any `k : ℕ∞`, `f` maps `genEigenspace (g ∘ₗ f) 0 k` into
`genEigenspace (f ∘ₗ g) 0 k`. -/
theorem mapsTo_comp_genEigenspace_zero (f : M →ₗ[R] N) (g : N →ₗ[R] M) (k : ℕ∞) :
    Set.MapsTo f (genEigenspace (g ∘ₗ f) 0 k) (genEigenspace (f ∘ₗ g) 0 k) :=
  mapsTo_genEigenspace_of_comp f (LinearMap.comp_assoc f g f) 0 k

/-- At `μ = 0` and any `k : ℕ`, `g` maps `genEigenspace (f ∘ₗ g) 0 k` into
`genEigenspace (g ∘ₗ f) 0 (k + 1)`. -/
theorem mapsTo_genEigenspace_zero_succ_of_comp (f : M →ₗ[R] N) (g : N →ₗ[R] M) (k : ℕ) :
    Set.MapsTo g (genEigenspace (f ∘ₗ g) 0 k) (genEigenspace (g ∘ₗ f) 0 (k + 1 : ℕ)) := by
  intro y hy
  have hy' : y ∈ genEigenspace (f ∘ₗ g) 0 (k + 1 : ℕ) :=
    (genEigenspace (f ∘ₗ g) 0).monotone (WithTop.coe_le_coe.mpr (Nat.le_succ k)) hy
  exact mapsTo_genEigenspace_of_comp g (LinearMap.comp_assoc g f g) 0 (k + 1 : ℕ) hy'

/-- At `μ = 0` and any `k : ℕ`, the preimage under `f` of `genEigenspace (f ∘ₗ g) 0 k` is contained
in `genEigenspace (g ∘ₗ f) 0 (k + 1)`. -/
theorem comap_genEigenspace_zero_le_succ (f : M →ₗ[R] N) (g : N →ₗ[R] M) (k : ℕ) :
    (genEigenspace (f ∘ₗ g) 0 k).comap f ≤ genEigenspace (g ∘ₗ f) 0 (k + 1 : ℕ) := by
  intro x hx
  rw [Submodule.mem_comap, genEigenspace_zero_nat, LinearMap.mem_ker] at hx
  rw [genEigenspace_zero_nat, LinearMap.mem_ker, comp_pow_succ_eq,
    LinearMap.comp_apply, LinearMap.comp_apply, hx, map_zero]

/-- For `f = LinearMap.inl R R R` and `g = LinearMap.fst R R R`, `g ∘ₗ f = id` has trivial
`0`-eigenspace. -/
theorem eigenspace_comp_inl_fst_zero_eq_bot :
    eigenspace ((LinearMap.fst R R R) ∘ₗ (LinearMap.inl R R R)) 0 = ⊥ := by
  ext x
  simp

/-- Over any nontrivial commutative ring `R`, `f = LinearMap.inl R R R` and
`g = LinearMap.fst R R R` satisfy `eigenspace (f ∘ₗ g) 0 ≠ ⊥`. -/
theorem eigenspace_comp_fst_inl_zero_ne_bot [Nontrivial R] :
    eigenspace ((LinearMap.inl R R R) ∘ₗ (LinearMap.fst R R R)) 0 ≠ ⊥ := by
  rw [Submodule.ne_bot_iff]
  exact ⟨(0, 1), by simp, fun h ↦ one_ne_zero (congrArg Prod.snd h)⟩

/-- Over any nontrivial commutative ring `R`, the `0`-eigenspaces of `g ∘ₗ f` and `f ∘ₗ g` for
`f = LinearMap.inl R R R` and `g = LinearMap.fst R R R` are not `R`-linearly isomorphic, witnessing
the necessity of `IsUnit μ` in Flanders's theorem. -/
theorem not_nonempty_eigenspace_comp_inl_fst_zero_equiv [Nontrivial R] :
    ¬ Nonempty (eigenspace ((LinearMap.fst R R R) ∘ₗ (LinearMap.inl R R R)) 0 ≃ₗ[R]
      eigenspace ((LinearMap.inl R R R) ∘ₗ (LinearMap.fst R R R)) 0) := by
  rintro ⟨e⟩
  have hsub : Subsingleton (eigenspace ((LinearMap.fst R R R) ∘ₗ (LinearMap.inl R R R)) 0) := by
    rw [eigenspace_comp_inl_fst_zero_eq_bot]
    infer_instance
  have : Subsingleton (eigenspace ((LinearMap.inl R R R) ∘ₗ (LinearMap.fst R R R)) 0) :=
    e.symm.injective.subsingleton
  exact eigenspace_comp_fst_inl_zero_ne_bot (R := R) Submodule.eq_bot_of_subsingleton

/-- Positive `[Nontrivial R]` witness at the unit eigenvalue `μ = 1`: `g ∘ₗ f` for
`f = LinearMap.inl R R R` and `g = LinearMap.fst R R R` has a nontrivial `1`-eigenspace. -/
theorem nontrivial_eigenspace_comp_inl_fst_one [Nontrivial R] :
    Nontrivial (eigenspace ((LinearMap.fst R R R) ∘ₗ (LinearMap.inl R R R)) 1) :=
  ⟨⟨0, Submodule.zero_mem _⟩, ⟨1, by simp⟩, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩

/-- Positive `[Nontrivial R]` witness at the unit eigenvalue `μ = 1`: `f ∘ₗ g` for
`f = LinearMap.inl R R R` and `g = LinearMap.fst R R R` also has a nontrivial `1`-eigenspace via
`eigenspaceCompEquiv`. -/
theorem nontrivial_eigenspace_comp_fst_inl_one [Nontrivial R] :
    Nontrivial (eigenspace ((LinearMap.inl R R R) ∘ₗ (LinearMap.fst R R R)) 1) := by
  have h : Nontrivial (eigenspace ((LinearMap.fst R R R) ∘ₗ (LinearMap.inl R R R)) 1) :=
    nontrivial_eigenspace_comp_inl_fst_one
  exact (eigenspaceCompEquiv (LinearMap.inl R R R) (LinearMap.fst R R R)
    isUnit_one).toEquiv.nontrivial_congr.mp h

end ZeroShiftAndWitnesses

/-! ### Affine scalar rescalings and inverse endomorphisms -/

section AffineAndInv

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private lemma smul_add_smul_one_sub (f : End R M) (a b μ : R) :
    a • f + b • (1 : End R M) - (a * μ + b) • (1 : End R M) =
      a • (f - μ • (1 : End R M)) := by
  ext x
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
    add_smul, mul_smul, smul_sub]
  abel

/-- Over any commutative ring `R`, scaling an endomorphism `f` by a unit `a` and shifting by
`b • 1` preserves every generalized eigenspace at the affine-shifted scalar `a * μ + b`. -/
theorem genEigenspace_smul_add_smul_one (f : End R M) {a : R} (ha : IsUnit a) (b μ : R)
    (k : ℕ∞) :
    (a • f + b • (1 : End R M)).genEigenspace (a * μ + b) k = f.genEigenspace μ k := by
  ext x
  simp only [mem_genEigenspace]
  refine exists_congr fun m ↦ and_congr_right fun _ ↦ ?_
  rw [smul_add_smul_one_sub, smul_pow, ker_smul_of_isUnit (ha.pow m)]

/-- Over any commutative ring `R`, scaling an endomorphism `f` by a unit `a` preserves every
generalized eigenspace at `a * μ`. -/
theorem genEigenspace_smul_of_isUnit (f : End R M) {a : R} (ha : IsUnit a) (μ : R) (k : ℕ∞) :
    (a • f).genEigenspace (a * μ) k = f.genEigenspace μ k := by
  simpa using genEigenspace_smul_add_smul_one f ha 0 μ k

/-- Affine rescaling `a • f + b • 1` (`IsUnit a`) preserves ordinary eigenspaces at `a * μ + b`. -/
theorem eigenspace_smul_add_smul_one (f : End R M) {a : R} (ha : IsUnit a) (b μ : R) :
    (a • f + b • (1 : End R M)).eigenspace (a * μ + b) = f.eigenspace μ :=
  genEigenspace_smul_add_smul_one f ha b μ 1

/-- Affine rescaling `a • f + b • 1` (`IsUnit a`) preserves maximal generalized eigenspaces at
`a * μ + b`. -/
theorem maxGenEigenspace_smul_add_smul_one (f : End R M) {a : R} (ha : IsUnit a) (b μ : R) :
    (a • f + b • (1 : End R M)).maxGenEigenspace (a * μ + b) = f.maxGenEigenspace μ :=
  genEigenspace_smul_add_smul_one f ha b μ ⊤

/-- Over any commutative ring `R`, scaling an endomorphism `f` by a unit `a` and shifting by
`b • 1` preserves every generalized eigenrange at `a * μ + b`. -/
theorem genEigenrange_smul_add_smul_one (f : End R M) {a : R} (ha : IsUnit a) (b μ : R)
    (k : ℕ∞) :
    (a • f + b • (1 : End R M)).genEigenrange (a * μ + b) k = f.genEigenrange μ k := by
  simp only [genEigenrange]
  refine iInf_congr fun m ↦ iInf_congr fun _ ↦ ?_
  rw [smul_add_smul_one_sub, smul_pow, range_smul_of_isUnit (ha.pow m)]

/-- Over any commutative ring `R`, scaling an endomorphism `f` by a unit `a` preserves every
generalized eigenrange at `a * μ`. -/
theorem genEigenrange_smul_of_isUnit (f : End R M) {a : R} (ha : IsUnit a) (μ : R) (k : ℕ∞) :
    (a • f).genEigenrange (a * μ) k = f.genEigenrange μ k := by
  simpa using genEigenrange_smul_add_smul_one f ha 0 μ k

/-- For a unit `a : R`, `a * μ + b` is a uniform generalized eigenvalue of `a • f + b • 1` at index
`k` if and only if `μ` is a uniform generalized eigenvalue of `f` at index `k`. -/
theorem hasUnifEigenvalue_smul_add_smul_one_iff (f : End R M) {a : R} (ha : IsUnit a) (b μ : R)
    (k : ℕ∞) :
    (a • f + b • (1 : End R M)).HasUnifEigenvalue (a * μ + b) k ↔ f.HasUnifEigenvalue μ k := by
  rw [HasUnifEigenvalue, HasUnifEigenvalue, genEigenspace_smul_add_smul_one f ha b μ k]

private lemma ker_units_mul_left (w : (End R M)ˣ) (T : End R M) :
    LinearMap.ker ((w : End R M) * T) = LinearMap.ker T := by
  ext x
  simp only [LinearMap.mem_ker]
  constructor <;> intro h
  · have h' := congrArg (↑w⁻¹ : End R M) h
    have hmul : (↑w⁻¹ : End R M) (((w : End R M) * T) x) = T x := by
      rw [← mul_apply_eq_comp, ← mul_assoc, Units.inv_mul, one_mul]
    rwa [map_zero, hmul] at h'
  · rw [mul_apply_eq_comp, h, map_zero]

private lemma range_units_mul_right (T : End R M) (w : (End R M)ˣ) :
    LinearMap.range (T * (w : End R M)) = LinearMap.range T := by
  ext y
  simp only [LinearMap.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(w : End R M) x, rfl⟩
  · rintro ⟨x, rfl⟩
    refine ⟨(↑w⁻¹ : End R M) x, ?_⟩
    rw [← mul_apply_eq_comp, mul_assoc, Units.mul_inv, mul_one]

private lemma units_inv_sub_smul_one_pow (u : (End R M)ˣ) (μ : Rˣ) (m : ℕ) :
    ∃ w : (End R M)ˣ,
      ((↑u⁻¹ : End R M) - (↑μ⁻¹ : R) • (1 : End R M)) ^ m =
        (w : End R M) * (((u : End R M) - (μ : R) • (1 : End R M)) ^ m) ∧
      ((↑u⁻¹ : End R M) - (↑μ⁻¹ : R) • (1 : End R M)) ^ m =
        (((u : End R M) - (μ : R) • (1 : End R M)) ^ m) * (w : End R M) := by
  let v : (End R M)ˣ := -(Units.map (algebraMap R (End R M)).toMonoidHom μ⁻¹ * u⁻¹)
  have hv_val : (v : End R M) = -((↑μ⁻¹ : R) • (↑u⁻¹ : End R M)) := by
    simp [v, Algebra.algebraMap_eq_smul_one]
  have h1 : (↑u⁻¹ : End R M) - (↑μ⁻¹ : R) • (1 : End R M) =
      (v : End R M) * ((u : End R M) - (μ : R) • (1 : End R M)) := by
    rw [hv_val, neg_mul, mul_sub]
    ext x
    simp only [LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply, one_apply_eq_self,
      mul_apply_eq_comp]
    have hu : (↑u⁻¹ : End R M) ((u : End R M) x) = x := by
      simp [← mul_apply_eq_comp]
    rw [hu, map_smul, smul_smul, μ.inv_mul, one_smul, neg_sub]
  have hcomm : Commute (v : End R M) ((u : End R M) - (μ : R) • (1 : End R M)) := by
    rw [Commute, SemiconjBy, hv_val, neg_mul, mul_neg]
    congr 1
    rw [mul_sub, sub_mul]
    ext x
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, mul_apply_eq_comp,
      map_smul]
    have hu1 : (↑u⁻¹ : End R M) ((u : End R M) x) = x := by
      simp [← mul_apply_eq_comp]
    have hu2 : (u : End R M) ((↑u⁻¹ : End R M) x) = x := by
      simp [← mul_apply_eq_comp]
    rw [hu1, hu2, smul_comm (μ : R) (↑μ⁻¹ : R)]
  refine ⟨v ^ m, ?_, ?_⟩
  · rw [h1, hcomm.mul_pow, Units.val_pow_eq_pow_val]
  · rw [h1, hcomm.mul_pow, (hcomm.pow_pow m m).eq, Units.val_pow_eq_pow_val]

/-- For an invertible endomorphism `u : (End R M)ˣ` and a unit `μ : Rˣ`, every generalized
eigenspace of `u⁻¹` at `μ⁻¹` coincides with the generalized eigenspace of `u` at `μ`. -/
theorem genEigenspace_units_inv (u : (End R M)ˣ) (μ : Rˣ) (k : ℕ∞) :
    (↑u⁻¹ : End R M).genEigenspace (↑μ⁻¹ : R) k = (u : End R M).genEigenspace (μ : R) k := by
  ext x
  simp only [mem_genEigenspace]
  refine exists_congr fun m ↦ and_congr_right fun _ ↦ ?_
  obtain ⟨w, hw, -⟩ := units_inv_sub_smul_one_pow u μ m
  rw [hw, ker_units_mul_left]

/-- For `u : (End R M)ˣ` and `μ : Rˣ`, the `μ⁻¹`-eigenspace of `u⁻¹` equals the `μ`-eigenspace of
`u`. -/
theorem eigenspace_units_inv (u : (End R M)ˣ) (μ : Rˣ) :
    (↑u⁻¹ : End R M).eigenspace (↑μ⁻¹ : R) = (u : End R M).eigenspace (μ : R) :=
  genEigenspace_units_inv u μ 1

/-- For `u : (End R M)ˣ` and `μ : Rˣ`, the maximal generalized `μ⁻¹`-eigenspace of `u⁻¹` equals
the maximal generalized `μ`-eigenspace of `u`. -/
theorem maxGenEigenspace_units_inv (u : (End R M)ˣ) (μ : Rˣ) :
    (↑u⁻¹ : End R M).maxGenEigenspace (↑μ⁻¹ : R) = (u : End R M).maxGenEigenspace (μ : R) :=
  genEigenspace_units_inv u μ ⊤

/-- For `u : (End R M)ˣ` and `μ : Rˣ`, every generalized eigenrange of `u⁻¹` at `μ⁻¹` coincides
with the generalized eigenrange of `u` at `μ`. -/
theorem genEigenrange_units_inv (u : (End R M)ˣ) (μ : Rˣ) (k : ℕ∞) :
    (↑u⁻¹ : End R M).genEigenrange (↑μ⁻¹ : R) k = (u : End R M).genEigenrange (μ : R) k := by
  simp only [genEigenrange]
  refine iInf_congr fun m ↦ iInf_congr fun _ ↦ ?_
  obtain ⟨w, -, hw⟩ := units_inv_sub_smul_one_pow u μ m
  rw [hw, range_units_mul_right]

/-- For `u : (End R M)ˣ` and `μ : Rˣ`, `μ⁻¹` is a uniform generalized eigenvalue of `u⁻¹` at index
`k` if and only if `μ` is a uniform generalized eigenvalue of `u` at index `k`. -/
theorem hasUnifEigenvalue_units_inv_iff (u : (End R M)ˣ) (μ : Rˣ) (k : ℕ∞) :
    (↑u⁻¹ : End R M).HasUnifEigenvalue (↑μ⁻¹ : R) k ↔
      (u : End R M).HasUnifEigenvalue (μ : R) k := by
  rw [HasUnifEigenvalue, HasUnifEigenvalue, genEigenspace_units_inv]

/-- `LinearEquiv` specialization of `genEigenspace_units_inv`: for `e : M ≃ₗ[R] M` and `μ : Rˣ`,
the generalized `μ⁻¹`-eigenspace of `e.symm` equals the generalized `μ`-eigenspace of `e`. -/
theorem genEigenspace_symm (e : M ≃ₗ[R] M) (μ : Rˣ) (k : ℕ∞) :
    genEigenspace (e.symm : End R M) (↑μ⁻¹ : R) k = genEigenspace (e : End R M) (μ : R) k :=
  genEigenspace_units_inv ((LinearMap.GeneralLinearGroup.generalLinearEquiv R M).symm e) μ k

/-- `LinearEquiv` specialization of `eigenspace_units_inv`: for `e : M ≃ₗ[R] M` and `μ : Rˣ`,
the `μ⁻¹`-eigenspace of `e.symm` equals the `μ`-eigenspace of `e`. -/
theorem eigenspace_symm (e : M ≃ₗ[R] M) (μ : Rˣ) :
    eigenspace (e.symm : End R M) (↑μ⁻¹ : R) = eigenspace (e : End R M) (μ : R) :=
  genEigenspace_symm e μ 1

/-- `LinearEquiv` specialization of `maxGenEigenspace_units_inv`: for `e : M ≃ₗ[R] M` and `μ : Rˣ`,
the maximal generalized `μ⁻¹`-eigenspace of `e.symm` equals the maximal generalized `μ`-eigenspace
of `e`. -/
theorem maxGenEigenspace_symm (e : M ≃ₗ[R] M) (μ : Rˣ) :
    maxGenEigenspace (e.symm : End R M) (↑μ⁻¹ : R) = maxGenEigenspace (e : End R M) (μ : R) :=
  genEigenspace_symm e μ ⊤

/-- `LinearEquiv` specialization of `genEigenrange_units_inv`: for `e : M ≃ₗ[R] M` and `μ : Rˣ`,
the generalized `μ⁻¹`-eigenrange of `e.symm` equals the generalized `μ`-eigenrange of `e`. -/
theorem genEigenrange_symm (e : M ≃ₗ[R] M) (μ : Rˣ) (k : ℕ∞) :
    genEigenrange (e.symm : End R M) (↑μ⁻¹ : R) k = genEigenrange (e : End R M) (μ : R) k :=
  genEigenrange_units_inv ((LinearMap.GeneralLinearGroup.generalLinearEquiv R M).symm e) μ k

/-- `LinearEquiv` specialization of `hasUnifEigenvalue_units_inv_iff`. -/
theorem hasUnifEigenvalue_symm_iff (e : M ≃ₗ[R] M) (μ : Rˣ) (k : ℕ∞) :
    HasUnifEigenvalue (e.symm : End R M) (↑μ⁻¹ : R) k ↔
      HasUnifEigenvalue (e : End R M) (μ : R) k :=
  hasUnifEigenvalue_units_inv_iff ((LinearMap.GeneralLinearGroup.generalLinearEquiv R M).symm e) μ k

end AffineAndInv

end PaperLib.Module.End
