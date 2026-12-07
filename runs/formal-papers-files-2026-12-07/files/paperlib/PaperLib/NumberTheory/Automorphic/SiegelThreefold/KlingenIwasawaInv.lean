/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenIwasawaBase

import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenLambdaTors

/-!
# Iwasawa $(\mu, \lambda, \nu)$ Growth Formula and Specialization Length Control

Builds on `KlingenIwasawaBase`, `KlingenLambdaTors`, `KlingenLambdaBase`, and `KlingenWeierstrass`
to establish the main asymptotic growth and specialization theorems for finitely generated torsion
modules over $\Lambda = \mathcal{O}\llbracket T \rrbracket$:

1. **Iwasawa $(\mu, \lambda, \nu)$ Growth Formula & Finite-Level Stabilization**:
   proves the asymptotic formula
   $\mathrm{length}_{\mathcal{O}}(M / \omega_{n} M) = \mu \ell^{n} + \lambda n + \nu$ for all
   sufficiently large $n$, characterizes $\mu = 0$ via $\mathcal{O}$-finiteness, and establishes
   finite-level increment and constant stabilization under $\mu = 0$.
2. **Specialization Length Control & Non-Trivial-Zero Criterion**:
   proves $\mathrm{length}_{\mathcal{O}}(M / (T - t_{0}) M) < \top \iff f_{M}(t_{0}) \ne 0$, the
   exact formula $\mathrm{length}_{\mathcal{O}}(M / (T - t_{0}) M) = \mu + v_{\varpi}(f_{M}(t_{0}))$
   for pseudo-null-free modules, general finite-error upper bounds, and explicit specialization at
   $t_{m} = (1 + \ell)^{2m+1} - 1$.
3. **Ground Realizations ($\ell = 11, m = 2$) & 4-Way Sharpness Suite**:
   zero-hypothesis realizations in $\mathbb{Z}_{11}\llbracket T \rrbracket$ together with sharp
   counterexamples for trivial zeros (explicitly refuting the `ENat.toNat ⊤ = 0` loophole),
   cyclotomic trivial zeros, nonzero $\mu$-invariants, and pseudo-null obstructions.
-/

open IsLocalRing IsDiscreteValuationRing
open scoped Polynomial PowerSeries BigOperators Pointwise

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

public section

section IwasawaMain

variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  [IsAdicComplete (maximalIdeal 𝒪) 𝒪]

/-! ### 1. Iwasawa $(\mu, \lambda, \nu)$ Growth Formula and $\mu = 0$ Stabilization -/

/-- **Iwasawa $(\mu, \lambda, \nu)$ Asymptotic Growth Formula**:
let $\ell$ be a prime uniformizer of $\mathcal{O}$ and let $M$ be a finitely generated torsion
$\Lambda$-module with characteristic ideal
$\mathrm{char}_{\Lambda}(M) = (\ell^{\mu} \cdot f_{M}(T))$ for a distinguished polynomial
$f_{M} \in \mathcal{O}[T]$ of degree $\lambda$. If
$\mathrm{length}_{\mathcal{O}}(M / \omega_{n} M) < \top$ for every $n \in \mathbb{N}$, then
there exist $N \in \mathbb{N}$ and $\nu \in \mathbb{Z}$ such that for all $n \ge N$,
$\mathrm{length}_{\mathcal{O}}(M / \omega_{n} M) < \top$ and
\[
  \mathrm{length}_{\mathcal{O}}(M / \omega_{n} M) = \mu \ell^{n} + \lambda n + \nu.
\] -/
theorem iwaInv_growth_formula {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hℓ_irr : Irreducible (ℓ : 𝒪))
    {M : Type*} [AddCommGroup M] [Module 𝒪⟦X⟧ M] [Module 𝒪 M] [IsScalarTower 𝒪 𝒪⟦X⟧ M]
    [Module.Finite 𝒪⟦X⟧ M] (hM : Module.IsTorsion 𝒪⟦X⟧ M)
    {μ : ℕ} {charPoly : 𝒪[X]} (hP : charPoly.IsDistinguishedAt (maximalIdeal 𝒪))
    (hchar : lamBaseCharIdeal (𝒪 := 𝒪) M =
      Ideal.span {PowerSeries.C ((ℓ : 𝒪) ^ μ) * (charPoly : 𝒪⟦X⟧)})
    (hfin : ∀ n : ℕ, Module.length 𝒪 (iwaBaseModQuot M (iwaBaseOmega 𝒪 ℓ n)) < ⊤) :
    ∃ (N : ℕ) (ν : ℤ), ∀ n ≥ N,
      Module.length 𝒪 (iwaBaseModQuot M (iwaBaseOmega 𝒪 ℓ n)) < ⊤ ∧
      ((Module.length 𝒪 (iwaBaseModQuot M (iwaBaseOmega 𝒪 ℓ n))).toNat : ℤ) =
        (μ : ℤ) * (ℓ : ℤ) ^ n + (charPoly.natDegree : ℤ) * (n : ℤ) + ν := by
  obtain ⟨n₁, n₂, e, P, f, _, hP_spec, hf_pos, _, ⟨ψ, hψ_pi, _⟩, hcharE⟩ :=
    lamTors_structure_theorem hℓ_irr hM
  let E := lamTorsElemMod (ℓ : 𝒪) e P f
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp (hchar.symm.trans hcharE)
  have hinvE := lamTors_elemMod_charIdeal hℓ_irr e P (fun j ↦ (hP_spec j).1) f
  have hinv_lhs : weierPrepMuVal (PowerSeries.C ((ℓ : 𝒪) ^ μ) * (charPoly : 𝒪⟦X⟧)) = μ ∧
      weierPrepLambdaVal (PowerSeries.C ((ℓ : 𝒪) ^ μ) * (charPoly : 𝒪⟦X⟧)) =
        charPoly.natDegree := by
    have hC := (weierPrep_invariants_basic hℓ_irr).2.2.1 μ
    have hD := (weierPrep_invariants_basic hℓ_irr).2.2.2 _ hP
    exact ⟨by rw [(weierPrep_invariants_mul _ _).1, hC.1, hD.1, add_zero],
      by rw [(weierPrep_invariants_mul _ _).2, hC.2, hD.2, zero_add]⟩
  have hu_inv := ((weierPrep_invariants_basic hℓ_irr).2.1 _).mp u.isUnit
  have hμ_eq : ∑ i, e i = μ := by
    have h1 := congr_arg weierPrepMuVal hu
    rw [(weierPrep_invariants_mul _ _).1, hu_inv.1, add_zero, hinv_lhs.1, hinvE.2.1] at h1
    exact_mod_cast h1.symm
  have hlam_eq : ∑ j, f j * (P j).natDegree = charPoly.natDegree := by
    have h1 := congr_arg weierPrepLambdaVal hu
    rw [(weierPrep_invariants_mul _ _).2, hu_inv.2, add_zero, hinv_lhs.2, hinvE.2.2] at h1
    exact_mod_cast h1.symm
  have hE_fin : ∀ n : ℕ, Module.length 𝒪 (iwaBaseModQuot E (iwaBaseOmega 𝒪 ℓ n)) < ⊤ := fun n ↦
    (iwaBase_pseudoIso_length_eq ψ hψ_pi (iwaBaseOmega 𝒪 ℓ n)).2 (hfin n)
  have hE_decomp : ∀ n : ℕ, Module.length 𝒪 (iwaBaseModQuot E (iwaBaseOmega 𝒪 ℓ n)) =
      (∑ i : Fin n₁, Module.length 𝒪
        (iwaBaseModQuot (𝒪⟦X⟧ ⧸ Ideal.span {PowerSeries.C (ℓ : 𝒪) ^ e i}) (iwaBaseOmega 𝒪 ℓ n))) +
      (∑ j : Fin n₂, Module.length 𝒪
        (iwaBaseModQuot (𝒪⟦X⟧ ⧸ Ideal.span {(P j : 𝒪⟦X⟧) ^ f j}) (iwaBaseOmega 𝒪 ℓ n))) :=
    fun n ↦ by
      have eProd := iwaBaseModQuotProdEquiv
        (M := ∀ i : Fin n₁, 𝒪⟦X⟧ ⧸ Ideal.span {PowerSeries.C (ℓ : 𝒪) ^ e i})
        (N := ∀ j : Fin n₂, 𝒪⟦X⟧ ⧸ Ideal.span {(P j : 𝒪⟦X⟧) ^ f j}) (iwaBaseOmega 𝒪 ℓ n)
      have ePi1 := iwaBaseModQuotPiEquiv
        (fun i : Fin n₁ ↦ 𝒪⟦X⟧ ⧸ Ideal.span {PowerSeries.C (ℓ : 𝒪) ^ e i}) (iwaBaseOmega 𝒪 ℓ n)
      have ePi2 := iwaBaseModQuotPiEquiv
        (fun j : Fin n₂ ↦ 𝒪⟦X⟧ ⧸ Ideal.span {(P j : 𝒪⟦X⟧) ^ f j}) (iwaBaseOmega 𝒪 ℓ n)
      rw [eProd.length_eq, Module.length_prod, ePi1.length_eq, ePi2.length_eq,
        Module.length_pi_of_fintype, Module.length_pi_of_fintype]
  have hPj_fin : ∀ (j : Fin n₂) (n : ℕ),
      Module.length 𝒪 (iwaBaseModQuot (𝒪⟦X⟧ ⧸ Ideal.span {(P j : 𝒪⟦X⟧) ^ f j})
        (iwaBaseOmega 𝒪 ℓ n)) < ⊤ := fun j n ↦ by
    have hle : Module.length 𝒪 (iwaBaseModQuot (𝒪⟦X⟧ ⧸ Ideal.span {(P j : 𝒪⟦X⟧) ^ f j})
        (iwaBaseOmega 𝒪 ℓ n)) ≤ Module.length 𝒪 (iwaBaseModQuot E (iwaBaseOmega 𝒪 ℓ n)) := by
      rw [hE_decomp n]
      exact le_trans (Finset.single_le_sum (f := fun k : Fin n₂ ↦ Module.length 𝒪
        (iwaBaseModQuot (𝒪⟦X⟧ ⧸ Ideal.span {(P k : 𝒪⟦X⟧) ^ f k}) (iwaBaseOmega 𝒪 ℓ n)))
        (fun _ _ ↦ bot_le) (Finset.mem_univ j)) le_add_self
    exact lt_of_le_of_lt hle (hE_fin n)
  have hPj_inj : ∀ (j : Fin n₂) (n : ℕ), Function.Injective
      (LinearMap.lsmul 𝒪⟦X⟧ (𝒪⟦X⟧ ⧸ Ideal.span {(P j : 𝒪⟦X⟧) ^ f j}) (iwaBaseOmega 𝒪 ℓ n)) :=
    fun j n ↦ iwaBase_inj_of_prime_not_dvd
      ((weierPrep_prime_classification hℓ_irr).2.1 (P j) (hP_spec j).1 (hP_spec j).2.1)
      (iwaBase_not_dvd_of_finite_quot (hP_spec j).1 (hP_spec j).2.2 (hf_pos j) (hPj_fin j n)) (f j)
  have hCi_inj : ∀ (i : Fin n₁) (n : ℕ), Function.Injective
      (LinearMap.lsmul 𝒪⟦X⟧ (𝒪⟦X⟧ ⧸ Ideal.span {PowerSeries.C (ℓ : 𝒪) ^ e i})
        (iwaBaseOmega 𝒪 ℓ n)) := fun i n ↦ by
    refine iwaBase_inj_of_prime_not_dvd (weierPrep_prime_classification hℓ_irr).1
      (fun hdvd ↦ ?_) (e i)
    obtain ⟨q, hq⟩ := hdvd
    have hμ0 := (iwaBase_omegaPoly_distinguished hℓ hℓ_irr n).2.2.2.1
    rw [hq, (weierPrep_invariants_mul _ _).1] at hμ0
    have hC1 : weierPrepMuVal (PowerSeries.C (ℓ : 𝒪)) = 1 := by
      simpa using ((weierPrep_invariants_basic hℓ_irr).2.2.1 1).1
    rw [hC1] at hμ0
    have : (1 : ℕ∞) ≤ (0 : ℕ∞) := hμ0 ▸ le_self_add
    exact absurd this (by decide)
  have hE_inj : ∀ n : ℕ, Function.Injective (LinearMap.lsmul 𝒪⟦X⟧ E (iwaBaseOmega 𝒪 ℓ n)) :=
    fun n x y hxy ↦ Prod.ext
      (funext fun i ↦ hCi_inj i n (congr_fun (congr_arg Prod.fst hxy) i))
      (funext fun j ↦ hPj_inj j n (congr_fun (congr_arg Prod.snd hxy) j))
  obtain ⟨kA, hkA⟩ := (lamBase_pseudoNull_tfae (𝒪 := 𝒪) (M := LinearMap.ker ψ)).1.mp hψ_pi.1
  have hA_fin : Module.length 𝒪 (LinearMap.ker ψ) < ⊤ :=
    (lamBase_pseudoNull_tfae (𝒪 := 𝒪) (M := LinearMap.ker ψ)).2.2.2.1.mp hψ_pi.1
  let dJ : Fin n₂ → ℕ := fun j ↦ f j * (P j).natDegree
  let N₀ : ℕ := max kA ((Finset.univ.sup dJ) + 1)
  have hQj_dist : ∀ j : Fin n₂, (P j ^ f j).IsDistinguishedAt (maximalIdeal 𝒪) ∧
      (P j ^ f j).natDegree = dJ j := fun j ↦
    (weierPrep_isDistinguished_constructors (𝒪 := 𝒪)).2.2.2.2.1 (P j) (f j) (hP_spec j).1
  have hPj_step : ∀ (j : Fin n₂) (n : ℕ), N₀ ≤ n →
      Module.length 𝒪 (iwaBaseModQuot (𝒪⟦X⟧ ⧸ Ideal.span {(P j : 𝒪⟦X⟧) ^ f j})
          (iwaBaseOmega 𝒪 ℓ (n + 1))) =
        Module.length 𝒪 (iwaBaseModQuot (𝒪⟦X⟧ ⧸ Ideal.span {(P j : 𝒪⟦X⟧) ^ f j})
          (iwaBaseOmega 𝒪 ℓ n)) + (dJ j : ℕ∞) := fun j n hn ↦ by
    have hcoe : ((P j ^ f j : 𝒪[X]) : 𝒪⟦X⟧) = (P j : 𝒪⟦X⟧) ^ f j := Polynomial.coe_pow _
    have hstep := (iwaBase_length_quot_distinguished_omega hℓ hℓ_irr (hQj_dist j).1 (fun m ↦ by
      rw [hcoe]; exact hPj_inj j m)).2 n (by
      rw [(hQj_dist j).2]
      exact le_trans (Nat.add_le_add_right (Finset.le_sup (f := dJ) (Finset.mem_univ j)) 1)
        (le_trans (le_max_right _ _) hn))
    rw [hcoe, (hQj_dist j).2] at hstep; exact hstep
  have hPj_lin : ∀ (j : Fin n₂) (n : ℕ), N₀ ≤ n →
      Module.length 𝒪 (iwaBaseModQuot (𝒪⟦X⟧ ⧸ Ideal.span {(P j : 𝒪⟦X⟧) ^ f j})
          (iwaBaseOmega 𝒪 ℓ n)) =
        Module.length 𝒪 (iwaBaseModQuot (𝒪⟦X⟧ ⧸ Ideal.span {(P j : 𝒪⟦X⟧) ^ f j})
          (iwaBaseOmega 𝒪 ℓ N₀)) + ((dJ j * (n - N₀) : ℕ) : ℕ∞) := fun j n hn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← add_assoc, hPj_step j (N₀ + k) (Nat.le_add_right N₀ k), ih (Nat.le_add_right N₀ k)]
      have h1 : N₀ + k - N₀ = k := Nat.add_sub_cancel_left N₀ k
      have h2 : N₀ + k + 1 - N₀ = k + 1 := by omega
      rw [h1, h2, add_assoc, ← Nat.cast_add, mul_add, mul_one]
  let cP : ℕ := (∑ j : Fin n₂,
    Module.length 𝒪 (iwaBaseModQuot (𝒪⟦X⟧ ⧸ Ideal.span {(P j : 𝒪⟦X⟧) ^ f j})
      (iwaBaseOmega 𝒪 ℓ N₀))).toNat
  let cA : ℕ := (Module.length 𝒪 (LinearMap.ker ψ)).toNat
  let ν : ℤ := (cP : ℤ) + (cA : ℤ) - (charPoly.natDegree : ℤ) * (N₀ : ℤ)
  refine ⟨N₀, ν, fun n hn ↦ ⟨hfin n, ?_⟩⟩
  have hM_eq := (iwaBase_pseudoIso_length_eq ψ hψ_pi (iwaBaseOmega 𝒪 ℓ n)).1 (hE_inj n)
  have hA_ann : LinearMap.ker ((LinearMap.lsmul 𝒪⟦X⟧ (LinearMap.ker ψ)
      (iwaBaseOmega 𝒪 ℓ n)).restrictScalars 𝒪) = ⊤ := by
    rw [eq_top_iff]; intro a _
    have hmem : iwaBaseOmega 𝒪 ℓ n ∈ maximalIdeal 𝒪⟦X⟧ ^ kA :=
      Ideal.pow_le_pow_right (by omega : kA ≤ n + 1) (iwaBase_omega_succ_and_nu hℓ hℓ_irr n).2.2
    exact (Module.mem_annihilator.mp (hkA hmem)) a
  have hA_len : Module.length 𝒪
      (LinearMap.ker ((LinearMap.lsmul 𝒪⟦X⟧ (LinearMap.ker ψ)
        (iwaBaseOmega 𝒪 ℓ n)).restrictScalars 𝒪)) = (cA : ℕ∞) := by
    rw [hA_ann, Module.length_top, ENat.natCast_toNat hA_fin.ne]
  have hPart1 : (∑ i : Fin n₁, Module.length 𝒪
      (iwaBaseModQuot (𝒪⟦X⟧ ⧸ Ideal.span {PowerSeries.C (ℓ : 𝒪) ^ e i}) (iwaBaseOmega 𝒪 ℓ n))) =
      ((μ * ℓ ^ n : ℕ) : ℕ∞) := by
    rw [Finset.sum_congr rfl fun i _ ↦
        iwaBase_length_quot_pow_uniformizer_omega hℓ hℓ_irr (e i) n,
      ← Nat.cast_sum, ← Finset.sum_mul, hμ_eq]
  have hPart2_fin : (∑ j : Fin n₂, Module.length 𝒪
      (iwaBaseModQuot (𝒪⟦X⟧ ⧸ Ideal.span {(P j : 𝒪⟦X⟧) ^ f j}) (iwaBaseOmega 𝒪 ℓ N₀))) ≠ ⊤ :=
    (WithTop.sum_lt_top.mpr fun j _ ↦ hPj_fin j N₀).ne
  have hPart2 : (∑ j : Fin n₂, Module.length 𝒪
      (iwaBaseModQuot (𝒪⟦X⟧ ⧸ Ideal.span {(P j : 𝒪⟦X⟧) ^ f j}) (iwaBaseOmega 𝒪 ℓ n))) =
      ((cP + charPoly.natDegree * (n - N₀) : ℕ) : ℕ∞) := by
    rw [Finset.sum_congr rfl fun j _ ↦ hPj_lin j n hn, Finset.sum_add_distrib, ← Nat.cast_sum,
      ← Finset.sum_mul, hlam_eq, Nat.cast_add, ENat.natCast_toNat hPart2_fin]
  have hTotal : Module.length 𝒪 (iwaBaseModQuot M (iwaBaseOmega 𝒪 ℓ n)) =
      ((μ * ℓ ^ n + (cP + charPoly.natDegree * (n - N₀)) + cA : ℕ) : ℕ∞) := by
    rw [hM_eq, hE_decomp n, hPart1, hPart2, hA_len]; norm_cast
  rw [hTotal, ENat.toNat_natCast]
  push_cast
  have hsub : ((n - N₀ : ℕ) : ℤ) = (n : ℤ) - (N₀ : ℤ) := Nat.cast_sub hn
  rw [hsub]; dsimp only [ν]; ring

omit [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [IsAdicComplete (maximalIdeal 𝒪) 𝒪] in
private lemma iwaInv_finite_of_length_lt_top {N : Type*} [AddCommGroup N] [Module 𝒪 N]
    (hlt : Module.length 𝒪 N < ⊤) : Module.Finite 𝒪 N := by
  have _ : IsNoetherian 𝒪 N :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (Module.length_ne_top_iff.mp hlt.ne)).1
  exact Module.finite_def.mpr (IsNoetherian.noetherian ⊤)

omit [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [IsAdicComplete (maximalIdeal 𝒪) 𝒪] in
private lemma iwaInv_finite_of_exact_ker_range {M N : Type*} [AddCommGroup M] [Module 𝒪 M]
    [AddCommGroup N] [Module 𝒪 N] (f : M →ₗ[𝒪] N)
    [Module.Finite 𝒪 (LinearMap.ker f)] [Module.Finite 𝒪 (LinearMap.range f)] :
    Module.Finite 𝒪 M := by
  let _ := Classical.decEq M
  obtain ⟨s₁, hs₁⟩ := Module.Finite.fg_top (R := 𝒪) (M := LinearMap.ker f)
  obtain ⟨s₂, hs₂⟩ := Module.Finite.fg_top (R := 𝒪) (M := LinearMap.range f)
  choose g hg using fun y (_ : y ∈ s₂) ↦ (y.2 : ∃ x : M, f x = y.1)
  let S : Finset M := s₁.image Subtype.val ∪ s₂.attach.image (fun y ↦ g y.1 y.2)
  refine Module.finite_def.mpr (Submodule.fg_def.mpr ⟨(S : Set M), S.finite_toSet,
    eq_top_iff.mpr fun x _ ↦ ?_⟩)
  have hfx : (⟨f x, ⟨x, rfl⟩⟩ : LinearMap.range f) ∈ Submodule.span 𝒪 (s₂ : Set _) :=
    hs₂.symm ▸ Submodule.mem_top
  have hex : ∀ y : LinearMap.range f, y ∈ Submodule.span 𝒪 (s₂ : Set _) →
      ∃ w ∈ Submodule.span 𝒪 (S : Set M), f w = y.1 := by
    intro y hy
    refine Submodule.span_induction (fun z hz ↦ ⟨g z hz, Submodule.subset_span (by
        simp only [S, Finset.coe_union, Set.mem_union, Finset.coe_image, Set.mem_image]
        exact Or.inr ⟨⟨z, hz⟩, Finset.mem_attach _ _, rfl⟩), hg z hz⟩)
      ⟨0, Submodule.zero_mem _, map_zero f⟩
      (fun _ _ _ _ ⟨w₁, hw₁, h1⟩ ⟨w₂, hw₂, h2⟩ ↦ ⟨w₁ + w₂, add_mem hw₁ hw₂, by
        rw [map_add, h1, h2]; rfl⟩)
      (fun r _ _ ⟨w, hw, h1⟩ ↦ ⟨r • w, Submodule.smul_mem _ r hw, by rw [map_smul, h1]; rfl⟩) hy
  obtain ⟨w, hw, hfw⟩ := hex ⟨f x, ⟨x, rfl⟩⟩ hfx
  have hdiff : (⟨x - w, by rw [LinearMap.mem_ker, map_sub, hfw, sub_self]⟩ : LinearMap.ker f) ∈
      Submodule.span 𝒪 (s₁ : Set _) := hs₁.symm ▸ Submodule.mem_top
  have hdiffS : x - w ∈ Submodule.span 𝒪 (S : Set M) := by
    have h1 := Submodule.apply_mem_span_image_of_mem_span (LinearMap.ker f).subtype hdiff
    exact Submodule.span_mono (by
      simp only [S, Finset.coe_union, Finset.coe_image]; exact Set.subset_union_left) h1
  simpa using add_mem hdiffS hw

private lemma iwaInv_not_finite_quot_uniformizer {ℓ : ℕ} (hℓ : Nat.Prime ℓ)
    (hℓ_irr : Irreducible (ℓ : 𝒪)) :
    ¬ Module.Finite 𝒪 (𝒪⟦X⟧ ⧸ Ideal.span {PowerSeries.C (ℓ : 𝒪)}) := by
  intro hfin
  let Q1 := 𝒪⟦X⟧ ⧸ Ideal.span {PowerSeries.C (ℓ : 𝒪)}
  let _ := Classical.decEq Q1
  have hkill : ∀ q : Q1, (ℓ : 𝒪) • q = 0 := fun q ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [← algebraMap_smul 𝒪⟦X⟧ (ℓ : 𝒪)]
    change Ideal.Quotient.mk _ (PowerSeries.C (ℓ : 𝒪) * r) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right r _ (Ideal.subset_span rfl)
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := 𝒪) (M := Q1)
  let liftQ1 (q : Q1) : (𝒪 ⧸ Ideal.span {(ℓ : 𝒪)}) →ₗ[𝒪] Q1 :=
    Submodule.liftQ (Ideal.span {(ℓ : 𝒪)}) (LinearMap.toSpanSingleton 𝒪 Q1 q) (by
      rw [Ideal.span_singleton_le_iff_mem, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      exact hkill q)
  let π : (s → 𝒪 ⧸ Ideal.span {(ℓ : 𝒪)}) →ₗ[𝒪] Q1 :=
    ∑ x : s, (liftQ1 x.1).comp (LinearMap.proj x)
  have hπ_surj : Function.Surjective π := fun y ↦ by
    have hy : y ∈ Submodule.span 𝒪 (s : Set Q1) := hs.symm ▸ Submodule.mem_top
    refine Submodule.span_induction (fun z hz ↦ ⟨Pi.single ⟨z, hz⟩ 1, ?_⟩)
      ⟨0, map_zero π⟩ (fun _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a + b, by rw [map_add, ha, hb]⟩)
      (fun r _ _ ⟨a, ha⟩ ↦ ⟨r • a, by rw [map_smul, ha]⟩) hy
    simp only [π, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rw [Finset.sum_eq_single (⟨z, hz⟩ : s)
      (fun b _ hb ↦ by rw [Pi.single_eq_of_ne hb, map_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h), Pi.single_eq_same]
    change liftQ1 z (Submodule.Quotient.mk (1 : 𝒪)) = z
    rw [Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, one_smul]
  have hdom_len : Module.length 𝒪 (s → 𝒪 ⧸ Ideal.span {(ℓ : 𝒪)}) < ⊤ := by
    rw [Module.length_pi_of_fintype]
    refine WithTop.sum_lt_top.mpr fun _ _ ↦ ?_
    rw [weierPrep_length_quotient_span_singleton, addVal_uniformizer hℓ_irr]
    exact ENat.natCast_lt_top 1
  have hQ1_len_fin : Module.length 𝒪 Q1 < ⊤ :=
    lt_of_le_of_lt (Module.length_le_of_surjective π hπ_surj) hdom_len
  let m := (Module.length 𝒪 Q1).toNat + 1
  have hk : Module.length 𝒪 Q1 < ((ℓ ^ m : ℕ) : ℕ∞) := by
    rw [← ENat.natCast_toNat hQ1_len_fin.ne]
    exact_mod_cast lt_of_lt_of_le (Nat.lt_succ_self _)
      (le_trans (Nat.le_of_lt (Nat.lt_two_pow_self (n := m))) (Nat.pow_le_pow_left hℓ.two_le m))
  have hge : ((1 * ℓ ^ m : ℕ) : ℕ∞) ≤ Module.length 𝒪 Q1 := by
    have hlen_m : Module.length 𝒪 (iwaBaseModQuot Q1 (iwaBaseOmega 𝒪 ℓ m)) =
        ((1 * ℓ ^ m : ℕ) : ℕ∞) := by
      have h := iwaBase_length_quot_pow_uniformizer_omega hℓ hℓ_irr 1 m
      rwa [pow_one] at h
    rw [← hlen_m]
    let f : Q1 →ₗ[𝒪] iwaBaseModQuot Q1 (iwaBaseOmega 𝒪 ℓ m) :=
      { toFun := Submodule.Quotient.mk
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact Module.length_le_of_surjective f (Submodule.Quotient.mk_surjective _)
  rw [one_mul] at hge
  exact absurd (lt_of_le_of_lt hge hk) (lt_irrefl _)

/-- **Finite-Level Stabilization under $\mu = 0$**:
for a prime uniformizer $\ell$ of $\mathcal{O}$ and a finitely generated torsion $\Lambda$-module
$M$ with $\mathrm{char}_{\Lambda}(M) = (\ell^{\mu} \cdot f_{M}(T))$ ($f_{M}$ distinguished):
1. $M$ is finitely generated over $\mathcal{O}$ if and only if $\mu = 0$;
2. when $\mu = 0$ and $\mathrm{length}_{\mathcal{O}}(M / \omega_{n} M) < \top$ for all $n$, the
   successive increments stabilize at a finite level $N$:
   $\mathrm{length}_{\mathcal{O}}(M / \omega_{n+1} M) =
   \mathrm{length}_{\mathcal{O}}(M / \omega_{n} M) + \deg f_{M}$ for all $n \ge N$;
3. when $\mu = 0$ and $\deg f_{M} = 0$, the lengths themselves stabilize to a finite constant
   $c \in \mathbb{N}$ for all $n \ge N$. -/
theorem iwaInv_stabilization_mu_zero {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hℓ_irr : Irreducible (ℓ : 𝒪))
    {M : Type*} [AddCommGroup M] [Module 𝒪⟦X⟧ M] [Module 𝒪 M] [IsScalarTower 𝒪 𝒪⟦X⟧ M]
    [Module.Finite 𝒪⟦X⟧ M] (hM : Module.IsTorsion 𝒪⟦X⟧ M)
    {μ : ℕ} {charPoly : 𝒪[X]} (hP : charPoly.IsDistinguishedAt (maximalIdeal 𝒪))
    (hchar : lamBaseCharIdeal (𝒪 := 𝒪) M =
      Ideal.span {PowerSeries.C ((ℓ : 𝒪) ^ μ) * (charPoly : 𝒪⟦X⟧)}) :
    (Module.Finite 𝒪 M ↔ μ = 0) ∧
    (μ = 0 → (∀ n : ℕ, Module.length 𝒪 (iwaBaseModQuot M (iwaBaseOmega 𝒪 ℓ n)) < ⊤) →
      ∃ N : ℕ, ∀ n ≥ N,
        Module.length 𝒪 (iwaBaseModQuot M (iwaBaseOmega 𝒪 ℓ (n + 1))) =
          Module.length 𝒪 (iwaBaseModQuot M (iwaBaseOmega 𝒪 ℓ n)) + (charPoly.natDegree : ℕ∞)) ∧
    (μ = 0 → charPoly.natDegree = 0 →
      ∃ (N c : ℕ), ∀ n ≥ N,
        Module.length 𝒪 (iwaBaseModQuot M (iwaBaseOmega 𝒪 ℓ n)) = (c : ℕ∞)) := by
  obtain ⟨n₁, n₂, e, P, f, he_pos, hP_spec, _, ⟨φ, hφ_pi⟩, ⟨ψ, hψ_pi, _⟩, hcharE⟩ :=
    lamTors_structure_theorem hℓ_irr hM
  let E := lamTorsElemMod (ℓ : 𝒪) e P f
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp (hchar.symm.trans hcharE)
  have hinvE := lamTors_elemMod_charIdeal hℓ_irr e P (fun j ↦ (hP_spec j).1) f
  have hμ_eq : ∑ i, e i = μ := by
    have h1 := congr_arg weierPrepMuVal hu
    have hu0 := (((weierPrep_invariants_basic hℓ_irr).2.1 _).mp u.isUnit).1
    have hC := ((weierPrep_invariants_basic hℓ_irr).2.2.1 μ).1
    have hD := ((weierPrep_invariants_basic hℓ_irr).2.2.2 _ hP).1
    rw [(weierPrep_invariants_mul _ _).1, (weierPrep_invariants_mul _ _).1, hu0, hC, hD,
      add_zero, add_zero, hinvE.2.1] at h1
    exact_mod_cast h1.symm
  have hfin_iff : Module.Finite 𝒪 M ↔ μ = 0 := by
    constructor
    · intro hMfin
      by_contra hμ0
      have hn1_pos : 0 < n₁ := by
        by_contra h0
        have hn10 : n₁ = 0 := by omega
        subst hn10; simp at hμ_eq; exact hμ0 hμ_eq.symm
      have _ : Module.Finite 𝒪 (LinearMap.ker (φ.restrictScalars 𝒪)) :=
        iwaInv_finite_of_length_lt_top
          ((lamBase_pseudoNull_tfae (𝒪 := 𝒪) (M := LinearMap.ker φ)).2.2.2.1.mp hφ_pi.1)
      have _ : Module.Finite 𝒪 (LinearMap.range (φ.restrictScalars 𝒪)) :=
        Module.finite_def.mpr (IsNoetherian.noetherian _)
      have hE_fin : Module.Finite 𝒪 E := iwaInv_finite_of_exact_ker_range (φ.restrictScalars 𝒪)
      let i0 : Fin n₁ := ⟨0, hn1_pos⟩
      let Q1 := 𝒪⟦X⟧ ⧸ Ideal.span {PowerSeries.C (ℓ : 𝒪)}
      have hle : Ideal.span {PowerSeries.C (ℓ : 𝒪) ^ e i0} ≤
          Ideal.span {PowerSeries.C (ℓ : 𝒪)} :=
        Ideal.span_singleton_le_span_singleton.mpr (dvd_pow_self _ (by have := he_pos i0; omega))
      let surj : E →ₗ[𝒪] Q1 :=
        ((Submodule.factor hle).comp
          ((LinearMap.proj i0).comp (LinearMap.fst 𝒪⟦X⟧ _ _))).restrictScalars 𝒪
      have hsurj : Function.Surjective surj := fun q ↦ by
        obtain ⟨a, ha⟩ := Submodule.factor_surjective hle q
        let v : ∀ i : Fin n₁, 𝒪⟦X⟧ ⧸ Ideal.span {PowerSeries.C (ℓ : 𝒪) ^ e i} := Pi.single i0 a
        refine ⟨(v, 0), ?_⟩
        change Submodule.factor hle (v i0) = q
        simp only [v, Pi.single_eq_same, ha]
      exact iwaInv_not_finite_quot_uniformizer hℓ hℓ_irr (Module.Finite.of_surjective surj hsurj)
    · intro hμ0
      have hn10 : n₁ = 0 := by
        by_contra hne
        have h1 : 1 ≤ ∑ i : Fin n₁, e i :=
          le_trans (he_pos ⟨0, Nat.pos_of_ne_zero hne⟩)
            (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _))
        omega
      have _ : Module.Finite 𝒪 E := by
        have _ : Module.Finite 𝒪
            (∀ i : Fin n₁, 𝒪⟦X⟧ ⧸ Ideal.span {PowerSeries.C (ℓ : 𝒪) ^ e i}) := by
          subst hn10; infer_instance
        have _ : ∀ j : Fin n₂, Module.Finite 𝒪 (𝒪⟦X⟧ ⧸ Ideal.span {(P j : 𝒪⟦X⟧) ^ f j}) :=
          fun j ↦ by
            have hdist := (weierPrep_isDistinguished_constructors (𝒪 := 𝒪)).2.2.2.2.1
              (P j) (f j) (hP_spec j).1
            have hcoe : ((P j ^ f j : 𝒪[X]) : 𝒪⟦X⟧) = (P j : 𝒪⟦X⟧) ^ f j :=
              Polynomial.coe_pow _
            rw [← hcoe]; exact (weierPrep_quotient_distinguished_free_rank hdist.1).1
        have _ : Module.Finite 𝒪 (∀ j : Fin n₂, 𝒪⟦X⟧ ⧸ Ideal.span {(P j : 𝒪⟦X⟧) ^ f j}) :=
          Module.Finite.pi
        exact inferInstance
      have _ : Module.Finite 𝒪 (LinearMap.ker (ψ.restrictScalars 𝒪)) :=
        iwaInv_finite_of_length_lt_top
          ((lamBase_pseudoNull_tfae (𝒪 := 𝒪) (M := LinearMap.ker ψ)).2.2.2.1.mp hψ_pi.1)
      have _ : Module.Finite 𝒪 (LinearMap.range (ψ.restrictScalars 𝒪)) :=
        Module.finite_def.mpr (IsNoetherian.noetherian _)
      exact iwaInv_finite_of_exact_ker_range (ψ.restrictScalars 𝒪)
  refine ⟨hfin_iff, fun hμ0 hfin ↦ ?_, fun hμ0 hdeg0 ↦ ?_⟩
  · obtain ⟨N, ν, hN⟩ := iwaInv_growth_formula hℓ hℓ_irr hM hP hchar hfin
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 := hN n hn
    have h2 := hN (n + 1) (Nat.le_succ_of_le hn)
    rw [hμ0, Nat.cast_zero, zero_mul, zero_add] at h1 h2
    have hnat : (Module.length 𝒪 (iwaBaseModQuot M (iwaBaseOmega 𝒪 ℓ (n + 1)))).toNat =
        (Module.length 𝒪 (iwaBaseModQuot M (iwaBaseOmega 𝒪 ℓ n))).toNat + charPoly.natDegree := by
      have hz : ((Module.length 𝒪 (iwaBaseModQuot M (iwaBaseOmega 𝒪 ℓ (n + 1)))).toNat : ℤ) =
          ((Module.length 𝒪 (iwaBaseModQuot M (iwaBaseOmega 𝒪 ℓ n))).toNat : ℤ) +
            (charPoly.natDegree : ℤ) := by
        rw [h2.2, h1.2]; push_cast; ring
      exact_mod_cast hz
    rw [← ENat.natCast_toNat h2.1.ne, ← ENat.natCast_toNat h1.1.ne, hnat, Nat.cast_add]
  · have hP1 : charPoly = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP.monic hdeg0
    have htop : lamBaseCharIdeal (𝒪 := 𝒪) M = ⊤ := by
      rw [hchar, hμ0, pow_zero, map_one, hP1, Polynomial.coe_one, mul_one, Ideal.span_singleton_one]
    have hM_pn : lamBaseIsPseudoNull (𝒪 := 𝒪) M := by
      rw [(lamBase_pseudoNull_tfae (𝒪 := 𝒪) (M := M)).2.1]
      intro p _ hp
      by_contra hns
      have hpos : 0 < lamBaseLocalExp (𝒪 := 𝒪) p M :=
        pos_iff_ne_zero.mpr (fun h0 ↦ hns (Module.length_eq_zero_iff.mp h0))
      obtain ⟨hfin_exp, hsupp⟩ := lamBase_localExp_finite_and_support (𝒪 := 𝒪) hM
      have he_pos : 1 ≤ (lamBaseLocalExp (𝒪 := 𝒪) p M).toNat := by
        have h1 : (1 : ℕ∞) ≤ lamBaseLocalExp (𝒪 := 𝒪) p M := Order.one_le_iff_pos.mpr hpos
        rw [← ENat.natCast_toNat (hfin_exp p hp).ne] at h1; exact_mod_cast h1
      have hfac_le : lamBaseCharIdeal (𝒪 := 𝒪) M ≤ p := by
        have hprod : lamBaseCharIdeal (𝒪 := 𝒪) M =
            ∏ q ∈ insert p hsupp.toFinset, lamBaseCharFactor (𝒪 := 𝒪) M q :=
          finprod_eq_prod_of_mulSupport_subset _ fun q hq ↦
            Finset.mem_insert_of_mem ((Set.Finite.mem_toFinset hsupp).mpr hq)
        obtain ⟨w, hw⟩ := Finset.dvd_prod_of_mem (lamBaseCharFactor (𝒪 := 𝒪) M)
          (Finset.mem_insert_self p hsupp.toFinset)
        rw [hprod, hw, lamBase_charFactor_of_height_one p hp]
        exact Ideal.mul_le_left.trans (Ideal.pow_le_self (Nat.pos_iff_ne_zero.mp he_pos))
      rw [htop] at hfac_le
      exact ‹p.IsPrime›.ne_top (top_unique hfac_le)
    obtain ⟨k, hk⟩ := (lamBase_pseudoNull_tfae (𝒪 := 𝒪) (M := M)).1.mp hM_pn
    have hM_len : Module.length 𝒪 M < ⊤ :=
      (lamBase_pseudoNull_tfae (𝒪 := 𝒪) (M := M)).2.2.2.1.mp hM_pn
    refine ⟨k, (Module.length 𝒪 M).toNat, fun n hn ↦ ?_⟩
    have hbot : iwaBaseOmega 𝒪 ℓ n • (⊤ : Submodule 𝒪⟦X⟧ M) = ⊥ := by
      rw [eq_bot_iff]; intro x hx
      rw [Submodule.mem_smul_pointwise_iff_exists] at hx
      obtain ⟨y, _, rfl⟩ := hx
      have hmem : iwaBaseOmega 𝒪 ℓ n ∈ maximalIdeal 𝒪⟦X⟧ ^ k :=
        Ideal.pow_le_pow_right (by omega : k ≤ n + 1) (iwaBase_omega_succ_and_nu hℓ hℓ_irr n).2.2
      exact (Module.mem_annihilator.mp (hk hmem)) y
    rw [(Submodule.quotEquivOfEqBot _ hbot).restrictScalars 𝒪 |>.length_eq,
      ENat.natCast_toNat hM_len.ne]

/-! ### 2. Specialization Length Control and Non-Trivial-Zero Criterion -/

/-- **Specialization Length Control and Non-Trivial-Zero Finite Specialization Criterion**:
let $\varpi$ be a uniformizer of $\mathcal{O}$, $t_{0} \in \mathfrak{m}_{\mathcal{O}}$, and $M$
a finitely generated torsion $\Lambda$-module with
$\mathrm{char}_{\Lambda}(M) = (\varpi^{\mu} \cdot f_{M}(T))$ for a distinguished polynomial
$f_{M} \in \mathcal{O}[T]$. Then:
1. *(Non-trivial-zero finite specialization criterion)*:
   $\mathrm{length}_{\mathcal{O}}(M / (T - t_{0}) M) < \top \iff f_{M}(t_{0}) \ne 0$;
2. *(Exact formula for pseudo-null-free modules)*: if $M$ has no nonzero pseudo-null submodule and
   $f_{M}(t_{0}) \ne 0$, then
   $\mathrm{length}_{\mathcal{O}}(M / (T - t_{0}) M) = \mu + v_{\varpi}(f_{M}(t_{0}))$;
3. *(Exact upper bound under $\mu = 0$)*: if $M$ is pseudo-null-free, $\mu = 0$, and
   $f_{M}(t_{0}) \ne 0$, then
   $\mathrm{length}_{\mathcal{O}}(M / (T - t_{0}) M) \le v_{\varpi}(f_{M}(t_{0}))$;
4. *(General finite-error upper bound)*: if $f_{M}(t_{0}) \ne 0$, then there exists
   $c \in \mathbb{N}$ such that
   $\mathrm{length}_{\mathcal{O}}(M / (T - t_{0}) M) \le \mu + v_{\varpi}(f_{M}(t_{0})) + c$. -/
theorem iwaInv_specialization_length_control {ϖ : 𝒪} (hϖ : Irreducible ϖ)
    {t₀ : 𝒪} (ht₀ : t₀ ∈ maximalIdeal 𝒪)
    {M : Type*} [AddCommGroup M] [Module 𝒪⟦X⟧ M] [Module 𝒪 M] [IsScalarTower 𝒪 𝒪⟦X⟧ M]
    [Module.Finite 𝒪⟦X⟧ M] (hM : Module.IsTorsion 𝒪⟦X⟧ M)
    {μ : ℕ} {charPoly : 𝒪[X]} (hP : charPoly.IsDistinguishedAt (maximalIdeal 𝒪))
    (hchar : lamBaseCharIdeal (𝒪 := 𝒪) M =
      Ideal.span {PowerSeries.C (ϖ ^ μ) * (charPoly : 𝒪⟦X⟧)}) :
    let r : 𝒪⟦X⟧ := PowerSeries.X - PowerSeries.C t₀
    (Module.length 𝒪 (iwaBaseModQuot M r) < ⊤ ↔ charPoly.eval t₀ ≠ 0) ∧
    ((∀ N : Submodule 𝒪⟦X⟧ M, lamBaseIsPseudoNull (𝒪 := 𝒪) N → N = ⊥) →
      charPoly.eval t₀ ≠ 0 →
      Module.length 𝒪 (iwaBaseModQuot M r) = (μ : ℕ∞) + addVal 𝒪 (charPoly.eval t₀)) ∧
    ((∀ N : Submodule 𝒪⟦X⟧ M, lamBaseIsPseudoNull (𝒪 := 𝒪) N → N = ⊥) →
      μ = 0 → charPoly.eval t₀ ≠ 0 →
      Module.length 𝒪 (iwaBaseModQuot M r) ≤ addVal 𝒪 (charPoly.eval t₀)) ∧
    (charPoly.eval t₀ ≠ 0 → ∃ c : ℕ,
      Module.length 𝒪 (iwaBaseModQuot M r) ≤
        (μ : ℕ∞) + addVal 𝒪 (charPoly.eval t₀) + (c : ℕ∞)) := by
  intro r
  obtain ⟨n₁, n₂, e, P, f, _, hP_spec, hf_pos, _, ⟨ψ, hψ_pi, hψ_inj_imp⟩, hcharE⟩ :=
    lamTors_structure_theorem hϖ hM
  let E := lamTorsElemMod ϖ e P f
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp (hchar.symm.trans hcharE)
  have hinvE := lamTors_elemMod_charIdeal hϖ e P (fun j ↦ (hP_spec j).1) f
  have hμ_eq : ∑ i, e i = μ := by
    have h1 := congr_arg weierPrepMuVal hu
    have hu0 := (((weierPrep_invariants_basic hϖ).2.1 _).mp u.isUnit).1
    have hC := ((weierPrep_invariants_basic hϖ).2.2.1 μ).1
    have hD := ((weierPrep_invariants_basic hϖ).2.2.2 _ hP).1
    rw [(weierPrep_invariants_mul _ _).1, (weierPrep_invariants_mul _ _).1, hu0, hC, hD,
      add_zero, add_zero, hinvE.2.1] at h1
    exact_mod_cast h1.symm
  have hP_eq : charPoly = ∏ j, P j ^ f j := by
    have hprod_dist : (∏ j, P j ^ f j).IsDistinguishedAt (maximalIdeal 𝒪) := by
      induction (Finset.univ : Finset (Fin n₂)) using Finset.cons_induction with
      | empty => exact (weierPrep_isDistinguished_constructors (𝒪 := 𝒪)).1
      | cons a s has ih =>
        rw [Finset.prod_cons]
        have ha := (weierPrep_isDistinguished_constructors (𝒪 := 𝒪)).2.2.2.2.1
          (P a) (f a) (hP_spec a).1
        exact ((weierPrep_isDistinguished_constructors (𝒪 := 𝒪)).2.2.2.1 _ _ ha.1 ih).1
    have hcoe : (∏ j, (P j : 𝒪⟦X⟧) ^ f j) = ((∏ j, P j ^ f j : 𝒪[X]) : 𝒪⟦X⟧) := by
      change _ = Polynomial.coeToPowerSeries.ringHom (∏ j, P j ^ f j)
      rw [map_prod]
      exact Finset.prod_congr rfl fun j _ ↦ (Polynomial.coe_pow _).symm
    have hfac1 : (PowerSeries.C (ϖ ^ μ) * (charPoly : 𝒪⟦X⟧)) =
        PowerSeries.C (ϖ ^ μ) * (charPoly : 𝒪⟦X⟧) * ((1 : 𝒪⟦X⟧ˣ) : 𝒪⟦X⟧) := by simp
    have hfac2 : (PowerSeries.C (ϖ ^ μ) * (charPoly : 𝒪⟦X⟧)) =
        PowerSeries.C (ϖ ^ μ) * ((∏ j, P j ^ f j : 𝒪[X]) : 𝒪⟦X⟧) * ((u⁻¹ : 𝒪⟦X⟧ˣ) : 𝒪⟦X⟧) := by
      have hu' : PowerSeries.C (ϖ ^ μ) * (charPoly : 𝒪⟦X⟧) * (u : 𝒪⟦X⟧) =
          PowerSeries.C (ϖ ^ μ) * ((∏ j, P j ^ f j : 𝒪[X]) : 𝒪⟦X⟧) := by
        rw [hμ_eq, hcoe] at hu; exact hu
      calc PowerSeries.C (ϖ ^ μ) * (charPoly : 𝒪⟦X⟧)
          = (PowerSeries.C (ϖ ^ μ) * (charPoly : 𝒪⟦X⟧) * (u : 𝒪⟦X⟧)) * ((u⁻¹ : 𝒪⟦X⟧ˣ) : 𝒪⟦X⟧) := by
            rw [mul_assoc, Units.mul_inv, mul_one]
        _ = PowerSeries.C (ϖ ^ μ) * ((∏ j, P j ^ f j : 𝒪[X]) : 𝒪⟦X⟧) * ((u⁻¹ : 𝒪⟦X⟧ˣ) : 𝒪⟦X⟧) := by
            rw [hu']
    have hne : PowerSeries.C (ϖ ^ μ) * (charPoly : 𝒪⟦X⟧) ≠ 0 :=
      mul_ne_zero (fun h0 ↦ pow_ne_zero μ hϖ.ne_zero
        (by simpa using congr_arg PowerSeries.constantCoeff h0))
        (fun h0 ↦ hP.monic.ne_zero (Polynomial.coe_eq_zero_iff.mp h0))
    obtain ⟨_, _, _, _, _, _, _, hU⟩ := weierPrep_factorization_exists_unique hϖ hne
    have h1 := hU μ charPoly 1 hP hfac1
    have h2 := hU μ (∏ j, P j ^ f j) u⁻¹ hprod_dist hfac2
    exact h1.2.1.trans h2.2.1.symm
  have hE_len : Module.length 𝒪 (iwaBaseModQuot E r) =
      (μ : ℕ∞) + addVal 𝒪 (charPoly.eval t₀) := by
    have eProd := iwaBaseModQuotProdEquiv
      (M := ∀ i : Fin n₁, 𝒪⟦X⟧ ⧸ Ideal.span {PowerSeries.C ϖ ^ e i})
      (N := ∀ j : Fin n₂, 𝒪⟦X⟧ ⧸ Ideal.span {(P j : 𝒪⟦X⟧) ^ f j}) r
    have ePi1 := iwaBaseModQuotPiEquiv
      (fun i : Fin n₁ ↦ 𝒪⟦X⟧ ⧸ Ideal.span {PowerSeries.C ϖ ^ e i}) r
    have ePi2 := iwaBaseModQuotPiEquiv
      (fun j : Fin n₂ ↦ 𝒪⟦X⟧ ⧸ Ideal.span {(P j : 𝒪⟦X⟧) ^ f j}) r
    rw [eProd.length_eq, Module.length_prod, ePi1.length_eq, ePi2.length_eq,
      Module.length_pi_of_fintype, Module.length_pi_of_fintype]
    have h1 : ∀ i : Fin n₁, Module.length 𝒪
        (iwaBaseModQuot (𝒪⟦X⟧ ⧸ Ideal.span {PowerSeries.C ϖ ^ e i}) r) = (e i : ℕ∞) := fun i ↦ by
      rw [(iwaBaseModQuotQuotSpanEquiv (PowerSeries.C ϖ ^ e i) r).length_eq,
        (weierPrep_specialization_length hϖ ht₀).1, map_pow, weierPrep_evalAt_C,
        AddValuation.map_pow, addVal_uniformizer hϖ, nsmul_eq_mul, mul_one]
    have h2 : ∀ j : Fin n₂, Module.length 𝒪
        (iwaBaseModQuot (𝒪⟦X⟧ ⧸ Ideal.span {(P j : 𝒪⟦X⟧) ^ f j}) r) =
          addVal 𝒪 ((P j ^ f j).eval t₀) := fun j ↦ by
      have hcoe : (P j : 𝒪⟦X⟧) ^ f j = ((P j ^ f j : 𝒪[X]) : 𝒪⟦X⟧) := (Polynomial.coe_pow _).symm
      rw [(iwaBaseModQuotQuotSpanEquiv ((P j : 𝒪⟦X⟧) ^ f j) r).length_eq,
        (weierPrep_specialization_length hϖ ht₀).1, hcoe, weierPrep_evalAt_coe]
    rw [Finset.sum_congr rfl fun i _ ↦ h1 i, ← Nat.cast_sum, hμ_eq,
      Finset.sum_congr rfl fun j _ ↦ h2 j, hP_eq, Polynomial.eval_prod]
    congr 1
    induction (Finset.univ : Finset (Fin n₂)) using Finset.cons_induction with
    | empty => simp
    | cons j s hjs ih =>
      rw [Finset.sum_cons, Finset.prod_cons, AddValuation.map_mul, ih]
  have hr_inj_of_ne : charPoly.eval t₀ ≠ 0 → Function.Injective (LinearMap.lsmul 𝒪⟦X⟧ E r) := by
    intro hne
    have hC_ndvd : ¬ (PowerSeries.C ϖ ∣ r) := by
      rintro ⟨q, hq⟩
      have h1 : PowerSeries.coeff 1 r = ϖ * PowerSeries.coeff 1 q := by
        rw [hq, PowerSeries.coeff_C_mul]
      have hr1 : PowerSeries.coeff 1 r = 1 := by simp [r, PowerSeries.coeff_X]
      rw [hr1] at h1
      exact hϖ.not_isUnit (IsUnit.of_mul_eq_one _ h1.symm)
    have hPj_ndvd : ∀ j : Fin n₂, ¬ ((P j : 𝒪⟦X⟧) ∣ r) := fun j ⟨q, hq⟩ ↦ by
      have hev := congr_arg (weierPrepEvalAt ht₀) hq
      rw [map_mul, weierPrep_evalAt_coe] at hev
      have hr0 : weierPrepEvalAt ht₀ r = 0 := by
        simp [r, map_sub, weierPrep_evalAt_X, weierPrep_evalAt_C]
      rw [hr0] at hev
      have hPj0 : (P j).eval t₀ = 0 := by
        rcases mul_eq_zero.mp hev.symm with h0 | hq0
        · exact h0
        · have huq : IsUnit q := by
            have hlin_d := ((weierPrep_isDistinguished_constructors (𝒪 := 𝒪)).2.2.1 t₀ ht₀).1
            have hlin_deg := ((weierPrep_isDistinguished_constructors (𝒪 := 𝒪)).2.2.1 t₀ ht₀).2
            have hinv_r := (weierPrep_invariants_basic hϖ).2.2.2 _ hlin_d
            have hcoe_r : ((Polynomial.X - Polynomial.C t₀ : 𝒪[X]) : 𝒪⟦X⟧) = r := by
              rw [Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C]
            rw [hcoe_r, hlin_deg] at hinv_r
            have hinv_P := (weierPrep_invariants_basic hϖ).2.2.2 _ (hP_spec j).1
            have hμq : weierPrepMuVal q = 0 := by
              have h1 := congr_arg weierPrepMuVal hq
              rw [(weierPrep_invariants_mul _ _).1, hinv_r.1, hinv_P.1, zero_add] at h1
              exact h1.symm
            have hlamq : weierPrepLambdaVal q = 0 := by
              have h1 := congr_arg weierPrepLambdaVal hq
              rw [(weierPrep_invariants_mul _ _).2, hinv_r.2, hinv_P.2] at h1
              have hpos := (hP_spec j).2.2
              cases hq_val : weierPrepLambdaVal q with
              | top => rw [hq_val, add_top] at h1; exact absurd h1 (by decide)
              | coe m =>
                rw [hq_val, ← Nat.cast_add] at h1
                have hm : (P j).natDegree + m = 1 := by exact_mod_cast h1.symm
                have : m = 0 := by omega
                rw [this]; rfl
            exact ((weierPrep_invariants_basic hϖ).2.1 q).mpr ⟨hμq, hlamq⟩
          have hu_ev : IsUnit (weierPrepEvalAt ht₀ q) :=
            (weierPrep_evalAt_spec ht₀).2.2.2.2.2 q huq
          exact absurd (hq0 ▸ hu_ev) not_isUnit_zero
      apply hne
      rw [hP_eq, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [Polynomial.eval_pow, hPj0,
        zero_pow (by have := hf_pos j; omega)])
    intro x y hxy
    exact Prod.ext
      (funext fun i ↦ iwaBase_inj_of_prime_not_dvd (weierPrep_prime_classification hϖ).1 hC_ndvd
        (e i) (congr_fun (congr_arg Prod.fst hxy) i))
      (funext fun j ↦ iwaBase_inj_of_prime_not_dvd
        ((weierPrep_prime_classification hϖ).2.1 (P j) (hP_spec j).1 (hP_spec j).2.1)
        (hPj_ndvd j) (f j) (congr_fun (congr_arg Prod.snd hxy) j))
  have hA_fin : Module.length 𝒪 (LinearMap.ker ψ) < ⊤ :=
    (lamBase_pseudoNull_tfae (𝒪 := 𝒪) (M := LinearMap.ker ψ)).2.2.2.1.mp hψ_pi.1
  have hA_ker_le : Module.length 𝒪
      (LinearMap.ker ((LinearMap.lsmul 𝒪⟦X⟧ (LinearMap.ker ψ) r).restrictScalars 𝒪)) ≤
        Module.length 𝒪 (LinearMap.ker ψ) := by
    let fA := (LinearMap.lsmul 𝒪⟦X⟧ (LinearMap.ker ψ) r).restrictScalars 𝒪
    have h1 : Module.length 𝒪 (LinearMap.ker ψ) =
        Module.length 𝒪 (LinearMap.ker fA) + Module.length 𝒪 (LinearMap.range fA) :=
      Module.length_eq_add_of_exact (LinearMap.ker fA).subtype (LinearMap.rangeRestrict fA)
        (Submodule.subtype_injective _) (LinearMap.surjective_rangeRestrict fA)
        (LinearMap.exact_iff.mpr (by ext x; simp))
    exact h1 ▸ le_self_add
  have hiff : Module.length 𝒪 (iwaBaseModQuot M r) < ⊤ ↔ charPoly.eval t₀ ≠ 0 := by
    constructor
    · intro hfin_M
      have hfin_E := (iwaBase_pseudoIso_length_eq ψ hψ_pi r).2 hfin_M
      rw [hE_len] at hfin_E
      exact fun h0 ↦ hfin_E.ne (by rw [h0, addVal_zero, add_top])
    · intro hne
      rw [(iwaBase_pseudoIso_length_eq ψ hψ_pi r).1 (hr_inj_of_ne hne), hE_len]
      have hv_lt : addVal 𝒪 (charPoly.eval t₀) < ⊤ :=
        lt_top_iff_ne_top.mpr (fun h0 ↦ hne (addVal_eq_top_iff.mp h0))
      exact WithTop.add_lt_top.mpr
        ⟨WithTop.add_lt_top.mpr ⟨ENat.natCast_lt_top μ, hv_lt⟩, lt_of_le_of_lt hA_ker_le hA_fin⟩
  have hpnfree_eq : (∀ N : Submodule 𝒪⟦X⟧ M, lamBaseIsPseudoNull (𝒪 := 𝒪) N → N = ⊥) →
      charPoly.eval t₀ ≠ 0 →
      Module.length 𝒪 (iwaBaseModQuot M r) = (μ : ℕ∞) + addVal 𝒪 (charPoly.eval t₀) := by
    intro hpnf hne
    have hker_bot : LinearMap.ker ψ = ⊥ := LinearMap.ker_eq_bot.mpr (hψ_inj_imp hpnf)
    have _ : Subsingleton (LinearMap.ker ψ) := by rw [hker_bot]; infer_instance
    have h0 : Module.length 𝒪
        (LinearMap.ker ((LinearMap.lsmul 𝒪⟦X⟧ (LinearMap.ker ψ) r).restrictScalars 𝒪)) = 0 :=
      Module.length_eq_zero
    rw [(iwaBase_pseudoIso_length_eq ψ hψ_pi r).1 (hr_inj_of_ne hne), hE_len, h0, add_zero]
  refine ⟨hiff, hpnfree_eq, fun hpnf hμ0 hne ↦ ?_, fun hne ↦ ?_⟩
  · rw [hpnfree_eq hpnf hne, hμ0, Nat.cast_zero, zero_add]
  · refine ⟨(Module.length 𝒪 (LinearMap.ker ψ)).toNat, ?_⟩
    rw [(iwaBase_pseudoIso_length_eq ψ hψ_pi r).1 (hr_inj_of_ne hne), hE_len,
      ENat.natCast_toNat hA_fin.ne]
    exact add_le_add_right hA_ker_le _

/-- **Specialization Length Control at $t_{m} = (1 + \ell)^{2m+1} - 1$**:
instantiates `iwaInv_specialization_length_control` at the arithmetic specialization point
$t_{m} = (1 + \ell)^{2m+1} - 1 \in \mathfrak{m}_{\mathcal{O}}$ for a prime uniformizer $\ell$ of
$\mathcal{O}$, proving finiteness iff $f_{M}(t_{m}) \ne 0$ and the exact upper bound
$\mathrm{length}_{\mathcal{O}}(M / (T - t_{m}) M) \le v_{\ell}(f_{M}(t_{m}))$ (with equality)
for pseudo-null-free modules with $\mu = 0$. -/
theorem iwaInv_specialization_at_tm {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hℓ_irr : Irreducible (ℓ : 𝒪))
    (m : ℕ) {M : Type*} [AddCommGroup M] [Module 𝒪⟦X⟧ M] [Module 𝒪 M] [IsScalarTower 𝒪 𝒪⟦X⟧ M]
    [Module.Finite 𝒪⟦X⟧ M] (hM : Module.IsTorsion 𝒪⟦X⟧ M)
    {μ : ℕ} {charPoly : 𝒪[X]} (hP : charPoly.IsDistinguishedAt (maximalIdeal 𝒪))
    (hchar : lamBaseCharIdeal (𝒪 := 𝒪) M =
      Ideal.span {PowerSeries.C ((ℓ : 𝒪) ^ μ) * (charPoly : 𝒪⟦X⟧)}) :
    let tm := iwaBaseSpecPoint 𝒪 ℓ m
    (Module.length 𝒪 (iwaBaseModQuot M (PowerSeries.X - PowerSeries.C tm)) < ⊤ ↔
      charPoly.eval tm ≠ 0) ∧
    ((∀ N : Submodule 𝒪⟦X⟧ M, lamBaseIsPseudoNull (𝒪 := 𝒪) N → N = ⊥) →
      μ = 0 → charPoly.eval tm ≠ 0 →
      Module.length 𝒪 (iwaBaseModQuot M (PowerSeries.X - PowerSeries.C tm)) =
        addVal 𝒪 (charPoly.eval tm) ∧
      Module.length 𝒪 (iwaBaseModQuot M (PowerSeries.X - PowerSeries.C tm)) ≤
        addVal 𝒪 (charPoly.eval tm)) := by
  have hspec := iwaInv_specialization_length_control hℓ_irr
    (iwaBase_specPoint_properties hℓ hℓ_irr m).1 hM hP hchar
  refine ⟨hspec.1, fun hpnf hμ0 hne ↦ ?_⟩
  have heq := hspec.2.1 hpnf hne
  rw [hμ0, Nat.cast_zero, zero_add] at heq
  exact ⟨heq, heq.le⟩

end IwasawaMain

/-! ### 3. Ground Realizations ($\ell = 11, m = 2$) and 4-Way Sharpness Suite -/

private lemma iwaInv_padic11_unit_of_not_dvd {n : ℕ} (hn : ¬ (11 ∣ n)) :
    have _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    IsUnit (n : ℤ_[11]) := by
  intro _
  rw [← notMem_maximalIdeal, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  rintro ⟨q, hq⟩
  have hq' : (n : ℤ_[11]) = (11 : ℤ_[11]) * q := hq
  have hcop : Nat.Coprime 11 n := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hn
  obtain ⟨a, b, hab⟩ := hcop.isCoprime.map (Int.castRingHom ℤ_[11])
  have hab' : a * (11 : ℤ_[11]) + b * (n : ℤ_[11]) = 1 := by simpa using hab
  have h1 : (11 : ℤ_[11]) * (a + b * q) = 1 := by
    calc (11 : ℤ_[11]) * (a + b * q) = a * (11 : ℤ_[11]) + b * ((11 : ℤ_[11]) * q) := by ring
      _ = 1 := by rw [← hq']; exact hab'
  exact PadicInt.irreducible_p.not_isUnit (IsUnit.of_mul_eq_one _ h1)

/-- **Zero-Hypothesis Ground Realizations ($\ell = 11, m = 2$) in
$\mathbb{Z}_{11}\llbracket T \rrbracket$**:
at $t_{2} = 12^{5} - 1 = 248831$, verifies:
1. $t_{2} \in \mathfrak{m}_{\mathbb{Z}_{11}}$ with exact valuation $v_{11}(t_{2}) = 1$;
2. $M_{1} = \Lambda / (T - 121)$ has $\mu = 0, \lambda = 1$, exact specialization length
   $\mathrm{length}_{\mathbb{Z}_{11}}(M_{1} / (T - t_{2}) M_{1}) = 1 = v_{11}(t_{2} - 121)$,
   $\mathbb{Z}_{11}$-finiteness, and asymptotic growth $n + \nu$;
3. $M_{2} = \Lambda / (11) \times M_{1}$ has $\mu = 1, \lambda = 1$, exact specialization length
   $2$, and asymptotic growth $11^{n} + n + \nu$;
4. $M_{3} = \Lambda / (T^{2} - 11)$ has $\mu = 0, \lambda = 2$ and exact specialization length
   $\mathrm{length}_{\mathbb{Z}_{11}}(M_{3} / (T - t_{2}) M_{3}) = 1 = v_{11}(t_{2}^{2} - 11)$. -/
theorem iwaInv_ground_padic11_m2 :
    have _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    let t₂ : ℤ_[11] := iwaBaseSpecPoint ℤ_[11] 11 2
    let M₁ := ℤ_[11]⟦X⟧ ⧸ Ideal.span {PowerSeries.X - PowerSeries.C (121 : ℤ_[11])}
    let M₂ := (ℤ_[11]⟦X⟧ ⧸ Ideal.span {PowerSeries.C (11 : ℤ_[11])}) × M₁
    let M₃ := ℤ_[11]⟦X⟧ ⧸ Ideal.span {PowerSeries.X ^ 2 - PowerSeries.C (11 : ℤ_[11])}
    (t₂ ∈ maximalIdeal ℤ_[11] ∧ addVal ℤ_[11] t₂ = 1) ∧
    (Module.Finite ℤ_[11] M₁ ∧
      Module.length ℤ_[11] (iwaBaseModQuot M₁ (PowerSeries.X - PowerSeries.C t₂)) = 1 ∧
      ∃ (N : ℕ) (ν : ℤ), ∀ n ≥ N,
        Module.length ℤ_[11] (iwaBaseModQuot M₁ (iwaBaseOmega ℤ_[11] 11 n)) < ⊤ ∧
        ((Module.length ℤ_[11] (iwaBaseModQuot M₁ (iwaBaseOmega ℤ_[11] 11 n))).toNat : ℤ) =
          (n : ℤ) + ν) ∧
    (Module.length ℤ_[11] (iwaBaseModQuot M₂ (PowerSeries.X - PowerSeries.C t₂)) = 2 ∧
      ∃ (N : ℕ) (ν : ℤ), ∀ n ≥ N,
        Module.length ℤ_[11] (iwaBaseModQuot M₂ (iwaBaseOmega ℤ_[11] 11 n)) < ⊤ ∧
        ((Module.length ℤ_[11] (iwaBaseModQuot M₂ (iwaBaseOmega ℤ_[11] 11 n))).toNat : ℤ) =
          (11 : ℤ) ^ n + (n : ℤ) + ν) ∧
    (Module.length ℤ_[11] (iwaBaseModQuot M₃ (PowerSeries.X - PowerSeries.C t₂)) = 1) := by
  intro _ t₂ M₁ M₂ M₃
  have h11p : Nat.Prime 11 := by decide
  have h11 : Irreducible (11 : ℤ_[11]) := PadicInt.irreducible_p
  have ht₂_spec := iwaBase_specPoint_properties h11p h11 2
  have ht₂_val : addVal ℤ_[11] t₂ = 1 := ht₂_spec.2 (by decide)
  have ht₂_num : t₂ = (248831 : ℤ_[11]) := by
    dsimp only [t₂]; rw [iwaBase_specPoint_eq]; norm_num
  have h121_mem : (121 : ℤ_[11]) ∈ maximalIdeal ℤ_[11] := by
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
    exact ⟨11, by norm_num⟩
  have h11_mem : (11 : ℤ_[11]) ∈ maximalIdeal ℤ_[11] :=
    (IsLocalRing.mem_maximalIdeal _).mpr h11.not_isUnit
  let P₁ : ℤ_[11][X] := Polynomial.X - Polynomial.C 121
  have hP₁_d := (weierPrep_isDistinguished_constructors (𝒪 := ℤ_[11])).2.2.1 121 h121_mem
  have hP₁_coe : (P₁ : ℤ_[11]⟦X⟧) = PowerSeries.X - PowerSeries.C (121 : ℤ_[11]) := by
    rw [Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C]
  have hP₁_ne : (P₁ : ℤ_[11]⟦X⟧) ≠ 0 :=
    fun h0 ↦ hP₁_d.1.monic.ne_zero (Polynomial.coe_eq_zero_iff.mp h0)
  have hM₁_tors : Module.IsTorsion ℤ_[11]⟦X⟧ M₁ := fun x ↦
    ⟨⟨_, mem_nonZeroDivisors_of_ne_zero (hP₁_coe ▸ hP₁_ne)⟩, by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mul_mem_right r _ (Ideal.subset_span rfl))⟩
  have hM₁_char : lamBaseCharIdeal (𝒪 := ℤ_[11]) M₁ =
      Ideal.span {PowerSeries.C ((11 : ℤ_[11]) ^ 0) * (P₁ : ℤ_[11]⟦X⟧)} := by
    rw [pow_zero, map_one, one_mul, hP₁_coe]
    exact lamBase_charIdeal_quot_span_singleton (hP₁_coe ▸ hP₁_ne)
  have hM₁_fin_O : Module.Finite ℤ_[11] M₁ :=
    (iwaInv_stabilization_mu_zero h11p h11 hM₁_tors hP₁_d.1 hM₁_char).1.mpr rfl
  have hM₁_t₂ :
      Module.length ℤ_[11] (iwaBaseModQuot M₁ (PowerSeries.X - PowerSeries.C t₂)) = 1 := by
    rw [(iwaBaseModQuotQuotSpanEquiv _ _).length_eq, ← hP₁_coe,
      ((weierPrep_specialization_length h11 ht₂_spec.1).2.1 P₁ hP₁_d.1).2.1]
    have hev : P₁.eval t₂ = (11 : ℤ_[11]) * ((22610 : ℕ) : ℤ_[11]) := by
      simp only [P₁, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, ht₂_num]
      norm_num
    rw [hev, AddValuation.map_mul, addVal_uniformizer h11,
      addVal_eq_zero_iff.mpr (iwaInv_padic11_unit_of_not_dvd (n := 22610) (by decide)), add_zero]
  have hM₁_ω_fin : ∀ n : ℕ,
      Module.length ℤ_[11] (iwaBaseModQuot M₁ (iwaBaseOmega ℤ_[11] 11 n)) < ⊤ := fun n ↦ by
    rw [(iwaBaseModQuotQuotSpanEquiv _ _).length_eq]
    have hsw : Ideal.span {PowerSeries.X - PowerSeries.C (121 : ℤ_[11]), iwaBaseOmega ℤ_[11] 11 n} =
        Ideal.span {iwaBaseOmega ℤ_[11] 11 n, PowerSeries.X - PowerSeries.C (121 : ℤ_[11])} := by
      rw [Set.pair_comm]
    rw [hsw, (weierPrep_specialization_length h11 h121_mem).1, iwaBase_omega_eq_coe,
      weierPrep_evalAt_coe]
    have hev_ne : (iwaBaseOmegaPoly ℤ_[11] 11 n).eval (121 : ℤ_[11]) ≠ 0 := by
      rw [iwaBase_omegaPoly_eval]
      intro h0
      have h1 : ((122 ^ (11 ^ n) : ℕ) : ℤ_[11]) = ((1 : ℕ) : ℤ_[11]) := by
        have := sub_eq_zero.mp h0
        simpa [show (1 : ℤ_[11]) + 121 = (122 : ℕ) by norm_num] using this
      have h2 : 122 ^ (11 ^ n) = 1 := Nat.cast_injective h1
      have hgt : 1 < 122 ^ (11 ^ n) := Nat.one_lt_pow (pow_ne_zero n (by decide)) (by decide)
      omega
    exact lt_top_iff_ne_top.mpr fun htop ↦ hev_ne (addVal_eq_top_iff.mp htop)
  obtain ⟨N₁, ν₁, hN₁⟩ := iwaInv_growth_formula h11p h11 hM₁_tors hP₁_d.1 hM₁_char hM₁_ω_fin
  have hM₁_grow : ∃ (N : ℕ) (ν : ℤ), ∀ n ≥ N,
      Module.length ℤ_[11] (iwaBaseModQuot M₁ (iwaBaseOmega ℤ_[11] 11 n)) < ⊤ ∧
      ((Module.length ℤ_[11] (iwaBaseModQuot M₁ (iwaBaseOmega ℤ_[11] 11 n))).toNat : ℤ) =
        (n : ℤ) + ν := ⟨N₁, ν₁, fun n hn ↦ by
    have h := hN₁ n hn; rw [hP₁_d.2] at h; simpa using h⟩
  have hC11_ne : PowerSeries.C (11 : ℤ_[11]) ≠ (0 : ℤ_[11]⟦X⟧) :=
    (weierPrep_prime_classification h11).1.ne_zero
  have hC11_tors : Module.IsTorsion ℤ_[11]⟦X⟧
      (ℤ_[11]⟦X⟧ ⧸ Ideal.span {PowerSeries.C (11 : ℤ_[11])}) := fun x ↦
    ⟨⟨_, mem_nonZeroDivisors_of_ne_zero hC11_ne⟩, by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mul_mem_right r _ (Ideal.subset_span rfl))⟩
  have hM₂_tors : Module.IsTorsion ℤ_[11]⟦X⟧ M₂ := fun ⟨a, b⟩ ↦ by
    obtain ⟨r₁, hr₁⟩ := @hC11_tors a
    obtain ⟨r₂, hr₂⟩ := @hM₁_tors b
    refine ⟨r₁ * r₂, Prod.ext ?_ ?_⟩
    · change (r₁.1 * r₂.1) • a = 0; rw [mul_comm, mul_smul, show r₁.1 • a = 0 from hr₁, smul_zero]
    · change (r₁.1 * r₂.1) • b = 0; rw [mul_smul, show r₂.1 • b = 0 from hr₂, smul_zero]
  have hM₂_char : lamBaseCharIdeal (𝒪 := ℤ_[11]) M₂ =
      Ideal.span {PowerSeries.C ((11 : ℤ_[11]) ^ 1) * (P₁ : ℤ_[11]⟦X⟧)} := by
    rw [lamBase_charIdeal_prod hC11_tors hM₁_tors, lamBase_charIdeal_quot_span_singleton hC11_ne,
      hM₁_char, Ideal.span_singleton_mul_span_singleton, pow_zero, map_one, one_mul, pow_one]
  have hM₂_t₂ :
      Module.length ℤ_[11] (iwaBaseModQuot M₂ (PowerSeries.X - PowerSeries.C t₂)) = 2 := by
    rw [(iwaBaseModQuotProdEquiv _).length_eq, Module.length_prod, hM₁_t₂,
      (iwaBaseModQuotQuotSpanEquiv _ _).length_eq,
      (weierPrep_specialization_length h11 ht₂_spec.1).1, weierPrep_evalAt_C,
      addVal_uniformizer h11]
    rfl
  have hM₂_ω_fin : ∀ n : ℕ,
      Module.length ℤ_[11] (iwaBaseModQuot M₂ (iwaBaseOmega ℤ_[11] 11 n)) < ⊤ := fun n ↦ by
    rw [(iwaBaseModQuotProdEquiv _).length_eq, Module.length_prod]
    have h1 := iwaBase_length_quot_pow_uniformizer_omega h11p h11 1 n
    rw [pow_one, Nat.cast_ofNat] at h1
    rw [h1]; exact WithTop.add_lt_top.mpr ⟨ENat.natCast_lt_top _, hM₁_ω_fin n⟩
  obtain ⟨N₂, ν₂, hN₂⟩ := iwaInv_growth_formula h11p h11 hM₂_tors hP₁_d.1 hM₂_char hM₂_ω_fin
  have hM₂_grow : ∃ (N : ℕ) (ν : ℤ), ∀ n ≥ N,
      Module.length ℤ_[11] (iwaBaseModQuot M₂ (iwaBaseOmega ℤ_[11] 11 n)) < ⊤ ∧
      ((Module.length ℤ_[11] (iwaBaseModQuot M₂ (iwaBaseOmega ℤ_[11] 11 n))).toNat : ℤ) =
        (11 : ℤ) ^ n + (n : ℤ) + ν := ⟨N₂, ν₂, fun n hn ↦ by
    have h := hN₂ n hn; rw [hP₁_d.2] at h; simpa using h⟩
  have hM₃_t₂ :
      Module.length ℤ_[11] (iwaBaseModQuot M₃ (PowerSeries.X - PowerSeries.C t₂)) = 1 := by
    let P₃ : ℤ_[11][X] := Polynomial.X ^ 2 - Polynomial.C 11
    have hP₃_d : P₃.IsDistinguishedAt (maximalIdeal ℤ_[11]) := by
      rw [weierPrep_isDistinguished_iff]
      have hdeg : P₃.natDegree = 2 := by
        dsimp only [P₃]; rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp
      refine ⟨Polynomial.Monic.sub_of_left (Polynomial.monic_X_pow 2) (by simp), fun i hi ↦ ?_⟩
      rw [hdeg] at hi
      have hcases : i = 0 ∨ i = 1 := by omega
      rcases hcases with rfl | rfl
      · simpa [P₃] using (maximalIdeal ℤ_[11]).neg_mem h11_mem
      · simp [P₃]
    have hP₃_coe : (P₃ : ℤ_[11]⟦X⟧) = PowerSeries.X ^ 2 - PowerSeries.C (11 : ℤ_[11]) := by
      rw [Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_X, Polynomial.coe_C]
    rw [(iwaBaseModQuotQuotSpanEquiv _ _).length_eq, ← hP₃_coe,
      ((weierPrep_specialization_length h11 ht₂_spec.1).2.1 P₃ hP₃_d).2.1]
    have hev : P₃.eval t₂ = (11 : ℤ_[11]) * ((5628806050 : ℕ) : ℤ_[11]) := by
      simp only [P₃, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
        ht₂_num]
      norm_num
    rw [hev, AddValuation.map_mul, addVal_uniformizer h11,
      addVal_eq_zero_iff.mpr (iwaInv_padic11_unit_of_not_dvd (n := 5628806050) (by decide)),
      add_zero]
  exact ⟨⟨ht₂_spec.1, ht₂_val⟩, ⟨hM₁_fin_O, hM₁_t₂, hM₁_grow⟩, ⟨hM₂_t₂, hM₂_grow⟩, hM₃_t₂⟩

/-- **4-Way Sharpness Suite**:
demonstrates in $\mathbb{Z}_{11}\llbracket T \rrbracket$ at $t_{2} = 12^{5} - 1$ that each
hypothesis of the growth formula and specialization bound is sharp:
1. *(Trivial zero $T = t_{2}$ and `ENat.toNat ⊤ = 0` refutation)*: on
   $M_{\mathrm{triv}} = \Lambda / (T - t_{2})$, $f(t_{2}) = 0$ forces
   $\mathrm{length}_{\mathbb{Z}_{11}}(M_{\mathrm{triv}} / (T - t_{2}) M_{\mathrm{triv}}) = \top$,
   while `.toNat = 0` yet `length ≠ 0`;
2. *(Cyclotomic trivial zero $T = 0$)*: on $M_{\mathrm{cyc}} = \Lambda / (T)$,
   $\mathrm{length}_{\mathbb{Z}_{11}}(M_{\mathrm{cyc}} / \omega_{n} M_{\mathrm{cyc}}) = \top$
   for every $n \in \mathbb{N}$;
3. *(Nonzero $\mu = 1$)*: on $M_{\mu} = \Lambda / (11)$,
   $\neg \mathrm{Finite}_{\mathbb{Z}_{11}}(M_{\mu})$,
   $\mathrm{length}_{\mathbb{Z}_{11}}(M_{\mu} / \omega_{n} M_{\mu}) = 11^{n}$ grows exponentially,
   and $\mathrm{length}_{\mathbb{Z}_{11}}(M_{\mu} / (T - t_{2}) M_{\mu}) = 1 > 0 = v_{11}(1)$;
4. *(Pseudo-null obstruction)*: on $K = \Lambda / (11, T)$ ($\mathrm{char}(K) = (1)$),
   $\mathrm{length}_{\mathbb{Z}_{11}}(K / (T - t_{2}) K) = 1 > 0 = v_{11}(1)$. -/
theorem iwaInv_sharpness_suite :
    have _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    let t₂ : ℤ_[11] := iwaBaseSpecPoint ℤ_[11] 11 2
    let Mtriv := ℤ_[11]⟦X⟧ ⧸ Ideal.span {PowerSeries.X - PowerSeries.C t₂}
    let Mcyc := ℤ_[11]⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : ℤ_[11]⟦X⟧)}
    let Mmu := ℤ_[11]⟦X⟧ ⧸ Ideal.span {PowerSeries.C (11 : ℤ_[11])}
    let K := ℤ_[11]⟦X⟧ ⧸ Ideal.span {PowerSeries.C (11 : ℤ_[11]), PowerSeries.X}
    (Module.length ℤ_[11] (iwaBaseModQuot Mtriv (PowerSeries.X - PowerSeries.C t₂)) = ⊤ ∧
      (Module.length ℤ_[11] (iwaBaseModQuot Mtriv (PowerSeries.X - PowerSeries.C t₂))).toNat = 0 ∧
      Module.length ℤ_[11] (iwaBaseModQuot Mtriv (PowerSeries.X - PowerSeries.C t₂)) ≠ 0) ∧
    (∀ n : ℕ, Module.length ℤ_[11] (iwaBaseModQuot Mcyc (iwaBaseOmega ℤ_[11] 11 n)) = ⊤) ∧
    (¬ Module.Finite ℤ_[11] Mmu ∧
      (∀ n : ℕ, Module.length ℤ_[11] (iwaBaseModQuot Mmu (iwaBaseOmega ℤ_[11] 11 n)) =
        ((11 ^ n : ℕ) : ℕ∞)) ∧
      addVal ℤ_[11] ((1 : ℤ_[11][X]).eval t₂) <
        Module.length ℤ_[11] (iwaBaseModQuot Mmu (PowerSeries.X - PowerSeries.C t₂))) ∧
    (lamBaseIsPseudoNull (𝒪 := ℤ_[11]) K ∧
      addVal ℤ_[11] ((1 : ℤ_[11][X]).eval t₂) <
        Module.length ℤ_[11] (iwaBaseModQuot K (PowerSeries.X - PowerSeries.C t₂))) := by
  intro _ t₂ Mtriv Mcyc Mmu K
  have h11p : Nat.Prime 11 := by decide
  have h11 : Irreducible (11 : ℤ_[11]) := PadicInt.irreducible_p
  have ht₂_mem : t₂ ∈ maximalIdeal ℤ_[11] := (iwaBase_specPoint_properties h11p h11 2).1
  have htriv :
      Module.length ℤ_[11] (iwaBaseModQuot Mtriv (PowerSeries.X - PowerSeries.C t₂)) = ⊤ := by
    rw [(iwaBaseModQuotQuotSpanEquiv _ _).length_eq,
      (weierPrep_specialization_length h11 ht₂_mem).1, map_sub, weierPrep_evalAt_X,
      weierPrep_evalAt_C, sub_self, addVal_zero]
  have hcyc : ∀ n : ℕ, Module.length ℤ_[11] (iwaBaseModQuot Mcyc (iwaBaseOmega ℤ_[11] 11 n)) = ⊤ :=
    fun n ↦ by
      have h0mem : (0 : ℤ_[11]) ∈ maximalIdeal ℤ_[11] := (maximalIdeal ℤ_[11]).zero_mem
      have hX : (PowerSeries.X : ℤ_[11]⟦X⟧) = PowerSeries.X - PowerSeries.C (0 : ℤ_[11]) := by simp
      rw [(iwaBaseModQuotQuotSpanEquiv _ _).length_eq, Set.pair_comm, hX,
        (weierPrep_specialization_length h11 h0mem).1, iwaBase_omega_eq_coe, weierPrep_evalAt_coe,
        (iwaBase_omegaPoly_distinguished h11p h11 n).2.2.1, addVal_zero]
  have hC11_ne : PowerSeries.C (11 : ℤ_[11]) ≠ (0 : ℤ_[11]⟦X⟧) :=
    (weierPrep_prime_classification h11).1.ne_zero
  have hMmu_tors : Module.IsTorsion ℤ_[11]⟦X⟧ Mmu := fun x ↦
    ⟨⟨_, mem_nonZeroDivisors_of_ne_zero hC11_ne⟩, by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mul_mem_right r _ (Ideal.subset_span rfl))⟩
  have hMmu_char : lamBaseCharIdeal (𝒪 := ℤ_[11]) Mmu =
      Ideal.span {PowerSeries.C ((11 : ℤ_[11]) ^ 1) * ((1 : ℤ_[11][X]) : ℤ_[11]⟦X⟧)} := by
    rw [pow_one, Polynomial.coe_one, mul_one]
    exact lamBase_charIdeal_quot_span_singleton hC11_ne
  have hMmu_not_fin : ¬ Module.Finite ℤ_[11] Mmu := by
    rw [(iwaInv_stabilization_mu_zero h11p h11 hMmu_tors
      (weierPrep_isDistinguished_constructors (𝒪 := ℤ_[11])).1 hMmu_char).1]
    decide
  have hMmu_ω : ∀ n : ℕ,
      Module.length ℤ_[11] (iwaBaseModQuot Mmu (iwaBaseOmega ℤ_[11] 11 n)) =
        ((11 ^ n : ℕ) : ℕ∞) := fun n ↦ by
    have h1 := iwaBase_length_quot_pow_uniformizer_omega h11p h11 1 n
    rw [pow_one, Nat.cast_ofNat, one_mul] at h1; exact h1
  have hMmu_t₂ :
      Module.length ℤ_[11] (iwaBaseModQuot Mmu (PowerSeries.X - PowerSeries.C t₂)) = 1 := by
    rw [(iwaBaseModQuotQuotSpanEquiv _ _).length_eq,
      (weierPrep_specialization_length h11 ht₂_mem).1, weierPrep_evalAt_C, addVal_uniformizer h11]
  have hK_pn : lamBaseIsPseudoNull (𝒪 := ℤ_[11]) K := lamTors_ground_padic11.2.2.1
  have hK_t₂ : Module.length ℤ_[11] (iwaBaseModQuot K (PowerSeries.X - PowerSeries.C t₂)) = 1 := by
    have hkill : (PowerSeries.X - PowerSeries.C t₂) • (⊤ : Submodule ℤ_[11]⟦X⟧ K) = ⊥ := by
      rw [eq_bot_iff]; intro x hx
      rw [Submodule.mem_smul_pointwise_iff_exists] at hx
      obtain ⟨q, _, rfl⟩ := hx
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      change Ideal.Quotient.mk _ ((PowerSeries.X - PowerSeries.C t₂) * r) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      have ht₂_sp : PowerSeries.C t₂ ∈
          Ideal.span {PowerSeries.C (11 : ℤ_[11]), PowerSeries.X} := by
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp
          (PadicInt.maximalIdeal_eq_span_p (p := 11) ▸ ht₂_mem)
        rw [hc, map_mul]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
      exact Ideal.mul_mem_right r _
        (Ideal.sub_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) ht₂_sp)
    have h0mem : (0 : ℤ_[11]) ∈ maximalIdeal ℤ_[11] := (maximalIdeal ℤ_[11]).zero_mem
    have hX0 : Ideal.span {PowerSeries.C (11 : ℤ_[11]), PowerSeries.X} =
        Ideal.span {PowerSeries.C (11 : ℤ_[11]), PowerSeries.X - PowerSeries.C (0 : ℤ_[11])} := by
      simp
    rw [(Submodule.quotEquivOfEqBot _ hkill).restrictScalars ℤ_[11] |>.length_eq,
      ((Submodule.quotEquivOfEq _ _ hX0).restrictScalars ℤ_[11]).length_eq,
      (weierPrep_specialization_length h11 h0mem).1, weierPrep_evalAt_C, addVal_uniformizer h11]
  refine ⟨⟨htriv, by rw [htriv]; rfl, by rw [htriv]; exact ENat.top_ne_zero⟩, hcyc,
    ⟨hMmu_not_fin, hMmu_ω,
      by rw [hMmu_t₂, Polynomial.eval_one, addVal_eq_zero_iff.mpr isUnit_one]; exact zero_lt_one⟩,
    ⟨hK_pn,
      by rw [hK_t₂, Polynomial.eval_one, addVal_eq_zero_iff.mpr isUnit_one]; exact zero_lt_one⟩⟩

end

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
