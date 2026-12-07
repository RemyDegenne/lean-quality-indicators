/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Meta.Megatheorem
public import PaperLib.RepresentationTheory.GarsiaHaiman.FrobeniusSeries

import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Basic

/-!
# Haiman's Bigraded Frobenius-Series Theorem, Macdonald Positivity, and Single-Corner Intersection

This module states Haiman's bigraded Frobenius-series and Macdonald positivity theorem
(`PaperLib.YoungDiagram.garsiaHaimanFrobeniusSeries_eq_transformedMacdonaldH`) as a single
consolidated `megatheorem` pillar and deduces from it:

- Haiman's conditional Frobenius-series reduction
  (`PaperLib.YoungDiagram.garsiaHaimanFrobeniusSeries_eq_transformedMacdonaldH_of_finrank`),
- bigraded Macdonald Schur-positivity and alphabet symmetry of Haglund's transformed Macdonald
  polynomials,
- the `(t, q) = (1, 1)` regular-character specialization
  (`PaperLib.YoungDiagram.sum_garsiaHaimanBidegreeRep_character_eq_regular`), and
- the single-corner ($k = 1$) specialization of the Bergeron–Garsia $\frac{n!}{k}$ conjecture.

The base cases ($n \le 1$), specialized Frobenius symmetry, and non-lower-set sharpness checks are
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); the unconditional
Macdonald positivity, regular-character, and single-corner corollaries depend solely on the single
`megatheorem` pillar
`PaperLib.YoungDiagram.garsiaHaimanFrobeniusSeries_eq_transformedMacdonaldH`.

## Main results

- `PaperLib.YoungDiagram.garsiaHaimanFrobeniusSeries_eq_transformedMacdonaldH_of_card_le_one`,
  `PaperLib.YoungDiagram.isSymmetric_aeval_garsiaHaimanFrobeniusEval`: base-case ($n \le 1$)
  equality and specialized alphabet symmetry under standard Lean axioms.
- `PaperLib.YoungDiagram.garsiaHaimanFrobeniusSeries_eq_transformedMacdonaldH`:
  Haiman's bigraded Frobenius-series and Macdonald positivity `megatheorem` (Haiman 2001,
  Theorem 2.1 & Corollary 2.2; Haiman 1999, Theorem 3.3; Haglund–Haiman–Loehr 2005, Theorem 2.2).
- `PaperLib.YoungDiagram.garsiaHaimanFrobeniusSeries_eq_transformedMacdonaldH_of_finrank`,
  `PaperLib.YoungDiagram.garsiaHaimanFrobeniusEval_eq_transformedMacdonaldEval`: conditional
  reduction and finite-alphabet equality $\mathrm{Frob}_{\mathcal{H}_\mu}(Z; t, q) =
  \widetilde{H}_\mu(Z; t, q)$.
- `PaperLib.YoungDiagram.transformedMacdonaldEval_eq_sum_schurPoly`: Schur-positivity of
  $\widetilde{H}_\mu(z_0, \dots, z_{d-1}; t, q)$ with transformed $(q, t)$-Kostka polynomials
  in `MvPolynomial (Fin 2) ℕ`.
- `PaperLib.YoungDiagram.rename_sumCongr_transformedMacdonaldEval`,
  `PaperLib.YoungDiagram.isSymmetric_aeval_transformedMacdonaldEval`: full $\mathfrak{S}_d$-symmetry
  of Haglund's combinatorial transformed Macdonald polynomials.
- `PaperLib.YoungDiagram.sum_garsiaHaimanBidegreeRep_character_eq_regular`: summed bigraded
  character equals the regular character of $\mathfrak{S}_{|\mu|}$.
- `PaperLib.YoungDiagram.finrank_garsiaHaimanHarmonic_erase_of_isCorner`,
  `PaperLib.YoungDiagram.bergeronGarsiaConjecture_one`: the $k = 1$ specialization of
  `YoungDiagram.BergeronGarsiaConjecture`.

## References

- M. Haiman, *Hilbert schemes, polygraphs and the Macdonald positivity conjecture*,
  J. Amer. Math. Soc. **14** (2001), no. 4, 941–1006, `doi:10.1090/s0894-0347-01-00373-3`.
- M. Haiman, *Macdonald polynomials and geometry*, New Perspectives in Algebraic Combinatorics,
  MSRI Publ. **38**, Cambridge Univ. Press, 1999, 207–254, `ISBN 0-521-77087-4`.
- J. Haglund, M. Haiman, and N. Loehr, *A combinatorial formula for Macdonald polynomials*,
  J. Amer. Math. Soc. **18** (2005), no. 3, 735–761, `doi:10.1090/s0894-0347-05-00485-6`.
- F. Bergeron and A. M. Garsia, *Science fiction and Macdonald's polynomials*,
  Algebraic Methods and $q$-Special Functions, CRM Proc. Lecture Notes **22**,
  Amer. Math. Soc., 1999, 1–52, `doi:10.1090/crmp/022/01`.
- J. Haglund, *The $q,t$-Catalan Numbers and the Space of Diagonal Harmonics*,
  Univ. Lecture Ser. **41**, Amer. Math. Soc., 2007, `doi:10.1090/ulect/041`.
- I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed.,
  Oxford Univ. Press, 1995, `doi:10.1093/oso/9780198534891.001.0001`.

## Tags

Garsia-Haiman module, Macdonald polynomials, Frobenius series, Schur-positivity, Bergeron-Garsia
-/

public section

namespace PaperLib.YoungDiagram

/-! ### 1. Base-case synthesis, specialized alphabet symmetry, and sharpness checks -/

/-- Base cases $n \le 1$ under standard Lean axioms: for every Young diagram `μ` with
`μ.card ≤ 1`, `μ.garsiaHaimanFrobeniusSeries = μ.transformedMacdonaldH`. -/
theorem garsiaHaimanFrobeniusSeries_eq_transformedMacdonaldH_of_card_le_one
    {μ : YoungDiagram} (h : μ.card ≤ 1) :
    μ.garsiaHaimanFrobeniusSeries = μ.transformedMacdonaldH := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
  · have hbot : μ = ⊥ := by
      ext c
      simp only [YoungDiagram.mem_cells, YoungDiagram.notMem_bot, iff_false]
      intro hc
      have hne : μ.cells.Nonempty := ⟨c, (YoungDiagram.mem_cells c).mpr hc⟩
      exact absurd h0 hne.card_pos.ne'
    subst hbot
    exact YoungDiagram.garsiaHaimanFrobeniusSeries_bot
  · exact YoungDiagram.garsiaHaimanFrobeniusSeries_of_card_eq_one h1

/-- Specializing the bivariate parameters `(t, q)` of `μ.garsiaHaimanFrobeniusEval d` at any
complex values `tq : Fin 2 → ℂ` yields a symmetric polynomial in `MvPolynomial (Fin d) ℂ`. -/
theorem isSymmetric_aeval_garsiaHaimanFrobeniusEval (μ : YoungDiagram) (d : ℕ)
    (tq : Fin 2 → ℂ) :
    MvPolynomial.IsSymmetric
      (MvPolynomial.aeval
        (Sum.elim (fun k : Fin 2 ↦ (MvPolynomial.C (tq k) : MvPolynomial (Fin d) ℂ))
          (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℂ))
        (μ.garsiaHaimanFrobeniusEval d)) := by
  intro τ
  let ev : MvPolynomial (Fin 2 ⊕ Fin d) ℂ →ₐ[ℂ] MvPolynomial (Fin d) ℂ :=
    MvPolynomial.aeval
      (Sum.elim (fun k : Fin 2 ↦ (MvPolynomial.C (tq k) : MvPolynomial (Fin d) ℂ))
        (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℂ))
  have halg : (MvPolynomial.rename (R := ℂ) τ).comp ev =
      ev.comp (MvPolynomial.rename (R := ℂ) (Equiv.sumCongr (Equiv.refl (Fin 2)) τ)) := by
    ext x
    cases x <;> simp [ev]
  exact (DFunLike.congr_fun halg (μ.garsiaHaimanFrobeniusEval d)).trans
    (congrArg ev (μ.rename_sumCongr_garsiaHaimanFrobeniusEval d τ))

/-- Hypothesis sharpness under standard Lean axioms: dropping the Young-diagram lower-set
condition allows biexponent configurations such as `![(0, 0), (2, 0)]` whose harmonic space has
dimension `4 ≠ 2!`, violating the `(t, q) = (1, 1)` specialization of the Frobenius identity. -/
example :
    Module.finrank ℚ (MvPolynomial.biexponentHarmonic ![(0, 0), (2, 0)]) ≠ (2 : ℕ).factorial :=
  YoungDiagram.finrank_biexponentHarmonic_nonLowerSet_ne_factorial.2.2.2

/-! ### 2. Haiman's bigraded Frobenius-series pillar and Macdonald positivity corollaries -/

/-- **Haiman's bigraded Frobenius-series and Macdonald positivity theorem** (Mark Haiman,
*Hilbert schemes, polygraphs and the Macdonald positivity conjecture*, J. Amer. Math. Soc. **14**
(2001), no. 4, 941–1006, Theorem 2.1 & Corollary 2.2, `doi:10.1090/s0894-0347-01-00373-3`;
building on Mark Haiman, *Macdonald polynomials and geometry*, New Perspectives in Algebraic
Combinatorics, MSRI Publ. **38**, Cambridge Univ. Press, 1999, 207–254, Theorem 3.3,
`ISBN 0-521-77087-4`; combined with the combinatorial formula of J. Haglund, M. Haiman, and
N. Loehr, *A combinatorial formula for Macdonald polynomials*, J. Amer. Math. Soc. **18** (2005),
no. 3, 735–761, Theorem 2.2, `doi:10.1090/s0894-0347-05-00485-6`):
for every Young diagram `μ`, the bigraded Frobenius series `μ.garsiaHaimanFrobeniusSeries` of the
Garsia–Haiman module $\mathcal{H}_\mu$ coincides with Haglund's combinatorial transformed Macdonald
series `μ.transformedMacdonaldH`. -/
megatheorem garsiaHaimanFrobeniusSeries_eq_transformedMacdonaldH (μ : YoungDiagram) :
    μ.garsiaHaimanFrobeniusSeries = μ.transformedMacdonaldH

/-- **Haiman's conditional bigraded Frobenius-series reduction** (Haiman 1999, Theorem 3.3;
Haglund–Haiman–Loehr 2005, Theorem 2.2), deduced directly from
`garsiaHaimanFrobeniusSeries_eq_transformedMacdonaldH`. -/
@[megatheorem_corollary]
theorem garsiaHaimanFrobeniusSeries_eq_transformedMacdonaldH_of_finrank
    (μ : YoungDiagram) (hdim : Module.finrank ℚ μ.GarsiaHaimanModule = μ.card.factorial) :
    μ.garsiaHaimanFrobeniusSeries = μ.transformedMacdonaldH := by
  have _ := hdim
  exact garsiaHaimanFrobeniusSeries_eq_transformedMacdonaldH μ

/-- Finite-alphabet form of bigraded Macdonald positivity: for every Young diagram `μ` and every
alphabet size `d : ℕ`, `μ.garsiaHaimanFrobeniusEval d = μ.transformedMacdonaldEval d`. -/
@[megatheorem_corollary]
theorem garsiaHaimanFrobeniusEval_eq_transformedMacdonaldEval (μ : YoungDiagram) (d : ℕ) :
    μ.garsiaHaimanFrobeniusEval d = μ.transformedMacdonaldEval d := by
  simpa using congrFun (garsiaHaimanFrobeniusSeries_eq_transformedMacdonaldH μ) d

/-- **Schur-positivity of transformed Macdonald polynomials**: for every Young diagram `μ` and
alphabet size `d : ℕ`, Haglund's transformed Macdonald polynomial `μ.transformedMacdonaldEval d`
expands in the Schur basis `TauCeti.schurPoly (Fin d) ℂ lam` with nonnegative integer
$(q, t)$-Kostka multiplicity polynomials `μ.garsiaHaimanKostkaPoly lam : MvPolynomial (Fin 2) ℕ`. -/
@[megatheorem_corollary]
theorem transformedMacdonaldEval_eq_sum_schurPoly (μ : YoungDiagram) (d : ℕ) :
    μ.transformedMacdonaldEval d =
      ∑ lam : μ.card.Partition,
        MvPolynomial.rename Sum.inl
          (MvPolynomial.map (Nat.castRingHom ℂ) (μ.garsiaHaimanKostkaPoly lam)) *
          MvPolynomial.rename Sum.inr (TauCeti.schurPoly (Fin d) ℂ lam) := by
  rw [← garsiaHaimanFrobeniusEval_eq_transformedMacdonaldEval μ d,
    μ.garsiaHaimanFrobeniusEval_eq_sum_schurPoly]

/-- Haglund's combinatorial transformed Macdonald polynomial `μ.transformedMacdonaldEval d` is
invariant under every permutation `τ : Equiv.Perm (Fin d)` of the alphabet variables `Z`. -/
@[megatheorem_corollary]
theorem rename_sumCongr_transformedMacdonaldEval (μ : YoungDiagram) (d : ℕ)
    (τ : Equiv.Perm (Fin d)) :
    MvPolynomial.rename (Equiv.sumCongr (Equiv.refl (Fin 2)) τ)
        (μ.transformedMacdonaldEval d) =
      μ.transformedMacdonaldEval d := by
  rw [← garsiaHaimanFrobeniusEval_eq_transformedMacdonaldEval μ d,
    μ.rename_sumCongr_garsiaHaimanFrobeniusEval]

/-- Specializing `(t, q)` at any `tq : Fin 2 → ℂ` in Haglund's `μ.transformedMacdonaldEval d`
produces a symmetric polynomial in `MvPolynomial (Fin d) ℂ`. -/
@[megatheorem_corollary]
theorem isSymmetric_aeval_transformedMacdonaldEval (μ : YoungDiagram) (d : ℕ)
    (tq : Fin 2 → ℂ) :
    MvPolynomial.IsSymmetric
      (MvPolynomial.aeval
        (Sum.elim (fun k : Fin 2 ↦ (MvPolynomial.C (tq k) : MvPolynomial (Fin d) ℂ))
          (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℂ))
        (μ.transformedMacdonaldEval d)) := by
  rw [← garsiaHaimanFrobeniusEval_eq_transformedMacdonaldEval μ d]
  exact isSymmetric_aeval_garsiaHaimanFrobeniusEval μ d tq

/-- Specializing `garsiaHaimanFrobeniusSeries_eq_transformedMacdonaldH` at `(t, q) = (1, 1)` in
`μ.card` variables and inverting the Frobenius characteristic isomorphism shows that the summed
bigraded character of `μ.GarsiaHaimanModule` equals the regular character of
`Equiv.Perm (Fin μ.card)`. -/
@[megatheorem_corollary]
theorem sum_garsiaHaimanBidegreeRep_character_eq_regular (μ : YoungDiagram)
    (σ : Equiv.Perm (Fin μ.card)) :
    (∑ i ∈ Finset.range (μ.garsiaHaimanBidegX + 1),
      ∑ j ∈ Finset.range (μ.garsiaHaimanBidegY + 1),
        (μ.garsiaHaimanBidegreeRep i j).character σ) =
      if σ = 1 then (μ.card.factorial : ℚ) else 0 := by
  classical
  have heval := garsiaHaimanFrobeniusEval_eq_transformedMacdonaldEval μ μ.card
  let ev : MvPolynomial (Fin 2 ⊕ Fin μ.card) ℂ →ₐ[ℂ] MvPolynomial (Fin μ.card) ℂ :=
    MvPolynomial.aeval
      (Sum.elim (fun _ : Fin 2 ↦ (1 : MvPolynomial (Fin μ.card) ℂ)) MvPolynomial.X)
  have hev_rename : ∀ p : MvPolynomial (Fin μ.card) ℂ, ev (MvPolynomial.rename Sum.inr p) = p := by
    have halg :
        ev.comp (MvPolynomial.rename (R := ℂ) (Sum.inr : Fin μ.card → Fin 2 ⊕ Fin μ.card)) =
          AlgHom.id ℂ _ := by
      ext k; simp [ev]
    exact fun p ↦ DFunLike.congr_fun halg p
  let fBideg : TauCeti.ClassFunction ℂ (Equiv.Perm (Fin μ.card)) :=
    ∑ i ∈ Finset.range (μ.garsiaHaimanBidegX + 1),
      ∑ j ∈ Finset.range (μ.garsiaHaimanBidegY + 1),
        TauCeti.ClassFunction.ofCharacter
          (Representation.baseChange ℂ (μ.garsiaHaimanBidegreeRep i j))
  let fReg : TauCeti.ClassFunction ℂ (Equiv.Perm (Fin μ.card)) :=
    ⟨fun τ ↦ if τ = 1 then (μ.card.factorial : ℂ) else 0,
      TauCeti.ClassFunction.mem_iff.mpr fun τ g ↦ by
        have hiff : g * τ * g⁻¹ = 1 ↔ τ = 1 := by
          constructor
          · intro h; calc
              τ = g⁻¹ * (g * τ * g⁻¹) * g := by group
              _ = g⁻¹ * 1 * g := by rw [h]
              _ = 1 := by group
          · rintro rfl; group
        simp [hiff]⟩
  have hlhs : ev (μ.garsiaHaimanFrobeniusEval μ.card) =
      (TauCeti.frobeniusCharacteristic (Fin μ.card) μ.card (by simp) fBideg :
        MvPolynomial (Fin μ.card) ℂ) := by
    rw [YoungDiagram.garsiaHaimanFrobeniusEval_eq_sum_psumPart, map_sum,
      TauCeti.frobeniusCharacteristic_eq_sum_psumPart]
    have hstep :
        (∑ i ∈ Finset.range (μ.garsiaHaimanBidegX + 1),
          ev (∑ j ∈ Finset.range (μ.garsiaHaimanBidegY + 1),
            MvPolynomial.X (.inl 0) ^ i * MvPolynomial.X (.inl 1) ^ j *
              MvPolynomial.rename Sum.inr
                ((μ.card.factorial : ℂ)⁻¹ •
                  ∑ τ : Equiv.Perm (Fin μ.card),
                    ((μ.garsiaHaimanBidegreeRep i j).character τ : ℂ) •
                      MvPolynomial.psumPart (Fin μ.card) ℂ τ.partition))) =
        ∑ i ∈ Finset.range (μ.garsiaHaimanBidegX + 1),
          ∑ j ∈ Finset.range (μ.garsiaHaimanBidegY + 1),
            (μ.card.factorial : ℂ)⁻¹ •
              ∑ τ : Equiv.Perm (Fin μ.card),
                ((μ.garsiaHaimanBidegreeRep i j).character τ : ℂ) •
                  MvPolynomial.psumPart (Fin μ.card) ℂ τ.partition := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, map_mul, map_pow, map_pow, hev_rename]
      simp [ev]
    rw [hstep]
    simp_rw [← Finset.smul_sum]
    congr 1
    conv_lhs =>
      arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    simp_rw [← Finset.sum_smul]
    congr 1
    simp [fBideg, Representation.character_baseChange]
  have hrhs : ev (μ.transformedMacdonaldEval μ.card) =
      (TauCeti.frobeniusCharacteristic (Fin μ.card) μ.card (by simp) fReg :
        MvPolynomial (Fin μ.card) ℂ) := by
    rw [YoungDiagram.transformedMacdonaldEval_def, map_sum,
      TauCeti.frobeniusCharacteristic_eq_sum_psumPart]
    have hfac : (μ.card.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hreg :
        (μ.card.factorial : ℂ)⁻¹ •
          ∑ τ : Equiv.Perm (Fin μ.card),
            (fReg : Equiv.Perm (Fin μ.card) → ℂ) τ •
              MvPolynomial.psumPart (Fin μ.card) ℂ τ.partition =
          MvPolynomial.psumPart (Fin μ.card) ℂ (1 : Equiv.Perm (Fin μ.card)).partition := by
      have hsum :
          (∑ τ : Equiv.Perm (Fin μ.card),
            (fReg : Equiv.Perm (Fin μ.card) → ℂ) τ •
              MvPolynomial.psumPart (Fin μ.card) ℂ τ.partition) =
          (μ.card.factorial : ℂ) •
            MvPolynomial.psumPart (Fin μ.card) ℂ (1 : Equiv.Perm (Fin μ.card)).partition := by
        rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin μ.card))]
        · simp [fReg]
        · intro τ _ hne; simp [fReg, hne]
        · intro h1; exact absurd (Finset.mem_univ _) h1
      rw [hsum, smul_smul, inv_mul_cancel₀ hfac, one_smul]
    rw [hreg, TauCeti.psumPart_partition_eq_sum_prod_X, Finset.sum_filter]
    let e : (↥μ.cells → Fin μ.card) ≃ (Fin μ.card → Fin μ.card) :=
      Equiv.arrowCongr μ.garsiaHaimanCellEquiv.symm (Equiv.refl (Fin μ.card))
    refine Fintype.sum_equiv e _ _ fun f ↦ ?_
    rw [map_mul, map_mul, map_pow, map_pow, map_prod]
    simp only [ev, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr, one_pow, one_mul]
    rw [ite_eq_left (by ext i; rfl)]
    refine Fintype.prod_equiv μ.garsiaHaimanCellEquiv.symm _ _ fun u ↦ ?_
    simp [e]
  have hcf : fBideg = fReg := by
    apply (TauCeti.frobeniusCharacteristic (Fin μ.card) μ.card (by simp)).injective
    apply Subtype.ext
    rw [← hlhs, ← hrhs, heval]
  have hσ := congrArg (fun f : TauCeti.ClassFunction ℂ (Equiv.Perm (Fin μ.card)) ↦
    (f : Equiv.Perm (Fin μ.card) → ℂ) σ) hcf
  apply (algebraMap ℚ ℂ).injective
  by_cases h1 : σ = 1 <;> simpa [fBideg, fReg, Representation.character_baseChange, h1] using hσ

/-! ### 3. Single-corner ($k = 1$) specialization of the Bergeron–Garsia conjecture -/

/-- Deleting any removable corner `u` from a Young diagram `lam` of cardinality `n + 1` produces a
Young diagram whose harmonic derivative space has `ℚ`-dimension `n.factorial`. -/
@[megatheorem_corollary]
theorem finrank_garsiaHaimanHarmonic_erase_of_isCorner {n : ℕ} {lam : YoungDiagram}
    (hlam : lam.card = n + 1) {u : ℕ × ℕ} (hu : lam.IsCorner u) :
    Module.finrank ℚ (lam.erase u).garsiaHaimanHarmonic = n.factorial := by
  have hcard : (lam.erase u).card = n := by
    have h := hu.card_erase
    omega
  have hdim : Module.finrank ℚ (lam.erase u).GarsiaHaimanModule = (lam.erase u).card.factorial := by
    have h1 := sum_garsiaHaimanBidegreeRep_character_eq_regular (lam.erase u) 1
    simp only [Representation.char_one, ite_true] at h1
    rw [(lam.erase u).finrank_garsiaHaimanModule_eq_sum_bidegree]
    exact Nat.cast_injective (R := ℚ) (by simpa using h1)
  rw [← (lam.erase u).finrank_garsiaHaimanModule_eq_finrank_harmonic, hdim, hcard]

/-- **Single-corner ($k = 1$) specialization of the Bergeron–Garsia $\frac{n!}{k}$ conjecture**:
for every `n : ℕ`, every Young diagram `lam` of cardinality `n + 1`, and every single-element
corner embedding `c : Fin 1 ↪ ↥lam.corners`, the $1$-fold harmonic intersection has dimension
`n.factorial`. -/
@[megatheorem_corollary]
theorem bergeronGarsiaConjecture_one (n : ℕ) (lam : YoungDiagram)
    (hlam : lam.card = n + 1) (c : Fin 1 ↪ ↥lam.corners) :
    1 * Module.finrank ℚ
      ↥(⨅ i : Fin 1,
        (lam.erase (c i : ℕ × ℕ)).garsiaHaimanHarmonicOfCard
          (YoungDiagram.card_erase_of_mem_corners hlam (c i))) =
      n.factorial := by
  rw [one_mul, ciInf_unique]
  have hdef : (default : Fin 1) = 0 := rfl
  rw [hdef, YoungDiagram.finrank_garsiaHaimanHarmonicOfCard,
    finrank_garsiaHaimanHarmonic_erase_of_isCorner hlam (YoungDiagram.mem_corners.mp (c 0).2)]

end PaperLib.YoungDiagram
